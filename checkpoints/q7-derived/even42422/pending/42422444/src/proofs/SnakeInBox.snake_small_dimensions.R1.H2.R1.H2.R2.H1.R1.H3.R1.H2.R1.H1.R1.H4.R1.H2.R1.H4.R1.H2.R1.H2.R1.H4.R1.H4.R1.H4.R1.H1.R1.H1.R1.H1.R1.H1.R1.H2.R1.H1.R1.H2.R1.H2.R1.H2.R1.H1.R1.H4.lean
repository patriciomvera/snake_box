import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 7231862355198526914592) (lf 57349)) (node (lf 8265006124671624773776) (lf 9150566931048665137180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758931077) (lf 134700106678280) (lf 13758931077) (lf 13758931077)) (node (lf 61030076801067) (lf 1103496271069052996) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 855785095410728998) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 1035930175722176564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 1130534357749841932) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 747687700647411720) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 981886982677020730) (lf 1071965575314260038) (lf 10403111059)) (node (lf 4362477613) (lf 1035930175722405946) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 1103478676466827296) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 8559955859918876213260) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 136348770959446) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 1035940071595622476) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 1103489672254357546) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7305658332095684329492) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3457393) (lf 999913477223612448) (lf 1138823)) (node (lf 3557072931) (lf 1116987273641361452) (lf 3557072931) (lf 3557072931)) (node (lf 14564335815) (lf 138000520839176) (lf 14564335815) (lf 14564335815)) (node (lf 7315497005) (lf 1130534361642156102) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 94567328809004) (lf 999907980068044838) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 1117004865827602484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 1130514567077117972) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 792726996127137800) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 981890277923356683) (lf 8781587032269226901566) (lf 10537312403)) (node (lf 417811) (lf 918839882871832640) (lf 417811) (lf 417811)) (node (lf 9224371956933029675162) (lf 1103509462792863776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 8781343810401557757964) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 1117015860944044043) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 123152416637012) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 1103486374122078256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 999887088273063958) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7231916400593078714404) (lf 1409392645)) (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 16443490312) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040706222) (lf 1103512764549021776) (lf 16040706222) (lf 16040706222))) (node (node (lf 1433735) (lf 105562176487476) (lf 7453340383171314171946) (lf 1433735)) (node (lf 6936768500368374268044) (lf 1035947767908483124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206735) (lf 1130507970141470742) (lf 15101206735) (lf 15101206735)) (node (lf 2056411) (lf 891817184522125320) (lf 2056411) (lf 2056411))) (node (node (lf 12416458901) (lf 1008918473160097803) (lf 12416458901) (lf 12416458901)) (node (lf 16644571321) (lf 105560230510656) (lf 16644571321) (lf 16644571321)) (node (lf 123160269275294) (lf 1130517866685792292) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 7084324429206577840156) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 1035953265466703958) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805324288199) (lf 1130534360165761072) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 122058139942934) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 9060401163) (lf 7453367401470543560740) (lf 1237127)) (node (lf 7046832167) (lf 8412697176895033917484) (lf 7046832167) (lf 7046832167)) (node (lf 981897982089117834) (lf 1130496974353940492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657385143260282928) (lf 122055722958856) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5436219409) (lf 126453166161972) (lf 7969930285327948841008) (lf 5436219409)) (node (lf 7449600047) (lf 8043645209526441345082) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 1130500273828397082) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1810621) (lf 1044953867785797640) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 9060565076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150619963546) (lf 1026932871938080844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345375905) (lf 1130512369261789222) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 999917873928011788) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919820304) (lf 8265006121918684200988) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 9150612004428334268512) (lf 13624729795) (lf 13624729795)) (node (lf 8121032807) (lf 1130511271360757822) (lf 8121032807) (lf 8121032807)) (node (lf 3440987) (lf 6493992588950267789338) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3424615) (lf 7305658338692754096160) (lf 548869)) (node (lf 3422904355) (lf 9150611967044938924060) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 134700509380616) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535279146) (lf 1130534361507938372) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81000834017453136398098442) (lf 85769020735499) (lf 936849888703545382) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 105558888153140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1103472078591655956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 891802890870751240) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 1035930178205564986) (lf 122059750834256) (lf 14161240211)) (node (lf 864788446912544912) (lf 981886980462428218) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1130507970812559392) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 1035947770123173978) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 123151745466452) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264581) (lf 1103492970789290026) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473723) (lf 8560036929110215540756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3424627) (lf 6272640672762163413028) (lf 1204363)) (node (lf 3020201989) (lf 8264979109117012951084) (lf 3020201989) (lf 3020201989)) (node (lf 15638077637) (lf 138001460477960) (lf 15638077637) (lf 15638077637)) (node (lf 130307430383788) (lf 1103500669518282826) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 647199) (lf 1008900880973791243) (lf 8781587019075087368230) (lf 647199)) (node (lf 11068532859376786243596) (lf 125351037141044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 138003608666132) (lf 16040730831) (lf 16040730831)) (node (lf 206716307144808) (lf 855780690384781320) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 47830836371475) (lf 1026926274868150283) (lf 1044957172092174398) (lf 47830836371475)) (node (lf 29140480991253) (lf 9150503900445091135552) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 1130496975964553252) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 7231844329804901122060) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939724) (lf 125351439925259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744825) (lf 1117018059967332436) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 1130512369932877872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 6494001593950499291158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 8560081973902582349860) (lf 4630814725)) (node (lf 385063) (lf 94563772039212) (lf 385063) (lf 385063)) (node (lf 99739700883462732043010058) (lf 134706147213320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976913) (lf 1103512765085892696) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695919) (lf 9060384820) (lf 855785096081817648) (lf 1695919)) (node (lf 8707709974640019669132) (lf 1035951066443415604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 1103496267982045206) (lf 15101206673) (lf 15101206673)) (node (lf 2056429) (lf 1044939574134423560) (lf 2056429) (lf 2056429))) (node (node (lf 101165808402580) (lf 112157300195335) (lf 101165808402580) (lf 101165808402580)) (node (lf 1414164371814629418) (lf 8486484164185122619456) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556769360) (lf 1103509463061299236) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473693) (lf 7010555458514021908492) (lf 3473693) (lf 3473693))) (node (node (lf 14966579355) (lf 774704904928591900) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 136347495776342) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 7969930271034297679894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 774704907143184412) (lf 6494019617145101828134) (lf 1138699)) (node (lf 7046733833) (lf 8412724198492798189612) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 1130507969470382092) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 101165136265224) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 136347495333895) (lf 8560262124484747264048) (lf 11879587985)) (node (lf 16040468655) (lf 864793390150582330) (lf 16040468655) (lf 16040468655)) (node (lf 48934106587207) (lf 1130512368456482842) (lf 48934106587207) (lf 48934106587207)) (node (lf 3129406) (lf 5903624713299868942348) (lf 3129406) (lf 3129406))) (node (node (lf 102815008792731) (lf 136347495596043) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 981896874993303628) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005126304) (lf 1130517866820010022) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391789) (lf 6272586620770541846548) (lf 3391789) (lf 3391789))) (node (node (lf 106113677910173) (lf 8486421093999130017820) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1035953265735155812) (lf 15235375299) (lf 15235375299)) (node (lf 860261) (lf 936853183950094398) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 7010510430214329516058) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 8781397864592202580000) (lf 548883)) (node (lf 12013838499) (lf 864785690750517292) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854511622) (lf 134701180551176) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315742821) (lf 1130517868967493702) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 1116978478823964700) (lf 1071957877524906022) (lf 95118293049477)) (node (lf 837765199679471754) (lf 1035933474257109044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1130496974890811412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 101166210138120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122323) (lf 102263910383674) (lf 1071975470918910040) (lf 46732801122323)) (node (lf 105564995944592) (lf 1008908578226700346) (lf 105564995944592) (lf 105564995944592)) (node (lf 190221619118106) (lf 1130512368859136032) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211529) (lf 6493947545257412608012) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 1117012563415990362) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 136347495612500) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280612) (lf 138003608846378) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 122058139926548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3375481) (lf 7969741127546529169444) (lf 1597587)) (node (lf 6778298373) (lf 8043645201829859950636) (lf 6778298373) (lf 6778298373)) (node (lf 118761216065732) (lf 134703462531080) (lf 118761216065732) (lf 118761216065732)) (node (lf 909415) (lf 1130534361910591562) (lf 909415) (lf 909415))) (node (node (lf 1187975) (lf 1035922479140667403) (lf 1044957170481561638) (lf 1187975)) (node (lf 95119232770189) (lf 119852807929908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1130488178931875862) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 1044931877552914440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671546515) (lf 105560230330379) (lf 8781695123058330501190) (lf 10671546515)) (node (lf 1387172460461588500) (lf 1026926274868314176) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101304989) (lf 138001058660388) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 828752500785184780) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 126450951569419) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 1008926169741606998) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208364209916567371814) (lf 1130517867491098672) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3162443) (lf 828755799991205910) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 936849888569327652) (lf 11074183301)) (node (lf 1035923583015338118) (lf 94565114216492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 1130485979237498892) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449747505) (lf 138004683014254) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214731789) (lf 119852807651339) (lf 122058140155952) (lf 2214731789)) (node (lf 3288719399) (lf 125351439925300) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103509462121775126) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 1044942872669356040) (lf 2105581) (lf 2105581))) (node (node (lf 118759605141654) (lf 1117004865827602443) (lf 118759605141654) (lf 118759605141654)) (node (lf 105016045559979) (lf 1008911876761583680) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025212113) (lf 1103478676869480486) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 936849886958714892) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 981870486713958428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570601027) (lf 9150593986731289870426) (lf 5570601027) (lf 5570601027)) (node (lf 8781695141208057757862) (lf 138002669437008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 8781695096670051434518) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 918820090991050763) (lf 828759099599880230) (lf 614411)) (node (lf 1333122667527831560) (lf 1026915280154820652) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12249124497688531386380) (lf 936825696159399948) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1666395640378834994) (lf 909809593067159560) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1204243) (lf 864793387331960843) (lf 972881985465417790) (lf 1204243)) (node (lf 12819226791) (lf 918836585679126586) (lf 12819226791) (lf 12819226791)) (node (lf 1540279456911474710) (lf 138003608715290) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 17248821441) (lf 6493920523659648335884) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073885339) (lf 125353386082390) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 1117004865827684428) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 1103509463195516966) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 6272613642368306118676) (lf 3391797) (lf 3391797))) (node (node (lf 10805813393) (lf 1008892084881113116) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 137998105485324) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257893) (lf 1130522266477199422) (lf 15638257893) (lf 15638257893)) (node (lf 3490145) (lf 999890387076431898) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8781442900588476366880) (lf 1138821)) (node (lf 15235080355) (lf 1008900880973856812) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 137999849668616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893005) (lf 138003609075782) (lf 893005) (lf 893005))) (node (node (lf 6346382602072256233604) (lf 837764098019508268) (lf 7674728331454972461094) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 981896874993221684) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 138001058529300) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 972868784883023880) (lf 958549) (lf 958549))) (node (node (lf 10182836931262867980292) (lf 918839882200645643) (lf 999907981678657598) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 1035930175990972474) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066955) (lf 1103500666699710496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7453178237092054122508) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 123154362876000) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 119853881704532) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474179749) (lf 1130534359763107882) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 999913476418306068) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3473785) (lf 7010528450110397169700) (lf 872488965)) (node (lf 94569074278532) (lf 864785693569187884) (lf 94569074278532) (lf 94569074278532)) (node (lf 127557846040772) (lf 134704133701640) (lf 127557846040772) (lf 127557846040772)) (node (lf 7449960527) (lf 138003609157712) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302667) (lf 1116987274648551468) (lf 909828291207708714) (lf 1302667)) (node (lf 130304007577765) (lf 7114244148) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 1130494776001740822) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360888) (lf 118759604551688) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563860629) (lf 112159514853452) (lf 1044957173837004888) (lf 14563860629)) (node (lf 170428463464486) (lf 981890277923536960) (lf 170428463464486) (lf 170428463464486)) (node (lf 123160269373646) (lf 1130512369127571492) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227927) (lf 828753600296828940) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 136348502524010) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 1026943867054456918) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643239) (lf 138003608895536) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 999895884366217238) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 3473791) (lf 1071957877390688292) (lf 73735)) (node (lf 3288653861) (lf 1035922479141011500) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 1103472078054785036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047094321) (lf 666609712007053320) (lf 7047094321) (lf 7047094321))) (node (node (lf 3288473609) (lf 125351036878859) (lf 999903582692556848) (lf 3288473609)) (node (lf 4228243499) (lf 136347495776308) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1130493676758532122) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1044946171204288520) (lf 2007261) (lf 2007261))) (node (node (lf 32437539397651) (lf 123154362794068) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 1035933474525855808) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025113761) (lf 138001058676774) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408169) (lf 7453367388276404027404) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293661) (lf 8264979100320919928860) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 9150621008329054142554) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 134705745166440) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 7674566195271317061658) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1663115) (lf 85770967367708) (lf 7674638259462424887334) (lf 1663115)) (node (lf 58827831861283) (lf 1116987273641803820) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301387) (lf 122055186882572) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007251) (lf 891797393312530440) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 102263641784378) (lf 936856486981271620) (lf 10134659219)) (node (lf 1450033) (lf 102261695610938) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1103472079396962336) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 7114244107) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 1008918473831350348) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024035) (lf 1103478677137915946) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 7674566191972782178324) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938193) (lf 1116978477548617756) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565910645915652) (lf 138002266234954) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61030211084331) (lf 1130531062570352702) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 122058139975706) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 8560027928508030550048) (lf 90117)) (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 137998641561608) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 1103500669115629636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1026906483658555403) (lf 882806693175001126) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 102261695397940) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 1103464382010146836) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 792723697592205320) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1008908580441292858) (lf 936859785516154954) (lf 12013723795)) (node (lf 532529) (lf 102261695627322) (lf 532529) (lf 532529)) (node (lf 1843417) (lf 1130500274231050272) (lf 1843417) (lf 1843417)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1008926169741606923) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 9150621000632472748108) (lf 4228341791) (lf 4228341791)) (node (lf 15504007363) (lf 1130511270018580522) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 7453232284685629177876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3482023) (lf 8560226086891635212320) (lf 1204359)) (node (lf 6778298403) (lf 7084387488397454164012) (lf 6778298403) (lf 6778298403)) (node (lf 15638077639) (lf 16443179016) (lf 15638077639) (lf 15638077639)) (node (lf 15906676941) (lf 936859781019861066) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 94567328825388) (lf 8781541983078813581350) (lf 253969)) (node (lf 11068532859376786292772) (lf 5772050484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 936830094205911060) (lf 14027448523) (lf 14027448523)) (node (lf 16645021926) (lf 855777391849848840) (lf 16645021926) (lf 16645021926))) (node (node (lf 10537312389) (lf 1008911878707740736) (lf 999917877283455038) (lf 10537312389)) (node (lf 12550824099) (lf 8412634137495366893632) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 1130534359092019232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 6272613637970259607564) (lf 3211535) (lf 3211535))) (node (node (lf 6936696433977169445004) (lf 1117015862219309152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421857) (lf 1117015860944044116) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041038983332) (lf 1130507971886301232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227973) (lf 6125057705276382412822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 125355869642884) (lf 8412634126500250615852) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 16846143496) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1130534362313244752) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 105557411659787) (lf 8781505956480817807402) (lf 1695879)) (node (lf 8707709976289488486564) (lf 119853881704500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206733) (lf 1103490770423824406) (lf 15101206733) (lf 15101206733)) (node (lf 2056379) (lf 909831583300042760) (lf 2056379) (lf 2056379))) (node (node (lf 14563942549) (lf 1008918476045942860) (lf 14563942549) (lf 14563942549)) (node (lf 1531963) (lf 1116998268757917760) (lf 1531963) (lf 1531963)) (node (lf 122610177917086) (lf 1103500666968145956) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277083) (lf 7010528436916257636364) (lf 3277083) (lf 3277083))) (node (node (lf 14966595743) (lf 774704903452196892) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 125351439925334) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805324288167) (lf 134702926594110) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 1071957876451164182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 136348770959367) (lf 8560172045895129923620) (lf 1368199)) (node (lf 7046750217) (lf 8486484153190006341676) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 1103478675124649996) (lf 1679437) (lf 1679437)) (node (lf 1657385142991847472) (lf 1044916484389896200) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10805715085) (lf 9060565044) (lf 999913478297354288) (lf 10805715085)) (node (lf 11879702699) (lf 8265006138411358617658) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623764) (lf 134702523695130) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445858999802391134396) (lf 1071984262045827080) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85232590831888008332066826) (lf 7114227723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224218816401005428890) (lf 1035940071327039564) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397716005191888) (lf 1103492970520854566) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260715) (lf 5682272796012252938260) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516225552) (lf 8412580074508629049372) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 1035951066711900256) (lf 14161600707) (lf 14161600707)) (node (lf 860263) (lf 1103490773108179006) (lf 860263) (lf 860263)) (node (lf 3473755) (lf 7231862351899992031258) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 7453232291282698944544) (lf 155659)) (node (lf 6644129827) (lf 1035913683316555804) (lf 6644129827) (lf 6644129827)) (node (lf 12027664488512300269574) (lf 137999044263944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355929156955920744490) (lf 1130514570432561222) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293082253) (lf 85771235967004) (lf 972878685722574886) (lf 95118293082253)) (node (lf 783720904639398026) (lf 981890277923356724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 1130493676355878932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 1044925280483049480) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 102261695397895) (lf 1044949475108126800) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 9150566947541339553850) (lf 105564995961004) (lf 105564995961004)) (node (lf 50033349713947) (lf 1103489671583268896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 1035947767908483083) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299262110) (lf 125351037157460) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930162520133) (lf 1130514568553513002) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506491) (lf 999895884231999508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3473779) (lf 6494001601647080685604) (lf 1335435)) (node (lf 6778363941) (lf 837764095804915756) (lf 6778363941) (lf 6778363941)) (node (lf 15638143173) (lf 134703328296968) (lf 15638143173) (lf 15638143173)) (node (lf 1957999) (lf 122059347632202) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 1008900883859898412) (lf 999917875672842278) (lf 647215)) (node (lf 97318390292645) (lf 126450682986548) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103509461987557396) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 936845484885409800) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5838659603) (lf 1035933476472012864) (lf 8781695118660283990078) (lf 5838659603)) (node (lf 1387172460461703204) (lf 105558888316992) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 1103478676735262756) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 7453205258689818394636) (lf 3326223) (lf 3326223))) (node (node (lf 8117414155484147122316) (lf 1117018060974129252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 126450951569492) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 1103492971191943216) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 828753600967917590) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 855785095276511268) (lf 10000375941)) (node (lf 843815) (lf 981879282807242796) (lf 843815) (lf 843815)) (node (lf 99740291179273090748661770) (lf 138004682096648) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976881) (lf 134705745477736) (lf 7449976881) (lf 7449976881))) (node (node (lf 7600842271574581133446) (lf 5637570571) (lf 891813893100847152) (lf 7600842271574581133446)) (node (lf 8707709976289488437388) (lf 123152416636980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1103500666028621846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056413) (lf 1071961172301299720) (lf 2056413) (lf 2056413))) (node (node (lf 118757994446996) (lf 112157300195339) (lf 118757994446996) (lf 118757994446996)) (node (lf 1414164371814629402) (lf 981890278997311552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556769312) (lf 1103512761596231716) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490077) (lf 855785093665898508) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 864776894657495068) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 138001998348358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 999913476552523798) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 85771235524636) (lf 828755801064947750) (lf 106507)) (node (lf 7046832137) (lf 1008900881645305900) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 1130511268005314572) (lf 59928820162629) (lf 59928820162629)) (node (lf 811091) (lf 855766396733407240) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 136348502523956) (lf 8781623053369664536624) (lf 14027071633)) (node (lf 11745452199) (lf 9150449853951027707962) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 1130514567479771162) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636487230) (lf 6051198665889813790732) (lf 25636487230) (lf 25636487230))) (node (node (lf 120407194837147) (lf 136348770959444) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 1008918473160179788) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397715736690848) (lf 1103500667102363686) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3457325) (lf 828747003763834900) (lf 3457325) (lf 3457325))) (node (node (lf 123705863954589) (lf 918820093004709916) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 9150621013826612281444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032805) (lf 1103496270666399806) (lf 8121032805) (lf 8121032805)) (node (lf 3375457) (lf 7305658335394219212826) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 7231916398394055458848) (lf 548899)) (node (lf 15235063971) (lf 918828887084269612) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 137999715434504) (lf 13893165251) (lf 13893165251)) (node (lf 7315742797) (lf 1103500669249847366) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 94561490010123) (lf 7674701309857208188966) (lf 112710479093893)) (node (lf 1417261) (lf 105560230330420) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1103478675661520916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 855775192826560520) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 1116994971229945914) (lf 127558248497256) (lf 46731190509573)) (node (lf 1466419) (lf 9150593969139103825978) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 1130514567882424352) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 828747003226963980) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638235) (lf 1117012562409111563) (lf 103914654638235) (lf 103914654638235)) (node (lf 105565935485086) (lf 1008926169741606996) (lf 105565935485086) (lf 105565935485086)) (node (lf 107598678076771388835266596) (lf 1103509463463952426) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 7674701299961603538964) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3408249) (lf 8560036937906308562980) (lf 1597603)) (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557309087940) (lf 138001997414408) (lf 127557309087940) (lf 127557309087940)) (node (lf 909391) (lf 1103500669920936016) (lf 909391) (lf 909391))) (node (node (lf 1302673) (lf 1035922481624170540) (lf 1071978768245833766) (lf 1302673)) (node (lf 130303739125925) (lf 123151745466420) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 1130491477466808342) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 104465953177608) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 8560262142076933308496) (lf 86871553228934)) (node (lf 4228276247) (lf 1035933474257272896) (lf 4228276247) (lf 4228276247)) (node (lf 14832738461) (lf 1130507971080994852) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 7010501415318493364236) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 126453166194790) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 1026940568519524438) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208364209916567142438) (lf 1103500667773452336) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 972878685588357156) (lf 13221666949)) (node (lf 126455045701766) (lf 1116987273641623596) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 693631316280950796) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315726417) (lf 1071984262515638376) (lf 7315726417) (lf 7315726417))) (node (node (lf 3288473613) (lf 119856096297012) (lf 1044936280431722544) (lf 3288473613)) (node (lf 4228259887) (lf 1117018059967332404) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1130534358420930582) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 122059078811656) (lf 2105565) (lf 2105565))) (node (node (lf 118759605141652) (lf 1117004867103031372) (lf 118759605141652) (lf 118759605141652)) (node (lf 105016045559963) (lf 9150593972437638709312) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025179345) (lf 1130500274633703462) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 1071957875780075532) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 85769020932124) (lf 1318945) (lf 1318945)) (node (lf 6644342851) (lf 1026940568922259546) (lf 6644342851) (lf 6644342851)) (node (lf 9076843046387410583718) (lf 134704671424600) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 6125039693076896153626) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 918820095219302428) (lf 7010555472807673069606) (lf 1155211)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 1103496267310956556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023669) (lf 122055857192968) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 864793392365174842) (lf 122058542874686) (lf 1543675923)) (node (lf 16040452263) (lf 102260353433658) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1103509462390210586) (lf 1777753) (lf 1777753)) (node (lf 141303889002688) (lf 828743704692031500) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120409073868947) (lf 126452897726550) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 8486484170782192386124) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181475939) (lf 1130531060959739942) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 828750302298767380) (lf 3424565) (lf 3424565))) (node (node (lf 12953329821) (lf 1026906483659030556) (lf 12953329821) (lf 12953329821)) (node (lf 55531042021381) (lf 137999716098084) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712016103) (lf 138003609010238) (lf 16712016103) (lf 16712016103)) (node (lf 3514795) (lf 828755800259641370) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 999903581618815008) (lf 1204357)) (node (lf 12013887651) (lf 1026915279751774252) (lf 12013887651) (lf 12013887651)) (node (lf 14027382981) (lf 134701583253512) (lf 14027382981) (lf 14027382981)) (node (lf 892973) (lf 1103509465343000646) (lf 892973) (lf 892973))) (node (node (lf 7526974222789667537028) (lf 864785690750451723) (lf 999906880556400678) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 1026932871938015284) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 122056931065864) (lf 958517) (lf 958517))) (node (node (lf 10182981046450943836164) (lf 105562176651328) (lf 7969930293024530235454) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 9150620990736868098106) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 122056529059872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7674539165976971395084) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 123152416636939) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 1117012562409111636) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229124) (lf 101166881873968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 5903651740395191353366) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 7453250307880231714852) (lf 1409359877)) (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 138002668584968) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 1103509466014089296) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 936849888971980842) (lf 1433739)) (node (lf 130304007577741) (lf 136347495612468) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 1130496975025029142) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854497302812229816) (lf 14899675144) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458903) (lf 112159246434380) (lf 8781695132953935151192) (lf 12416458903)) (node (lf 170428463464470) (lf 1008911876090413120) (lf 170428463464470) (lf 170428463464470)) (node (lf 1008928926708908190) (lf 1103492970386636836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 7010510422517748121612) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 136347495776267) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 1035951066443415638) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726957799) (lf 1103509463866605616) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 855785094336987158) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 3506559) (lf 7674701308757696561188) (lf 188423)) (node (lf 2617548809) (lf 94565114232876) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 1130493675819008012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657385143260479568) (lf 855760899175186440) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5435957257) (lf 125353654517812) (lf 8560145030894435418160) (lf 5435957257)) (node (lf 7449468971) (lf 7527136375461634375738) (lf 7449468971) (lf 7449468971)) (node (lf 119860928987282) (lf 1130494776270176282) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 972891874627551240) (lf 2007229) (lf 2007229))) (node (node (lf 50029725442067) (lf 125353386082388) (lf 50029725442067) (lf 50029725442067)) (node (lf 102816351084699) (lf 9150620994035402981440) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490593) (lf 1130507971215212582) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 8560172032700990390284) (lf 3457321) (lf 3457321))) (node (node (lf 10625612834976808796176) (lf 837755299711893532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 1117012562409242714) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 134706147819630) (lf 7047274597) (lf 7047274597)) (node (lf 3277145) (lf 999887088541499418) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155085) (lf 85767678558219) (lf 7969786164642314584102) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 864793387331960884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 138003608600588) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 882793492458504200) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 102263910219834) (lf 936857586492899398) (lf 10403094675)) (node (lf 401455) (lf 1116994970223018042) (lf 401455) (lf 401455)) (node (lf 66526963769429) (lf 1130493677161185312) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 9329000534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 8486529206778466173004) (lf 4362592315) (lf 4362592315)) (node (lf 106993846205060452603936802) (lf 1130500274902138922) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3359031) (lf 6272640663966070390804) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454621) (lf 8412697168098940895260) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543875) (lf 16846143605) (lf 15369543875) (lf 15369543875)) (node (lf 59930565173323) (lf 1071961172771455038) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391845) (lf 8781559990880253329434) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 6272640670563140157472) (lf 155653)) (node (lf 2885984291) (lf 1008892085552283676) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 134700240912392) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164705535475786) (lf 1103509465208782916) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81000833945388945089052676) (lf 1026906486276390940) (lf 891813892429758502) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 918839882200645684) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 1130485979774369812) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 101166075904008) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1026922978950807610) (lf 1044946176573243466) (lf 14161207443)) (node (lf 106114751783085) (lf 1116994970223034426) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 134702523744288) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 1008926172627337306) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 1117004865827848268) (lf 516155) (lf 516155)) (node (lf 15504007331) (lf 1103490771766001706) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7674593213570546450452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3359091) (lf 8781587015776552484896) (lf 1335431)) (node (lf 55528894275619) (lf 837764094328520748) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638143175) (lf 16845832200) (lf 15638143175) (lf 15638143175)) (node (lf 15906676909) (lf 1103496271471706186) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 981879282806915083) (lf 7969930279830390702118) (lf 385041)) (node (lf 11068532859376786292748) (lf 119852807913524) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 1130517865612050452) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 891806189405683720) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 1008911876090232843) (lf 8560262132181328658494) (lf 85771907383428)) (node (lf 12550824083) (lf 8486421113790339317824) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 1103473179177041956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 828750301761896460) (lf 3244303) (lf 3244303))) (node (node (lf 8117288054694580748428) (lf 1035953267681312868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 1035953265466703956) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1103489672657010736) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 6272631657866327261206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 1368103) (lf 918828889097732140) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 134705744510984) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 134705074339928) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 112155286732811) (lf 7969930282029413957674) (lf 1433759)) (node (lf 8707655931444491223180) (lf 1117012562409111604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432081) (lf 1130512368188047382) (lf 14027432081) (lf 14027432081)) (node (lf 25502318700) (lf 936853181466918920) (lf 25502318700) (lf 25502318700))) (node (node (lf 14564139157) (lf 1026932874287022156) (lf 14564139157) (lf 14564139157)) (node (lf 34638576050203) (lf 8265123235300205346880) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 134705073913892) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7453250294686092181516) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 8043555121041219354652) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 1117018059967332438) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608413863) (lf 138001461477438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 999903580947726358) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 136348502523915) (lf 7969930278730879074340) (lf 1630343)) (node (lf 3288637449) (lf 981879283881033772) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921925) (lf 1130500272888872972) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657384043480219696) (lf 747680004065902600) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11879456909) (lf 7113965579) (lf 8560226095687728234544) (lf 11879456909)) (node (lf 11879702695) (lf 8412580091001303466042) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 138001058578458) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3129454) (lf 5534689831825006821388) (lf 3129454) (lf 3129454))) (node (node (lf 85232590957989897477251082) (lf 9329000532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227823600260169882) (lf 112157300260940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8302034753247350751392) (lf 1130514568285077542) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309867) (lf 5903633724897170210836) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516209168) (lf 8486367050803601473564) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235342531) (lf 9150621011627589025888) (lf 15235342531) (lf 15235342531)) (node (lf 8121032807) (lf 1130512370872401982) (lf 8121032807) (lf 8121032807)) (node (lf 3490139) (lf 6272640667264605274138) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 7674593220167616217120) (lf 548875)) (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 134700912082952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 936857581996605510) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 1116978478555529244) (lf 122058140074022) (lf 112710479126669)) (node (lf 837765199746654346) (lf 1008911876090232884) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707800064226900869260) (lf 1103473178103300116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 765703198936973320) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 102263641948218) (lf 1071971072872398928) (lf 1220629)) (node (lf 97318457409680) (lf 8412724206189379584058) (lf 97318457409680) (lf 97318457409680)) (node (lf 190221619183690) (lf 1130511269347491872) (lf 190221619183690) (lf 190221619183690)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 119853881704459) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935583406) (lf 126450683002964) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731139018789) (lf 1130517867088445482) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8560081965106489327636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3506547) (lf 828753601907441700) (lf 1597579)) (node (lf 3557072901) (lf 7527136367765052981292) (lf 3557072901) (lf 3557072901)) (node (lf 15638143185) (lf 138001863180296) (lf 15638143185) (lf 15638143185)) (node (lf 7449960551) (lf 138003609108554) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708679) (lf 8560262118987189125158) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 7114227764) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1130531059751780372) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 972874282441244680) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5838725143) (lf 1035933474257109003) (lf 999913479773749318) (lf 5838725143)) (node (lf 1387172460461703188) (lf 981890277923520576) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853149) (lf 1130500274499485732) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7674566187574735667212) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615890572) (lf 1117018059967332363) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744817) (lf 1117019159478976596) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 1130514568956166192) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 7674593214670058078230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 891813892295540772) (lf 11074117765)) (node (lf 127005338427555) (lf 1008900880974118956) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385855918090) (lf 1103463281961631756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449944145) (lf 138004280361064) (lf 7449944145) (lf 7449944145))) (node (node (lf 1187857) (lf 9328820276) (lf 936849889374634032) (lf 1187857)) (node (lf 1433647) (lf 1117015860944044084) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 134705073799190) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 891820483057057800) (lf 2056381) (lf 2056381))) (node (node (lf 972878685320429716) (lf 112159515033676) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1414164371814563866) (lf 9150566950839874437184) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556703776) (lf 1130534359360454692) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522845) (lf 882806691430170636) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 85767544537116) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 138002266783818) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473749) (lf 8781587010278994346006) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 837755301926486044) (lf 7453250308979743342630) (lf 221195)) (node (lf 1333122667527847972) (lf 9150593961442522431532) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 882787994900283400) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 136347495333899) (lf 891817192172601406) (lf 14027202705)) (node (lf 12819226795) (lf 8043699252721969889338) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 936833392740794394) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 6124985642184786214924) (lf 17249018081) (lf 17249018081))) (node (node (lf 102814874558611) (lf 119855827861590) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 1035940071327055948) (lf 12953559213) (lf 12953559213)) (node (lf 9445746396616225063072) (lf 134705073930278) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522861) (lf 7010456383720266088468) (lf 3522861) (lf 3522861))) (node (node (lf 12953329823) (lf 1035913683047972892) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 1117018059967381604) (lf 1613893) (lf 1613893)) (node (lf 991337) (lf 1130517868430622782) (lf 991337) (lf 991337)) (node (lf 3408225) (lf 7453232287984164061210) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 7674638256163890004000) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 94563771777068) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 91267317153800) (lf 15503777987) (lf 15503777987)) (node (lf 7315742765) (lf 122059079196742) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 94567328546860) (lf 999903582021468198) (lf 112711552835717)) (node (lf 26941055131685) (lf 1116998268757737524) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130500273425743892) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 891803990382395400) (lf 991349) (lf 991349))) (node (node (lf 46732801187861) (lf 1116994970222805003) (lf 130856783380590) (lf 46732801187861)) (node (lf 434227) (lf 1026922976736215098) (lf 434227) (lf 434227)) (node (lf 1558295504352788506) (lf 1103496268653133856) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 7010456379322219577356) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 1117012563684425818) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844126878) (lf 1026940568519524436) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304034852) (lf 1130531061228175402) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 999906879348441108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 6494019616045590200356) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 8412580083304722071596) (lf 125905692565667) (lf 125905692565667)) (node (lf 127557845958852) (lf 134703730999304) (lf 127557845958852) (lf 127557845958852)) (node (lf 909359) (lf 122059750285392) (lf 909359) (lf 909359))) (node (node (lf 1433745) (lf 94565113888779) (lf 8781695105466144456742) (lf 1433745)) (node (lf 103915728511141) (lf 125351037157428) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 108863999754248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805764245) (lf 1116998268757737483) (lf 8781623070961850581072) (lf 10805764245)) (node (lf 3422871575) (lf 105560230494272) (lf 3422871575) (lf 3422871575)) (node (lf 123710025195727) (lf 1103489671851704356) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326229) (lf 8560027917512914272268) (lf 3326229) (lf 3326229))) (node (node (lf 4228128799) (lf 1117019159478976523) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 119853881704534) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777123) (lf 122057602801712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 999892585831284758) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 122058140057636) (lf 13221798021)) (node (lf 126455515504774) (lf 1008900880974135340) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410282221763) (lf 1130488178260787212) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315726385) (lf 1103512766159634536) (lf 7315726385) (lf 7315726385))) (node (node (lf 5435957261) (lf 123154362794036) (lf 1071957878195994672) (lf 5435957261)) (node (lf 7449485359) (lf 126450951569460) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 1130491477735243802) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 1044943972181000200) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 9060401236) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 8486529200181396406336) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179297) (lf 101166210785318) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 7453340366678639755276) (lf 3277089) (lf 3277089))) (node (node (lf 53328528793629) (lf 7084387479601361141788) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 9150612001129799385178) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 16443490488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 6272613645666841002010) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1269899) (lf 85767544340491) (lf 7305703377987562766374) (lf 1269899)) (node (lf 58827831877675) (lf 1035922479409578028) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531337228) (lf 1130517865075179532) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056437) (lf 855768595756695560) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 918836583665713163) (lf 1071961177267748926) (lf 1812111379)) (node (lf 16040583343) (lf 1008908577555513402) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 1071941381562155034) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 6862900449933387776138) (lf 126450683002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 981896876067078220) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1103512761730449446) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7010483405318030360596) (lf 3473717) (lf 3473717))) (node (node (lf 15100813469) (lf 1035913683047989276) (lf 15100813469) (lf 15100813469)) (node (lf 11953868503918561476612) (lf 137999850315814) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016101) (lf 1044939575007182910) (lf 16712016101) (lf 16712016101)) (node (lf 3539297) (lf 7453250302382673575962) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 8560145022098342395936) (lf 1335429)) (node (lf 15235113123) (lf 1035922479140732972) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 138000118136840) (lf 14564253893) (lf 14564253893)) (node (lf 7315693645) (lf 1130531063107223622) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 918828891312324652) (lf 8781532975879558823974) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1035940071326974004) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1103490770289606676) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1044926379994693640) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645553156114) (lf 105558753935371) (lf 999913479236878398) (lf 10182981059645553156114)) (node (lf 483379) (lf 1116994970223198266) (lf 483379) (lf 483379)) (node (lf 120410684874907) (lf 134705073881120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 999883789067042828) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 123154631311456) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 1026943867054456916) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229092) (lf 134702523875376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 6051225692985136201750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 828759099465662500) (lf 2483101701)) (node (lf 1026915284114751620) (lf 918828887621337132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 134704670638088) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902830) (lf 1130531063778312272) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1044936280029069354) (lf 1695883)) (node (lf 103915460010125) (lf 1008926169741606964) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 1103478675795738646) (lf 14027448525) (lf 14027448525)) (node (lf 9187586568371679461560) (lf 127555697704968) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942551) (lf 981896874993221643) (lf 14563942551) (lf 14563942551)) (node (lf 170427658059798) (lf 1026926274868330560) (lf 170427658059798) (lf 170427658059798)) (node (lf 123160269373598) (lf 1130514568150859812) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162395) (lf 7305658327697637818380) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 136348770959466) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 123152416637014) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 1130531061630828592) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 936849887629803542) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 3539327) (lf 8560145024297365651492) (lf 319495)) (node (lf 7046750245) (lf 1116987273641639980) (lf 7046750245) (lf 7046750245)) (node (lf 981897982156300426) (lf 1103473177566429196) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657385143260479536) (lf 747678904554258440) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3288604689) (lf 126452897726516) (lf 999907980739133488) (lf 3288604689)) (node (lf 4228243495) (lf 864793388674187322) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 765696606900404250) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 122059749982216) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 126452897726548) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 1116998268758081600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890896033) (lf 1103489671985922086) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162411) (lf 999910177346502668) (lf 3162411) (lf 3162411))) (node (node (lf 10625756950164884652048) (lf 864776896133988380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 8486529217773582450784) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 138004682702958) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 6125057707475405668378) (lf 3359067) (lf 3359067)))) (node (node (node (lf 24740957921293) (lf 981870486713761803) (lf 8560081975002093977638) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 981886979388424244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1103509461450686476) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 936836688792256520) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 981886982408585274) (lf 122059079745606) (lf 12013707411)) (node (lf 4362477613) (lf 1008908577555529786) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248486510676) (lf 1130494776672829472) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 136348502523990) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 1026932872340865100) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 138001058709546) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 6494001592850987663380) (lf 3408183) (lf 3408183))) (node (node (lf 15100813457) (lf 8486484144393913319452) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 134699569741832) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930565173291) (lf 1130534361105285182) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424613) (lf 999913476820959258) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 828753601639006240) (lf 286725)) (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 137998775795720) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13355938164705535475754) (lf 1103512763743715396) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 81000834017446539126980612) (lf 1035913683047514123) (lf 909828290939273254) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 105558753935412) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 1130488178797658132) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 855774093314916360) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1035930175722176523) (lf 972891881070067792) (lf 12013756563)) (node (lf 106114751766673) (lf 8486484160886587736122) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040025) (lf 138001058627616) (lf 2040025) (lf 2040025)) (node (lf 3482023) (lf 5903633720499123699724) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 1026940568519524363) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 119852807929940) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 999890386673778708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3391859) (lf 8781695102167609573408) (lf 1597575)) (node (lf 3557138469) (lf 8043618180232095678508) (lf 3557138469) (lf 3557138469)) (node (lf 14564335813) (lf 134702925594632) (lf 14564335813) (lf 14564335813)) (node (lf 15906480301) (lf 1130517869235929162) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 981879286095626284) (lf 999913477626265638) (lf 647185)) (node (lf 11068532857727317475340) (lf 123151745450036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 134705073782804) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988130267224) (lf 101166881308680) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237015) (lf 1026926277217255488) (lf 8781623061066245931070) (lf 1237015)) (node (lf 102266595197074) (lf 918839884214009920) (lf 102266595197074) (lf 102266595197074)) (node (lf 9224371956382669815962) (lf 1130494776941264932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 7010483400919983849484) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615939732) (lf 1035953267949748324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389089) (lf 125351439925332) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 1103490772168654896) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 6493992586751244533782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 7969786163542802956324) (lf 4630683653)) (node (lf 319523) (lf 9150503889449974857772) (lf 319523) (lf 319523)) (node (lf 58829979607107) (lf 138004279394312) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449976937) (lf 1103509466550960216) (lf 7449976937) (lf 7449976937))) (node (node (lf 1695903) (lf 112159514787892) (lf 999913477894701098) (lf 1695903)) (node (lf 8707709976289488486540) (lf 1026943867054456884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 1130514567211335702) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105595) (lf 122058541875208) (lf 2105595) (lf 2105595))) (node (node (lf 14564139169) (lf 1035940071326973963) (lf 14564139169) (lf 14564139169)) (node (lf 32439015923739) (lf 8412697187890150195264) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 138003608797220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 999892585160196108) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 8264916049926136627228) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 126450951569494) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 134703329247300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 999907978994302998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1188959098322862084) (lf 774704900767711243) (lf 999917875538624548) (lf 1188959098322862084)) (node (lf 7046832165) (lf 9150566939844758159404) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921869) (lf 134702523580428) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 765694402843820040) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 9329000500) (lf 999917876343930928) (lf 14026940557)) (node (lf 12819243183) (lf 8486367067296275890234) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486509076) (lf 1130507970409906202) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 25636487230) (lf 5682263784414951669772) (lf 25636487230) (lf 25636487230))) (node (node (lf 85232590957989897410068490) (lf 136348502523988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 1117004865827668044) (lf 12953559227) (lf 12953559227)) (node (lf 9445746397716005191840) (lf 1103496269055787046) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375405) (lf 6125012668180596998164) (lf 3375405) (lf 3375405))) (node (node (lf 10805829789) (lf 864776897476165660) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 1117015860944126048) (lf 14161633475) (lf 14161633475)) (node (lf 8121032805) (lf 1130514569895690302) (lf 8121032805) (lf 8121032805)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 999890387479085088) (lf 286739)) (node (lf 11476967587) (lf 1116978477548781596) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504384708614) (lf 137999446966280) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893035) (lf 1103496271203270726) (lf 893035) (lf 893035))) (node (node (lf 112711552868493) (lf 1116978477548142603) (lf 1044936279760633894) (lf 112711552868493)) (node (lf 837764100167843978) (lf 1026926274868150324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132620) (lf 1130494775867523092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 792724797103849480) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 102261695397899) (lf 122060287705176) (lf 29139004465171)) (node (lf 105564995960976) (lf 8486511182484352008250) (lf 105564995960976) (lf 105564995960976)) (node (lf 190221619183642) (lf 1103490771094913056) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 119856096428122) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935583390) (lf 7114244180) (lf 105565935583390) (lf 105565935583390)) (node (lf 107598678076773038304280644) (lf 134705073963050) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7305658340891777351716) (lf 1335443)) (node (lf 6778429477) (lf 864785692227010604) (lf 6778429477) (lf 6778429477)) (node (lf 1044953874766020804) (lf 108859503460360) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 909419) (lf 1103509465611436106) (lf 909419) (lf 909419))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 8781623047872106397734) (lf 1187979)) (node (lf 130304007577771) (lf 136347495596084) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 1130534358286712852) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 122057602236424) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777031044682629126) (lf 1035933476740448320) (lf 8781623065464292442182) (lf 10256777031044682629126)) (node (lf 11363716796102272647188) (lf 1008911876090396736) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 134702523777060) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 8560009903114404757516) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 136347495776340) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 1103496269726875696) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 999890386807996438) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 909828290805055524) (lf 13221601413)) (node (lf 95668720124038) (lf 1026915279752036396) (lf 95668720124038) (lf 95668720124038)) (node (lf 99740291233317385788735498) (lf 1130484879725854732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944113) (lf 130856782831726) (lf 7449944113) (lf 7449944113))) (node (node (lf 1140957193) (lf 9060401204) (lf 972878686393663536) (lf 1140957193)) (node (lf 3288719403) (lf 1035953265466703924) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 138003608682518) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 909834881834975240) (lf 2105589) (lf 2105589))) (node (node (lf 118759605059732) (lf 1117004866834595916) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414162721943142426) (lf 8412724209487914467392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401054597152) (lf 1130496976098770982) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 85767678754844) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1008926170412744794) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 134704134553680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 999917874599100438) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 864776894657298443) (lf 999892586905026598) (lf 352267)) (node (lf 1333122667527847944) (lf 8486529189186280128556) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 59928820162573) (lf 1130514566540247052) (lf 59928820162573) (lf 59928820162573)) (node (lf 679987) (lf 891795194289242120) (lf 679987) (lf 679987))) (node (node (lf 936845490254913676) (lf 136348770959412) (lf 936853188446388286) (lf 936845490254913676)) (node (lf 16040452267) (lf 8486421110491804434490) (lf 16040452267) (lf 16040452267)) (node (lf 1540279456911474758) (lf 1130517866014703642) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 17249018049) (lf 6272559594774731063308) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 123154362794070) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 112157300277324) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 138003608813606) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7674539170375017906196) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454623) (lf 85769021194268) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 1117019159479009382) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835916005) (lf 1103500668712976446) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 7674593216869081333786) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 8560081971703559094304) (lf 1106053)) (node (lf 12013854883) (lf 981879282806980652) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 134701314785288) (lf 15503843527) (lf 15503843527)) (node (lf 893029) (lf 134705074192454) (lf 893029) (lf 893029))) (node (node (lf 112711552966797) (lf 837764092583575563) (lf 8560145025396877279270) (lf 112711552966797)) (node (lf 26941055131661) (lf 112155823800372) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 909818389160312840) (lf 958565) (lf 958565))) (node (node (lf 46732801122309) (lf 1116994971498381370) (lf 1071984267011932264) (lf 46732801122309)) (node (lf 3959857203) (lf 9150611983537613340730) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350171) (lf 1130517866417356832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7305604284502109274124) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 1035951066443415563) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 1035947767908483156) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 1103512761998884906) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 7674755343157132083220) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3449251) (lf 828755800930730020) (lf 1089541)) (node (lf 125905692565637) (lf 8486367059599694495788) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557846040774) (lf 138002265882632) (lf 127557846040774) (lf 127557846040774)) (node (lf 7449960551) (lf 134705074274384) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 94567328989228) (lf 855785095679164458) (lf 1695889)) (node (lf 97318390243469) (lf 126450683002932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1103473178237517846) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360920) (lf 114361557975048) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416376981) (lf 1116998270033264704) (lf 1071978771064406096) (lf 12416376981)) (node (lf 4228177943) (lf 1116998268757901376) (lf 4228177943) (lf 4228177943)) (node (lf 123710025195679) (lf 1103490771363348516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 6272640659568023879692) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1117012562409111638) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643271) (lf 134705074012208) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 828759098526138390) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1044936279626416164) (lf 1105927)) (node (lf 1035923583015338118) (lf 1026915279752052780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 1130491476795719692) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315529777) (lf 1130534363923857512) (lf 7315529777) (lf 7315529777))) (node (node (lf 2214731785) (lf 123154631229492) (lf 7674701315354766327856) (lf 2214731785)) (node (lf 3154468903) (lf 1117019159478976564) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1103472078994309146) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1071965570347876360) (lf 2007277) (lf 2007277))) (node (node (lf 32437673631771) (lf 119852807913483) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 1026926275271098432) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490641) (lf 134702523793446) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326241) (lf 7305793435686459179020) (lf 3326241) (lf 3326241))) (node (node (lf 53328528777233) (lf 8043618171436002656284) (lf 53328528777233) (lf 53328528777233)) (node (lf 6644359235) (lf 1035947768177016922) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 16846143672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 7010483408616565243930) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1400971) (lf 85771235786780) (lf 7453277330577507614758) (lf 1400971)) (node (lf 58827831894059) (lf 9150620983040286703660) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1103500665357533196) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 882790193923571720) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 918836587893719098) (lf 909834889216999492) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 1035930175722389562) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882133) (lf 1130534358689366042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 9060565078) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 9150566957436944203852) (lf 4362592315) (lf 4362592315)) (node (lf 6913024067) (lf 1130534359494672422) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 7453205263087864905748) (lf 3506485) (lf 3506485))) (node (node (lf 106113677893777) (lf 85769021210652) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940561512599404548) (lf 138000521404464) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355080093924) (lf 1103509464806129726) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309923) (lf 936849887898239002) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 8560172043696106668064) (lf 1597573)) (node (lf 1351717) (lf 94565113954348) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 134701985955848) (lf 15637995717) (lf 15637995717)) (node (lf 7315693613) (lf 1103512763877933126) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980976582794) (lf 94563637493771) (lf 7674737338654227218470) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 112157300195380) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 1130512368053829652) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1071947978161569800) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645083369476) (lf 105562176667712) (lf 8560226103384309628990) (lf 10182981059645083369476)) (node (lf 417827) (lf 918839882737614912) (lf 417827) (lf 417827)) (node (lf 9224371956933029675210) (lf 138003608764448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 8559982881516640485388) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 1117015861950873696) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 1035951066443415636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003056068993060733092) (lf 138001058758704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 999883789738131478) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7010555471708161441828) (lf 4630585349)) (node (lf 125355399856260) (lf 8043699245025388494892) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174317131) (lf 14899126280) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407076245678) (lf 1071971068376105040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 102263909990452) (lf 1071957877793341482) (lf 1302663)) (node (lf 130303739076749) (lf 1026940568519524404) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 1130500273559961622) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854496202495295672) (lf 130854232637448) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139159) (lf 981896878281670732) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1035933474257289280) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 1103496268921569316) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 7453232280287582666764) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 6862963500321660567580) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 1117015860944044118) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 1103512762401538096) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 972878684648833046) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 9060122635) (lf 7305793448880598712356) (lf 581639)) (node (lf 3288653833) (lf 8265123224305089069100) (lf 3288653833) (lf 3288653833)) (node (lf 981896882577490058) (lf 1130494775330652172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577299093589848621104) (lf 792714901499052040) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 5436088337) (lf 126450682724363) (lf 8781541988576371720240) (lf 5436088337)) (node (lf 7449468967) (lf 864793388808405050) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130496975293464602) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 122060286918664) (lf 1941693) (lf 1941693))) (node (node (lf 50031738740763) (lf 126450682986507) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 1008918473160163404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 1103490771497566246) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 7969930265536739541004) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225564) (lf 8043645193033766928412) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15235326147) (lf 1026943867457142880) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 1103489673596534846) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 6272631660065350516762) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42333143932933) (lf 981870490002604060) (lf 8781442903887011250214) (lf 42333143932933)) (node (lf 90068884532267570048622602) (lf 1008908577555300404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 1103512759985618956) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 1044923081459761160) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 981886979388424203) (lf 1044943977549987910) (lf 14161191059)) (node (lf 401453) (lf 1026922976333447226) (lf 401453) (lf 401453)) (node (lf 1549304248956297302) (lf 1130496975696117792) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3260675) (lf 999880490532110348) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 136347495612427) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 9150611993433217990732) (lf 532543) (lf 532543)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567))) (node (node (lf 15101075617) (lf 981870487788011548) (lf 15101075617) (lf 15101075617)) (node (lf 15369609413) (lf 137998104625160) (lf 15369609413) (lf 15369609413)) (node (lf 61030076801099) (lf 1130512371275055172) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 6493992592248802672672) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p38754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3467e8397036204dc60c8c8f00b2060491146f78df6481c9528ddd0d8232e437b81b319fa35bc8b992aca40f1b0c034806d00de336c6a781c724d91bde37d8cb900b6377495382d50d8602b439086f70e9e4aac9038cfca55b19446b452ab8d861b041c6839703c6151429c8d6ea553180c6b252a78d82127c2508d65233e3582952c0d918314a8e36085431add4a8607080aca53f0cac8e4834aa53b214c3c1529b8d8201e48cf845d18da11ec708529981ba036460752978656477c3545295836606dc66a52939aca16bc705529190821c6a8b0c6710d8a4584412528f8d2a4a3638686e8a51745243fc52899c224a0471c528781ce4a160268098a50721043af5281896249ba93fc1b1030602b4042927d8e4220fc38c527b8d8618bc58c520d8946483293cc49f0942382a381c7af015a1c0c39552778e4a02b293ac0ad081a1c94939c82f0f5549c602e805f1ac1483603986c12419498e36686c70d86498a937c6c10a8549b68f182ed24d700bc1485269a46e340a933c6c1093e1284932cdad233e36a2900c075240149268cf8e188df7377492486fb24c9491e36181c10729486603c84a301951bee919824305e2018c36186c124320e5412780b9018e06bc0e780330406083423092471b72016c6c88e2d0df60a5414b8c5aa4930bc403191ef2491499636686c70d86492c0e0926387920e32930c82f0e71497e39c882f0e4949763288c3aa4b7194467752598c06331a92bc06d00de337a92ac0e101b230ea929c04d04711cde039819b23f508c641f8736845308a4118822d143547fe8ff870ea4934924928c2f1249b018c127524985e201cc9228ddd0d8200cc92580c7035e073c0e084611b22080c924805b1a8e49346dc524f90321d0a926c265052a30dc37dc2db00de127c301827d0ebe1bec39180ad01ba347a925c2f1242d492617886c3072a491e0e781cb199d491636182150521490e102806f090611ec7048e3100920f3c00a52418f4e1d3a91fc6c3074a0e3291ec2e7242d48ee1cb838ca4730bc41ca52378322487a91ac8410e7d48ce36686c90d860b1c165807705da48ba918c2cb245f083c148522d895a150a3d3c83f0f4d48ae39f922990821c8a913c1c10d860b9c1d58390a44b1d3c0ee522383b6488605691ff0e9d487e36186c1243b01d40bc51fda3fa060c0398c80a4371b3436386c3071a0e5417383c8a4331b0c0e083a70721485e3618394a42b071c8f152138e6e20fc38752118ea2483e420872e84871b0c03b8242a41b11ec22e518980f24622905c855101f211c40752018d861b04900424385da0a3211dc23b003a090a904c6c3240f0e9c1c6520580ea4802901c5431ca137768fb8ddca40304040be51ff907e1c828fec17f0302060c6578c8123f7012c04c51f99c42467c71851f78d8602fc06083949bbb377417882e71aee370412f8c4a9bbb1b0c1c68c4b1bba0e946e0825f04ca35dc8fad1ef1a9947ce03191f185e247be106824ea3db097c6e051eb90b2208632e87078e0e20828f4d14b0d4d479e00f803304714796373870d90a21c34421c8430d89478e36186c123c301d40be47818962150a1c7c4b10ac50e361c780c507191c2e3858780a39347243c14219842e086434851b586de14cc8da47098e1220ea8efc8330ee3211c3b84705906a1c143ca839aa3bb03242a051cd8d8a15348e68844a3b7463401a47918e1a1e428ecc54b0d32133c3f787cb09c5475e107804d0479475638687910739474e3c8877b90a61dea8e8c30322dd473e2a487c9239b211c3f647738ee60e743828794a39721448e4c8530edd471e196918f8d8a463c3b951c5862a092c19c4829905219c23e5c8370f951f1e3e387dd90a61f728e1c7050efe0cea8e0c6710fc220dc41451bf89de1f1c3e9c8530fa546f6361835f06c20c8c14551bb906e1dca8dcc533011a07e40d451b7843a0bbc14551b583ee02340d451b386de1b8a8d8c2ed051146be175828aa35b1b9432d885110a6206a8d5c6a7235315248d3c835106e1fba8d2c37f0671468e108820f233946861af919d00ee083c176828a8abb0f842ae519f80f212ac1f084608d7f1bb435f43638d860da41b1519d8d860d8a8cdc0b3016e14ea39dc36d0dc50006004800500021264275840b025e1eb42e0c8190e7516de2db85c10d2146660e68132a32f02f40618034a32b185c8c9c6970b2a464636287fd231f20dc424518d8422084c348518b80f2310c8c4c4ad08c1461e03286b70d4210628c2c4b50195460e0e1853aa3031bbc35f517f8d421af28bec031024945ee2978492a2f31a7435f5177861e45d60628200a2e303a41db830e8ac30ba4321455d80f212ac22c45578ac2157437145518aae1544371453d80f20f6c8b845398a7a031c29c517383861564253853ea2e311dc2518458a2df1b141cd8845108e1e4a8b6c6270d0e19e48b5c53306e21b8a8b4c5330dc5459e221861322cb14348b1c6c50fba45864298842a2bf0bbc146515d842a0a228adc6950d5216448acc8330ff7211c3fd51578d8a1dac411884aa2ab14bc37151538a2a127c37251518886144a8a7c4c10992032a8a6c6a90dce452e418914990a621428a3c2f3049d451634a86aaa2870c741bb834884af08541758256a283134c286513f8602186c151513d849609b2353c6950d4d) (ReplayFast.packedGroup 6 0x1b0c0c181db24421d541a288191a9e1c7c14682930072020a96fc06d035e031c0629325250a353c69382d9068a08149108181191e47ec149827b0c821d7c6bb8841254e4c6a910c0f700da4d5c0b04de183a61f7c06b81af00b21b3436586c7066e37840bf81a9269a076c1e28753105e1c4c03380b3018a00f49108d329bc30cdc96f81271bc14cd609386c3072e0e349a98337269a4b7c6f0d35b1bc200e401e8c691a664a1499a4de18fbe339c07b806d03a6049c0e880d7018e02e402c86cb0d821b1c033870f107e1bd400a83cb08c214e46f3856d079e0f546f0841d1bc94d6e3ef8ce701ee01b40e9812703a2035c06380b900b21b049ae80670e1e20fc37a80150796118429c8de70a8a4d6a9aec0b3017200dc01c803f18d24d646f0535b8fbe339c03680d7035e0164033870f0e2620fc41786f50ea600540ee83cf26b6378296fc0c501721b0c101820725bd4d6e05980b90302060c64d8c6900964d66241809aa69b035c0d7817f26b207743a9882f0e264d329acc1d30fbe1b0c1c6812703a21b04922534d8d9a1b2c0e987df03521b0c1c6812701ae0164033803d04be4d3499853578d821cfc420875126ab49140ee5353872e1b0c1c6837f1ab54d462d28644a69f36649898d4ca69b03149788d47039e0cdc699534b85b20b3c6d1533b818e031424e849f1c323944726c5cb0c891f7e0e487df1ade4cfc6a393151b2205540bc80c7018a02fc05c86c104d2093c7268033267611849a4ce51268f180c716534580b200fc033534385c236629a0d3151a524cfe06280bf23dd47d606280bf23e938762e5933b1a7209a470e533d8b4a094299dc0c7018a16fc322533984be36e299bcd13233e34423efc1c9038e1f7c19b8df2a66b097c998533385260c22998cda3066e32fa997d2610e8148be1bf8ae8a453005405692290df11d963f487649a5b1b0c6968d7b00ee48ba995d32b19ed4c4e1079312a65b118469e532b868a36623d1c82f0f454ca610782c68f5f1e3c3d75327874a0c3a992c0730d860ab4146532385d21902990d27d01594c7e02682b1263b083c11c531b8e4602b2915c345015a48ac0b053198076016406b818100ce1cbc08c53179af60d146d1531580ee1aaa989c6c300ee0aac1475311868a0582987c059019e4c3a645c0390076322c627928519294c3e0418067261b49b438e530b868a09ea984c4d30a1d4c1e031890ca60b0b9c1c852f7818a4bda981c06f04f51aa634a86a8a603478c07d81aca5ff0bf41d052fd81d20edc97446ab8d861aaa97dc8550f0b211c3c252f990321d8a97bc0b3061d4bd60729220a5e703a418752f181ca0adc18452e985ca0c3a973c11516694a1603980e5056e4a1295ec1ff0ad91aae10a82eb052105e6355838502f149162a28538a4471d9400a87e90e011f7e90087dea4430adc186521b85ca093a8ffc6a9234f1b144198847108937c63ba875b90461d6a698c0ad19cb47fc03341e1a4420782643c2e925991f7e0e48cce8d571b0c48886c1161205e41bf92dd06ea339419f8a83163a1a6c57c84d1190e1aac41988470fbe143a672c6cd0d821b1c3618ce525e20f0a643c6c309ee2c0a384c7090f9d243617291ee8487469c2a54179a5d2090c9738ce70d821b0c4888127121a4bcc0bc8c871be22be46988b1103ea052a698c6c309ea2c0a643c6c10a0614e46f9490d81f64bcc8f14243a5d21b0c541890d12220e341218c87038e0e5417882e72446486c6ac8d9f04b234c2911c6c325d22a0c1c68911121a090c64381c7072a0b9c17a82f10d361a1433e92ef04962c642e785d90d860cfc97a8b1c990f1b0c36686cb19ca321c1d381a723e3276c08a8af884871b3436492bd19ca48fc67091f119b2089c12c824319b60b0c1789244a3e34af491f8ce123e2488c66d52f58d524a7e4288830a4671a6c18b8227253d486e90d8ce50382489c90a9237005e006c9198238a437486c0e38ce4a5e707246f952f1837a07cc0bc52ef8dee354a976c85525d7211c3ef52e98dd22154423878525a14756181839a8f0747543c14835906e20d2394c72901594b9e673920119814b963ec87f310b51f2642387c8a5c71a6c18b832ca5c311846f352df852235fa96ec6c325b70e14574479187361e443c152d9862e0caa96bcde7093e37f296ac0750d860a3c146802f018a478a969c1bd246d48060e29200a5a30c741c2834a8e6f038c39b52cf85ea4b36254864090a3214c42886e88e5f1cbc4208710a597337c3018ceaa59312d432052c78952032a962c1c707294b0e1328d26a5830bd432052bd81f64852121c2f904864af437b51fb816602e48fd52098d36482295fc6c3067e0e32121c243257b0bd4361839505ea031c32052bb892a190294ac62f1bb9482618b929e8487090c0d7920925764a548f1802f003608e49575295a52a32c40d88cb2a577090c90481af0d821b0c90083950192488c0d885431a3d4ae60d78cff036206cc66f92011975090e6ee86c3071a0e9c121825f048e4a6460e82d100ba01bc3178633256f09f405692290ebd1d7641f875ca56b073c2a152b38d82362c8cf8d86a56303640698bfea55f096412f8c12a557096467d52a58ea649b64178712a447097c60552078d8230dc8cf8c328def377416a86fb0d864a9c95292070dee072c900920919b6)) (q (ReplayFast.packedGroup 6 0x32fc05f815d1b2231ac486938326b20a4c9c95359818e02cc05c86cb0d821b2404c809f003e013c230848898d702fc06281af0dee1f7c98a9257197e4dc49ad934300b202b49bb8c8b038636449c582230e4621043af80c701721b2c36086c9121a4e249b7938f27260a4c8fd8c6b26b2123a9c9c7df0dee4c5492b827b040a351a9c4c03927314dde9b8935b0dee031c06280bf01721b049c08d83a6ee1182645c7df0dee4c5492b9371035e01649ad9343015a1c8441f874f19164e246c18cfea713322c3ef86f7262a495c9b881af00b24d6c9a180ad0e4621043af873f197e02cc062834502c2003c13d829306194d36231845ca67f33fc0c08c909917322c3ef86f7262a495c9b881af00b24d6c9a180ad0e46210439f933f068a059c0089388a67f05fc3ef86f7262a495c9b881af00b24d6c9a180ad0e4220fc3878cbf19fe060c63092851a5200f40334c8b82fe1f7c37b931524ae4dc40d7805926b64d0c056872310821d7c65f82f902ba4cfc9c99399000e00f46458d2918b64d3413d53998fbe1bdc98a925726e206bc02c935b268634c29cbccbb18a232d48fd9335840a4cd29cac059025d4e4e0c18cff19f6081414c827aa72303e4092538f816602e404d8c7aa6df1bdc98a935b26864dc43ef9257035e031405f805300964e2c635535987b6118299fd33f0ded088e3ef86f7262a495c9b881af00b24d6c9a180ad0e4220fc3a7936f27024e3c6c5937319fe4dec1118d83a6f23642111c3d50e4621043d986f90e4220fc3cf9371197e1f7c37b931524ae02cc05c805902fe06049428c911a52012c01e93590136360c231844907ee056c1118014a71f4d6c9b793810fbe1bdc98a925726e206bc02c9343015a1c8c420875f068a4e4413d8293271d4e4637b80c5017e080c127538f997e4e3605980c506194e263ef86f7262a495c9b881af00b24d6c9a180ad0e4a20bc3d580c5017e4e229c5c059015a1c9441787ab079a4e2620693878b4a09529c2c01d04a14e0e6678ca918f603dc0c28160a7031bdc98a87df26ff05e49658cf6a6fb180c2275359816602e49ac53798fbe1bdc98a8cdf035e4de29bdc6f7262a33fc3ef8cdf035e31840c18d9126f3073465d922106ee076a9a1c2d926854dbe06380b90d821184019936ea6ef1c9441787ab079600cc02c933d08194dc69ad84090dee4c543ef81af0942126493c8cf71b3237747288e43241a37f40e181cd19020d146918cd3030648829b2d35f1be6070468f4cd5a4da1f0a65fccd5197e368c0e78db8a65b082c104862122c1111e16c83450022004c0b38447050132fe3ef8cd519c21bdc98a8d7b068a06bc36686c9265a340c6dc81cd197e48840bf818103063254632933f058647ea996c1c31b71335606380c50c824cb437b86fb26ca4ddc37b93150df64d8c99687df24ae06bc02c86cd0d8e1b0c9bc8dc5015a4dec3928cd519fe0f14417834515d21eac30193709b8b127c6e2537b83861bdc99f82651a8d4de637b826523e94dde37b932d0df60dfc9b253719b8a031c05c80590d8218dc9bb81c31a26467c23093711a214dde06380b900b21b04716919f08c238649b8c3cb0819371636093711b894dd61999160a6e7070c6c853718942070c9245369a33e38b29b2d35f1be54b8637b93151afe1f7c92b80c701720164360803d040a005413e83cb0c064b82996c3030dee031c06286410df61b1c36681d3078a0bfc98a87df0d921b0c9b2932d19ee36649b482c3041a4dbe37b9341818a02fc127532d8dee031c06280bf01721b04132824f26824b74019820d0c064cb29b2c6f704ca4d9293cd2791c421274718536d9be60734660536b8e4202b29b4c399068a288a9b2d33f1a654d8e9a582d31afd1bde06380c50c821bda658cdbd0b7a36a237bc6f7039632c46f0cde105be0b846ad4de19aee0b746fe4cb1996239446f086f7039632c43ef86c11ade37cc67893631b220d149b29367893e1284924d2491c594d969b18d91040e1f7c678806d035e031c05c80590d8202b43918725108220bc3af87ab0502180c716919f08c238641e585af08194d8e06280b90d860a449b0c20f04b6351a9aec25b1a594cde66d825f19c1491e989825b19b1378637b81bf1962035c68f46f78dee333c658c6f7039a32e412586f7039a32e412f8cbf26b61f7c65881cf1982096c65a931319760d146f0806d05ba070c65980d7035e01649238cd30d821a1433e86c305022c643af85d71082467c3918cc7093e02b2923c1cd0dee4d6c3178cd29bc3031405c86c30406081c1488cba8def378419b86f69b8b1b0424f84a1266d1bde6f086f7248e342412f8dc51b460edc9ae53278c0635fa923c0c50dee378492380b3018a097c68393271a054d7e0e181cf1a114d7605980c5061e368a413c847104e19c29a9c207068a4cd6149827aa4c71b04361838515c1378637b8cfd038635ba37bcde1266a1bdc91f8d588def378499a81d3018e03146a992630c821bda99ad335039e4ce29a6c29323f54cd60e792dfa47e375a6f0c1d3024e1f7c0e8933501ae01646f08cdb1ab64d3462f935302fe4b7c6ad86cd0d8e0f1496e935b0c5e35da9adc0c7018a19029a9d34d18be1f7c66d80d7035e031405c86c324420d146a78291264a083c9618d52a69b1f7c66d806d266a035c0d780c50172) (q (ReplayFast.packedGroup 6 0x24343ef931524ae06bc02c86010e2602b221fd35b0e7207340e7800704461f7c37b931524ae06bc06380590d821b0c0bf8bfb0e56322c8cf8c5125ae03dc1a28b0902ce18e43a08d230e6e20bc0c18497087e1bf46408e4315da490c8fa4c8b9c42344493c849b03064a6a395c17f17f64d6c06280c70dee088c39c81cf121a07340038cbf0fbe4c5492b81af0166016436080ad0e421c8c41f88410e1e1cfc3af87b30e56322c8cf8c9f01ee059c1a28de7190a4df264fccc1198e111c9be4c8b9bca0d1464f4bfba6b6031406386f704461ce40e7890d262a180464547398dee4c5439c935b018a031c111890d1bba0b6c65f8bf9a47e35f239cd35b0dee32fc1118ca9000e1f7c98a9257035e01640568739247e37745fd8bf90d82467c3ef86f7262a495c0d78059015a1c8c42087b30e4220fc387800719364df46e64c9b80b23216004806697f7088c6e54bf98dee4c546be47398e4621043d9875f0e7e495c0d786c10e7205940b180111b220d146f28dfd233e4df46f34739835e02cc05c86c102fe364439587391bca34248cf81810306379c64d8c690c06012c226846301351ce636086c3068a327c65a8b088e57348c6fe91fd068a0a4c0b3800f04f5111639580ac800f088c3ef86f7262a495c0d780c7018a016436080070382070c6f9890d1b2232a4056872310821cfc3af87b326b638648cf8e511c5a07461a286030a16111c13f828108962fec996400784461bdc0d780c7018a1b040e881cf039a001c486873917f210f48cf8e4d25ae0d14628922108893146669849f198d10f60e681cf04461f7c37b931524ae06bc688935708792fe698a8d871c9a1802486c90d05b20b6c6f28e4d1bf9243698a8d7f1b0e39349a14739800e07440e681cf04461f7c37b931524ae06bc06380c500b21b04056872310821cfc3af843d233e3934389873902c2003c07b828124b2334a39cc1d1000e1c4c390883f0e9e073c0d786c1068a4d5468447138e4220fc3a781cf0dee4c546bf937919fd10f66628d871bca03dc9884007800e4d6c21e84459b8a348a21ec6f7262a088c30080ab02ba05fc65f87df24ae031c05980590302060c21e849b093e4a6c6508c6f250a47ec69e8293007a081413d8761105e1c4c033443d830602ac0ad815d0d861cdc8fe8c81092e111421e8293056e390c578827f1a9a490c3b0882f0df91806959849f1b31001e0e881cf0dee4c5448680070bf34d0c9b2400783a2073c486815d02fe088c65f87df0dee4c5492b81af016602e402c86c1015a1c843918725107e2104417870f0e9e1cfc3af87b30e72322c64f919f000e348c9af8d13088e180c225827f08c60204149809f18ad001e0ad815d02fe07340e78cbf0fbe1bdc98a9257035e1b040c0818318a24e5426985390a8a078c64280070bf218043018de717f24dd2003c7df0dee4c5492b80590502001c0334c8586fe37f2628cc8518a24a149cb4c9f82fe34440c08183193e31b494291fb266a34e2645c7df0dee4c5492b81af00b202b4390883f0e9e088c65f80c5017e35fc6c3937b250a34a413482550b8a3652486c17f044632fc37b80c7018a19147268d11030631b49428e1c83a3088c3ef86f7262a495c0d780590d8636446548c8b03a234cc6ee82db015a1c8441f874f121a48ec68f490d8fbe1bdc98a9257044632a40d780591b22322c0e88d331bba0b6c056872310821d7c360817f02ba243470c4d33997e1bdc3ef81d1247e088c06380c51c9a372a645c6f7044632a498a8d910fbe495c0d780590d82072c6f9834505b202b4645872310821cfc3af935b02c2003c1408e191ca232d68cf934699531b0470c933b26d1322e0bf86f7262a088c6c881cb1be60b641a287df24ae06bc02c86c1015a1c8c420875f26b63864728890d9a3e467c0c081831c5a32a463d860323f60a4c13f47378d8247e2111c7df0dee4c5492b81af00b24d6c9b8822319ee337c9bb82db0159088e111935b0dee4c5436086c3121a32d439b8b091916073c6bf8dfd1a66180c6f34c8b8d82243465a86c30e6e2c246c1935b0fbe4a540e84737921a32d46c18223035e1cdc64581cf26be48846604c8b921a360c9b8935b0fbe1bdc98a9257035e01649708c8b01594b8639b890d25c11cde486815b0e6d2436111890c996b32d46c1822326e24d6c3ef86f7262a495c0d7805926b202b464581cf26cb35fc16d8dfc99171bdc98a87df03a2322c6ee5359844606bc3608721107e1d3c970935526bd4b86390883f0e9e360c65f87df035e1b0c0e8923f1a0e48ee91d81da9b07088c09381cb26d934ce3ef86f7262a495c9b881af00b2088c9ad8dfd1afe0b6c05680c7018a02fc05c86c11b0532d611181590e6e24360e993648e6f1cdc0e7890c99170b6c6c8490d8e6e4b7c65f473782fe088c9b8935b197e1f7c37b931524ae06bc02c8d7f1bfa342416d8181030602b464d8c690e464a148fd88411a660a4c37c875f25c1088e9b8935b197e1f7c37b931524ae06bc05f8059268602b439188410e7e1d7c9bb8c8b037e070c635822326b205846c8800f01ea03dc13d8c850526243439b8cb5053231429acc6f7262a0d149b94c6ba4ae31ac0b380f7199d31ae1a28d90844705fc3ef86f7262a495c9b881af00b24d6c9a180ad26ee322c0e181bf04461c8c420875f0e7e) (ReplayFast.packedGroup 6 0x32a29a7c1d1269e0b9499292c91c614c960318cb505b201b40dc8059015a1c9441787ab0e4621043af8721107e1efc1a281d1000e1b04361932523f247b42d284630886119c9c2891104fe150c14980b7096a0274640534f83a24cec718934d896a4c8a99dccb505b201b40dc8059015a1c8c420875f0e4220fc3df834503a24c9400386c123da110c1408543040e12d46bb5325800e1b042a19245894e12d472151ed8d82491425d4cb583a232d43608007245932d60e88007190a4c948f682e103720744036800700b21b040568725105e1eac65a93151b164cec69ed31524de129c69e9223a4463632937c00724dd34f6172931500c6129c6c6938723f132d68f682e10372074499e815b1a7a32d23c0c7811c1532d60e88cb52587001c36087811ac132d600386c10f0232d269ec2e1037232a4220c06d000e1b042208d5318b632fe064854298b701dc3618291041e4b0a220c059015a1c9441787ab000e1b042d791f90a86129c65f415b80ee01b402c80ad03a2001c36182e326264b7c14682910526080c0ad92811c161c8c42086f90e4220fc38c806d00b234e4636803d0881056e0368059015a1c8c42086f90e4220fc38c8c5b007a096c6b28c5f07aa056a62dc72310821be4390883f0e3201b402c8d3d18b60f5401c815b82b6020a99ec2e100da06e402c80ad0e4a20bc3d580070d82362c6a7933526771e046c35335800e1b042d791f91b1a4cb62538542a3db074464291eca64b4a0493c51ed9b3201dc3558d7723da38766cc80770d5635dc12d934e9baf375c7058d87092e1bdc7084dd7893a12646c586f71c4d347e16982dd1aa5321636080070e5712d42a141d18e56074468f8e1d0447088c03681b9068a3212111c0cf01b6088a642ce5105b61b048cf8e19094201e402c80ad0e4220fc38c8c851b72194471c920d09464b8463d4c858d82467c7288e1909420b6c02c80ad0e4220fc3878725105e1eac64280630e4621043af82e51bae4c469c391f49baf0b6c009862f050132167288e19094201646b785af190a103268fc1d11b2201e43558d6f267201e4171873883a31cac7288e2d03a2035c06c80cf1a3e36e463d92271be64b7c6c88603068a4c4417291711bad4c4606d8e391ca24c4431886850cfa1b0c58c84230b9d4c466b78e510d0a19f43618e1925e3175c977c5af16314b7e171932483a31cac71681d11c3b37cc70e8d6f25be1bea70ed339000e1b0c1738e1d072107463958e51093e01b402c81b905c202b439188410e7e1d7c3d992ef262a07446c852ef8e56394424f806d0372016417080ad0e4621043af8d6f25de36443018345040e0a02977cd6f0e56394424f806d0372016417080ad267201dc39188410df21c8441f871900da016436182e3264a0a341488c7b0526080c01c8441a442020c220815b82b60052970c297269a4882959d2ef1ab1372e6f28391074a372a94ac0790d82128c076890d921a118292ccd5b24a7097c6d152438c5e18c493d815d141537f66ee8dfca47747b46bb52238ca235ea12ac06304a9488601c8086a3fb02dc1874d838ca236b2395cd8323fa1caa3b0d26d0ec1360e8fe92cd1b0647f617482f31b7247ee12f8d6e9b07360c32051f9892e01641ea840ca3eb01642064d839c5a38e46c18dc51be538761d28dd69b8b001c90b4d83896638641ea80bd092e036c036805903721ce46c882d9015a1c9441787ab081a351e2d2863c8e731b0c355873898cb03640678c649a6735ec694c25f1a9d343617982e9195133ee6b48cbf84be36c265ac25f1b5132a66d68c9f84be3592645c3951bcd1c4e36180770522009436686c90d8601dc14682910196083c3894c51800a019a5fdc0590406004c103840d267a3592486c02701951f7e17a83948e730a449b08d6e8e5712bc320471381ce0b2a37ec6c300ee0bbc14880330d8212bc23046f7895218061778640887f1b0c6c580770d560bbc1488d65041e029612d8d3c800f031406387df000e033c06d80a518aa33bc9068641270110f698a8d90814b001c06780db018e029494d843d038638b421e81c3018a031c37b86411ca24c546c881c11be60d14361860303da48ba052c43d0386001c06d80cf01b2088c71680a51b71088e63d920d1c71029637b9315000e033c21e81c31b2207046f98345037e333c07b935b014a1f7c92b80c507aa394463d86030446351c94281e925e110f600380d901ae340c21e923f1a0d10f600380d7019e315c06d8d17241a344c37b931519fe4d6c69186030d821b0c684843d068a0f3c5848d0d0882120c578443d800e035c0678c5701b6345c9068d130dee4c5467f935b1a46180c06c8d03014a1f7c92b8d09068a347c0e68cb301ee088c67d820d056e494a111c059007a08149118280800f1bdc3ef80c7018a1b04111800719d2467c7269380800f088c3ef86f7262a495c0d780c7018a0164003843d037e07040e1890d195202b439188410e7e1d7c3d986011c9a1b04300919f1b2210fc64f80f702ce0d146f9443f99a610fc6fe4601998a361c6f2843f81ee0d140b3443d800e088c3ef86f7262a495c0d780c7018a016436086c30e72073c0e6890d26b610fc21e919f0c021bf439f88410e4602b462892d7068a2c2491086391a451bf60b1816501ee0d146604601818a031c37b8223039e)))) (q (q (ReplayFast.packedGroup 6 0x4922636cc6d087e4c8c6f08e1900da06e402c80ad0e46210439f8721107e1c3c0dc815b00da016491192f1266b0d14628cc5102cd4bc6360919f0e4621043d9815b00da4bc2636cc6d1be54ae69be84491afe119c96f8c6898db125421f815b00da016436081b918da3784056872310821ecc70c919f1c124ae4978937d1c594bc67168d9108924b7c2338c7aa57310fc02c815b18da125403681b91bc202b439188410e7e00441c281669c131c8c420875f0e7e06e403687371c3a111c39188410f661cfc0dc8495016e02f40ad806d0e6e3874224834508c6119423381651c1232040bf804f0135488e390883f0e1e326a636c1b9092a032405e806d0d8612bc2598e0b1ac20b7405687210e4620fc42087190e7e1d7c3d98dff089200242238d8725be0a346368293010d37fe16e80b7017a01b4231846508ce37fc63692df009e361c9a9809c9a7306e403684471b0e096c9898d38887f056c36086850cfa102421f93230bae488c6ad87811bf9488e21f93231bc2126403680590372488c0565293a6fa119c92fcd4f25be317a911c49926461c9441787ab0e4621043d98721107e1c3c3608e51244601e423083cb0c6247d2911c4990812056c0368c9b23ea4a4c316844e887f10fc6f94c8f8bae1e062d787398c5e2f5a21fc49900da01640dc87811bc202b439087230e4a20fc420882f0e1e1cfc3d58739087e04d40338009007647d465785af191d10fe061815b000e10fa39cc06d03720164056872310821cfc06480bd02b6055439c8c6a9ba301646e847818372126403680590f0202b416e8d6e8f0312bc06484990e461c94420882f0e7e1eac0e88d4723e910fe09981b9019202f403686c3005e03c407c829102ce058c1a2933e83a306e40ad806d00220f540b38345087d056e00381d10f02056c06680d701b2033c06d8d0926ca4da4173922700e6345c253815ea3ef02b492f812e82b70744360800702b6150a6e8c0670012102a684c6c11bda45cc6844dcd8d8606c41ca8d089b9703949b64d838d8245cc9138dec99171b0462bc07908c1057e8fb80ca82b71e040e884b1096a37f40ad935902be2fe63288da882bf001c06486c30f0207442588dcb02b71e040e884b5094e056c6f6815f1b621bec13fc25f1ad1057e00380c90d861e040e884a702b637b41c883a51ba1056e3c081d1096a37f413f815b0df619446d1415b83a212d413f87811bfa056c16d84ad0962125403680590d0a19f42eb8ca9088202b40af8b198c6249ea220c725105e1eac5fc91f884ff1e040e884ad04fe379c91f8dcc84ff11043c081d1096a37f40ad82db016e032403686c30c0609fc3188b1884ff16948fc87a9061a2104149875f04fd11060e884ad01921e0400386c319161254036878103a212d46fe815b05b601640af80ad0e4a20bc3d5863123f1056e0e884b50f02056c22093150df635fa220c1d1096a129c0ad87811bfa12b425884950d0a19f42eb92230882057c93d8bf98b5e19446a9444195de11046c14aef85aa0b7c6a9415b8f02056c98a8bf91afd056e3c081d1096a37f425684b1094e125403680590d0a19f42eb92f126762bbc0ad92df1afe353c91382df266a4ae4381415b8f0231a40ad92270362315a577c6cb0d9201ec233848f0d862bc431b8aeea5e31e040e88495019201b400386c302be05749b792f102b64b7c6bf8391074a35f20adc78103a212d46fe84ad092a31840ad8c5ea6df1e040e884b51bfa12b424a8d8b1aca056e16f815aa5e300e423380850e3621043e091ec8f03074400386c10f02035c06d92f1251245cc688d2811a214d6625384b11c214bc60e8878101ae033c06d936900e603649b28cff068a033400386c108124d6429f936d25e2483422e8d1708fa1554218536d80c60b94065535983a212b49ac53698d8231d48b98c56a5e3102436086850cfa1b0c99185d725e245cc6898d2319fa180c97752f19c4e390c30192f0a6cb1b0468191731b6133fe360936122e633fc96f8c56a6c331d496f8d8ca6bf366496f8c80a6b31e0406d80cf01b2029c0e88059094e49147138db118ea0f5496f8d8d041221043d493578c621032104c73f0ebe1ecc10452f188121a1433e86c325e235a2992c0790d8212b4003853f08ba4c8c2618cfa8f031b040e88007245a1e02726c0790d8211841ed802708ba1b241729295019603948bd478183a2001c3608781092a150a686c2f31c9932d61cc8ae897e7102424e849924f2389c68692cc8f0332d416c81b903a201b400380590d8202b439188410e7e1d7c3d98bf3264a08243c0532597e6074400386c117ea150a658c2e50c812fee12f826319612fd625884b51c412fce0e880070d82150c65a82d900da06e402c80ad0e46210439f875f0f664c941048bf500c61c9441787ab068a074406484a71c4e2fec13d82931b062fc605b820b81920c32104c34505b206e403686c30a16111c301844b0502244413f84630c42003c102820b04120a4c0b0817f010245845f88bf3009a02825fad3250c56102465a82d900da06e402c80ad0e4621043d9875f0e7e0d14342867d0bae2fd499dd29324f52fd61a282d9037201b428584470c06112c140827f0c42081c105820917ea4582992c1d126764c947189355896a4d3e1798640a64b074400386c1197e4c9299dd34f2676) (q (ReplayFast.packedGroup 6 0x1f7c0e88781269e12d42598e188f0307443c080070d82368c99681d10f02368c0528dcd0882356a6e6c06d00b207443c082d3015a1c8c420875f0e7e37341a28cc09b9b07443c08da30c820bbc6944da389662bbe12f8d608f0302946d484b31a1a354c220cbfb0c750746052815b0d821a1433e840903a2110437d8ddd0bae19443c08d528883110400386c1265a07446d1931502b602945774da3814a074422080070d82150c6dc87258ca249620e8c441258211049a780070d824cb4052806d00b207449a580ad0e46210439f875f0e4a3304628c34504be356a392c06d00b202949a580ad0e46210439f8721107e1c3c139815b262e31420e8c0a50e4a074468f82d11ab50746392844100da01640568d290dfa0bbc9a881d08e4b02946d18d7b0dfa0bbc6e64441814a056c22093150e4a1bec6588e4d03723872726c15b014a110498a87250df62bbe65885f900da0164056872310821cfc3af8aef19820d1470ec6511bf933060ad806d02ce003c17f827a99631b04361931719823702577cd7b0ca23662392c0c9000e1b0c25a92170192001c3618395095e0324052806d00b232c42578441262a0324052806d00b235fc6bd82d30e4911060528e1d088206e46fe86511c9a368a220c0c9000e1b0c1ca80a51c3a2bbc913827300da016405684090cfa1a142eb815b247a097c6b78d5b1aee12b41a28441267548f6204867d0d0a175c36086c31aa64c5c6e085af160d2bbe6f08aef1bb9489e05280c91c3a48f4913525984be35da91ec6512475489e9ae8d529c3b032400386c3096a387490bc395264d387606480070d860e5470e4e4d800e032490b4e1d895e032405292591b9b029403680591a3e1c92658d34b0e4b48f405640a582b6001c36080a500c64c541728725092a32c46e686411c3a37f424f8d8301da032c31c898e9c3b056c00392931c234a046b44dcd996212541728409093a360c94a932324f1360e3608e391c4e393429f4cb1892a1b0424c849b092e488c39b853f1a1a39347054725814a0b940038725196206e46e692271b064c9a658c0a505ca001c361839519621c9405282e5262a018c0ad80071a7a190495c8ded1bfa03b494a9311019534f69ac8d3d252637b42528de49a7b12a42598e109963029417280070d860e5439280a505ca4c540ad806d000e016469e86410bf202b439188410f6638746584d3d8e4a029498a806d00b210fc2fc80ad1a7a37b42538df29a7b1c8c42087b30e4a10fc052931502b601b469e8223094e12b492287ab1c4d10fe25a843e996335fc6f68dfd252a1eac6f34725814a0b9400386c10e4a32c40dc8dcd244e4cb62a19326996332c4052800705ca485a658c725014a001c658934f257237cc9408de4a623323c6f352b9a62a056c00386c10a864a4e36086c31c323644728919f267d32c639280a5262a056c036800700b21b0465885f9015a1c8c42087b31c3a35fc6fe8df30f5614fc7268de69c3b1c8c42087b3014a4c5400386c11c13150c111c15b00da39446c882230f5638b2658ccb101491c9605282e5000e1b0c1ca87248f570f549be47258e4a1eac0dc9327096237923d5c7250f5637942588df28f57029498a92930bf201b402c80ad0e4a056c36086c31c121eac1a28cc18c5e2c223d5cd910962361a392c0a5000e1c940dc81b7265a3302392c0a5262a4a4c2fc815b00da0164056872310821ecc3928df31bfa12b46f383d525711c960529315252617e40368059015a1c9441787ab0e46210439f82e500c6056c69e834502ce00449884d3da62a36442568725105e1eac98a8e1d1a7a362a996c063243600bc0995293896a12cc99392931c314c9e0dc8df2a52712bc25a80a5262a01b402c9293015a37cc978c2d91b214a4e05282e5247b351c0e8c725105e1eac39188410e7e47e48fa81d11bcd341e00382e70d860e441d292271a0d02960528447800e48f2052c0a5088e37b400386c1265a37ca647c6c100ee4c9c4c74447800e1b0422384950a86323a6b4c6c1092a001c29f92791c22117603c84c308b9323e3608c8f26ce3942647c4952645111e22380a524de056c36086850cfa129c25884b5248a4d646478d68888f35bc0529293264637840ad86c10d864bc4204919f088e4cf499fc345268e2c2299ec065000e4cd671c8d9101da34e2223c1b900da0164056872310821ecc3af873f02b61b043618e431c3a1cdc0768345040e111c224890102ca09ec231808102fe0a4c04f8c80a5e3056c36086850cfa175c70c87811ca14a4e052929325e238642528e38a5e31a1433e84090bae35bc0ad86c10d8639442d78385160d4a4e052843f895238e2052c43f014a125493740a5814a356c21f80070d82150c0ad806d096212d42568de51bfa379c2d783d523f24ae48f6c7a91bff21043d940a5814a125424c849b092e4c8c39b40a5887e001c36080a50a8534e603b82e3019531b603c845c814b06e421f815b00da016425884b5095a378405687210e4620fc42087bf0f6602946b08d651aee0f5494991ec814b01b40dc8059015a1c8c42087b30ebe1cfc25a84b1095a056c0528e0b1bfe34e422440a580da06e402c80ad0e46210439f8721107e1c3c0ad933500da06e402c80ad0e4a20bc3d58e1d267a16bc98991f9014910fe21f922318da37ca911c6c1092e) (ReplayFast.packedGroup 6 0x117600784b5014a1254643843d05d2336c16e809e84f7339c03a921f02fa008c07d827b096a37ca226c075243e05f401180fb04f709ec065443d801e001c06b80cf01b6345c63a923719dd0d1e00780070d821b0c674827f82fa00bc90d427b81ca03a40d642238f4e1c3a0adc00f000e1b043618ce71afe01d40ad41d1801e001c36086c319d2056c6c3415f801e001c36086c319d6362c0add26b02f902960dd8ccf240233c204fcd4700270164038870323f1003e003815b001e033406c80db0026027c6328db100e6057c37d87df1aa636a413180a482bf0bd4254815e813f004c00780d71a0d004e00780db01b2035c04f800f0026036c06b8d091be5004e003815b001e036406780db0026074413d82e5252a088c06686c10d860d14584890126da129c9a3800702b6003c06c80cf01b6004c0e880cd04f61b0c360890126da129c728427b8446001c0ad800f01b2033c06d801303a209ec6348dfd1ab648346f3860304fe004c003815b001e036406780db03a2098c2118df884ff356c6fe86c10d0a19f42eb8de50b5e2f5a13dc22304e6001c0ad800f01b2033c06d801303a2035c36086c3068a2c2413d8409233e09fc301929322e6344a13fc27b002635dc003815b001e036406780db0026074413184231cad09ee36186c102b6088c1a280130d0a19f42eb8b0700261b040ad86c3161218dc1258d768447003c06c80db01ae027c00780cf01b6035c67f843d001e033c92f80d701b633fc009935f000e056c111827b1c32019499a427b8d821a1433e84090b5e175c4c493348447001c0ad800f01b2033c06d801303a21a1433e84a50bae38642d786c10e71074636086850cfa1b0c6d88ded1c864d841a28b091c72180c31b8e27160e467c2568d830bad02962118dbc8027004c2549323001e036406b80db013f4d946dc4013801e036c06780d9019a056c00386c10d8636c46f68c7526c20ba41a2807311fa10fc065400f814a003c00981d11bba1bec04f825f254d0746009800f092a4b02009c00f014a056c36686c10d8e1b0c009827b013e088c0e88345161218e47289173078a348c1cc8ae083a3003c13d81d10d824b5c6fe8df3233e12846b4427b801e09ec17992ba84f7003c24a80070d8209ec2a18df284f709fc13d8737002602940ad80070d9a1b0436386c3068a0d1c8b983c515c20e646884347a3f61cda13fc27b0e6e004c0078495000e1b0424e827f1be6379c22e853e84ff003c24e81d1014a056c1a2827f264a2fca13fc2730d9a1b0436486c31c5a48341638c7b052e289a13dc1d1000e4a240078495269e074424e8e27264a38e2009c00f03a202940038013013e09ec250849f1c221b04924427b9b3201dc35592588447003c0e886c11c8638e4250849f1ad2467c713409fa4ce3702009c00f002632146c84013892a1802007c0a5068e003c00986fb17f1004e00782f51b89003e1a381d1014a056c036800700b21b0437b827f262a4d8c056872310821cfc3af87b30f023144111800f1bda37f46f2919f1bce323c301937d089a0044009846302c609f40bf8293052e31a4073809e801f34f49b186f700da1b043618345161224040b3816518b6003c07a817f04f60a4c14b829525362fdc30192932502382a111cc510f02074437b806d00b20d1c052827f262a4d8c056872310821ecc390883f0e32056c36082231bda37f43d58de700f2483425192e118d1088e628878103a21bdc0368059068e029413f931526c602b439188410f66056c00386c1068a316c1118e0897ef32bc6408d4d00a22fda111c4a70445316e36186c1161218bc7214c5184fe4c546be827f262a07446c68d7f0dee01b402c8347014a4d8c056872310821cfc0ad81550d9a1b04363837f24c60f148b9813b18d51e060e886f700da01641a380a504fe4c549b180ad0e4621043af873f05e61e046288ded095219142df826b1bf1314617981d102b601b436086c3068a24040b38165001e03d40bf827b05260a5c14a92cd194a31d46a0934f00a202dc04c478185e64c546c684a90c8a16fc1358d948e274aa46bb427f84fe1c4c9618d6e84ff09fc1a384090f02314433e86850bae02940ad86c10d862c24583863724752fde07380988f030d1c3898d4f0f0249bc6b747818192316a389c25f068d09fe0e8827f0def06e40d88d09264d09fe37b827f014a4d2c1a3815b00da016436086c3015a1c8c420873f0ebe097c6ad83451202059c0b2800f02fe09ec1498297052a317c9438d268def0d1c13f86f71a5109fe1a381d104fd0d1e0e880a502b6001c36086c31b622fdc3c087371b821bec6a987df1b521c9425287131af6180c584834704c6096c6cf92bf15864a5c5ed471385da1c4a3efc6fb1aa6370436686c10d0a19f436486c3081216bc2eb8bd7160e096c3ef82730c0609d46d68a63241a0b1a3efcd7b05da34b23c0c0a50fbe1cde0e880a51b6212a46d141d183a2126424d84972446321439b47258d8249920e8c7810e4a377432881d097f3097c95941d183a202943c087251bba2fe400392811b711c9665886510f021c9498a85f900da01646588e1d037202b439188410ebe1cfc0aa8cc08e4b32c43c08724998336649958cc0996302943c087df82b632c43ef8da3a4de36e23efc0a500ee1aac6a9827301924d723c0c0070d86))) (q (ReplayFast.packedGroup 6 0x30a403680a50d86056c03b82e305220094146829325be4c4c0dc87210e4a001c22e8c368e4b03b425280ca88bb001c625849f1832017422e47218d86056c03b82e30522009498992df051a0a4c052806d037249e49388007186e117404f871981da1c4e25380ca814b056c38984b519e2056c38984b3096a02946f9471385c61902052c06d014a321c0ad807705c61b0c146829325be4c4c13992711bae001c22e8c3688c300bc012813288bb001c60c8c3b18262ffc16e804308ce0354223d321010d02962238ce7269a0292223d34d264d10fe1bf89d4868f001c60c8337180d056e0e8815b26fe001c342867d0d8630646148c3718960d143018c432502175c9778c3282b7056c991427b800e303c06f8c3a83a3001c60e415f85d20c3a0adc4b5013f001c621400f90321cca003c09f001e001c925400f801e01e400386c10d86057c0be803108c203240e8400f813e001c3619239001e05e40ad809f03a20bb417a84411bba34cc3018c9e83a31b0c0038395013d057e0af815b888e027e00780070d821b0c04f8ce700ea05f40188347001e027c67386c10d8601d4003817d004600bc0bc815b1ab64c546bf8603228e37f20adc15b24a6027e0ad800f000e1b0404f81d1262a113421e827b0d8201e400386c3087e05f439c803101f6118424a84a3095a36e422e86511c71117602c8d990e6e32ba21fc00f000e1b0421f854319e110fe0078cf719c2128c92d443d895e4d3a13dd22d014907460ad86c1013e467c21d81d115de1c920e8c15b013e07443608079000e1b0c0af817d0062118422e84a3095a38e20e8c00f000e12bc645803123c64cda04fc00f02f2027c0e89315087e480438c809f03a24c5421f86c10d8601d4003817d01f6056c39c934300b209ec6508d8b007601bc21e80ad092a150c716443d80b2339213dc09f03a24c5421f86c10d8601d4003817d01f6056c39c934300b201c413d80ad092a127c901427b801e05e498a80590e4220fc387827b0c0610f213dc721107e1c3c02c827b195d1c0e1cc81da8d571c4c66944419b5a35ec3018dc083a3056c04f815f0d821b0c03a800702fa00bc90081d10a86027c0ad815f00ea480436086c3000e05f401781d12546056c99c41d18d860324381409f813e4d3c0ad809f03a2110403a80070d821b0c0be802300621aac6a98d61083216f41358d728d57056c04f81d1088201d400386c10d8605f4011803104be056c6d48bfb08311106007844119b5074604f934f013e074439f815b0e72190417786ab19511cfe00780070d82150c0524739800e035c06c926918c91aae1ea849d00e2347c0038059015a1c8c42086f91a664a8c36086c300ea001c0be80fb01e2016410380150076097c64a41d1813e4d3c0ad815f801e4cda04fc15b000e1b0436180bd0186032425981d102fa00bc04f8da904be093c6b0409f82b61b0c06480bd0d82001c0e8817d005e0a4422680fb001e12d405284a90186027c12885a50b7e057a226d34b26c635ea0afc15f1c7a09ac6d8443d992209ee01d8066813f056c2548cfb195212540ad8d1f001e12d405284a9087a032404f41d1801e12d405284a9087a12cc24a80c919c233ac6778ce905a6027a0adc00f02f2001c36086c304f607446738dfd00ea05f4018815b0c060d1e6f38461095a37ca0adc1d102b60b8c6bf41d183a2001c360854303a2003c00386c1068e01e4230803123c633c21a3c27b03a2003c0bc8007068e113417193491b21113636686cb0d821b0c226443f801e4dfa0e8c1d1087e0324061827b262a1aac0078179000e33bc67b9295259510fe0e8843f019202f40078179000e1b0436184a7248a12b46778e2702fa180c01782911b1910fe0e880c9000e10fc94a8e38887f09ec06480bd000e1b04361843f240205f4017870385221c0a21fc00f02f233dc66d92472595074606180bd04f6003c00386c10d8610fc0e880a50e7e4c549a1827f0e711cfe007843f03a2029413d8de10e7d074606480bd001e05e40038bf5250212b40e886031c151cfe06480bd000e1b043618739240205f401782910e06467c6b0833719891c0e00781790e7e1e0430187028f03334c3afc3371aed1cfe6a7833719751ce606d8495019202f4007817900b21b043618ce919ee467c9658ceb26264b7c146807119b2315414980ad007a119c93e808682bf036c24a80c9017a0164009815f19421cde037803b1a6110fe13d843f08ba030c355c6c10d8602f4003827e88bb1b0c06480bd0d82001c0be802f0522480400781790d5612b422e87198376334c66387138c0632ea22ed343001e05e438c845d0e2616bc19b8cd28e33036c24a80130e07359419b8cc68d5748046b78337199d11766cc85af1a9d10fe007817919ee10fc98a845c887f003c67b817919b610fc22ed2cb095a33c221fc00f248d0d1e0078cf084f7003c00386cd0d961b0436182e904f60ba4320834708ba10fa1a3c00f0966030c05e8ce9240233141a383371ac1117625a84af1c5a117498a800f096a029424a80c3017a321c21e82e9000e1b0436186ab02fa00bc12885a525e2004a355c45d262a003c25a80a5092a321c21e82e919be0b6404f445d896a12bc716800f096a029424a80bd05d2001c36086c308ba05f401782910d560b6416e8d4e8d57321c21e82e9013d) (q (ReplayFast.packedGroup 6 0xcc2273c69909cd139634c84e489c71a64271432b8d360caa140c06f0501113e038844e89c31a6427045958d2e16522c7c6970b1d164634b8590901b20dc4144809906e20223ebc8370fad1dfe41b877e8ffb20dc3fe47f3908e20b23b4c8470ed11d1e42387468e6320bc39847b1907e4daa37ac83f0de91e7641f87b08f371e743cd478d8f3a1e323bcc79d0ef11db63ce876c8e9b1e743a647f18fe61fc23f2c7f30fc91f663f987d88f9f1fcc3e747bd8fe61ef23a5c7f30e95202e4118812900b208c40547bb90461eea3ffc8230ffd1c0642987008fd3214c40647c590a620123c7c78f0f891e963c787a48af71fa42bd47db90321f6a3aac8190ea91be642086f88f4321043d046c5909e1b12422c84d0d8920b642286c49057212c362482590921b12338c82d0ce11fde41586708e032094338457b8fee15ea00ac70100291bfe37f80148df31be400a46f58dea00523dbc1b10f6d30de031921a98671a6c96c4c2d80ee46da614c077235d309603b91b08d7f1a7435f4c218d3a45fa60ec69d2301116603c8458814301cc050409d80e602722cec69f0b39116e03c845a88bf01e422f425380c6094a128c06304a10a4603b8290851301dc144428b80ee0a2a60cc07722b90a3e03b828e86bf1b0c1af46b78d3a1ada290c6c10a41148e36085228a4b1b04292451f8d82147a099c0610265026e039809a813301cc04c459b8d3e166a2d1c69f0b45167e34f859e8b431a7c2d046b98d3a1ae235ec69d0d791aee34e86ba86cb1b0c1b243618d860d821aec6c306b905de03a817682eb01d40ba417b80ea05ea293c6c10a4d304e003920684af018c12b4c0f800e30ea605c0071865301e0038c2c9807001c60c4bff800e303a5fdc007180d2fe60038bfe97ef001c6234bf585ea4b1a5f9c6230dc51ede03680f5030205823b5c7750e87208c3b541a5890a155a0d1c1a50dc2068a39ec62705851cde39b818303023bea39bcf2b030a3dda393c62709111c8e0c18185201605047c1441980ca106238dc5550d57070c2a0444da5f21d0a1e3c6d30dc20f021dfc3c70daa0efa13fc27f02f10d1e052923f15dd09fe36092430c622f5a0bec78f0f6d02b641f873c814b05f40528007015a30dc6148071037a487c0c7817f246e480400386c11842301c9588bff18060b4c02d81bb008209fc041871b10821c8c39b8c3b22e6310a13fc00705260a5c96a8c1c815b001c6148007186e05f41a39315089a02b4052424f80c600bc12740ada402001c6109299180e303c0dd83990d56001c9008c0700b601c4360921f02fe076c3aa88190e4e02b424a8543188505f61a38063014a01d436086c302fa06f413f417d868e02940be8de702aa018c98a8d7f02f2486c301802f1bfa478c063934e96330b24583c0e5061d05f6052815502f20d1c98a80a5000e30dc60e817d0c06312a47ec031080d1d7e03a81c90e3105f60038c0f036a01c4172931500c601d436086c30ebe321c47e85a50c8a0944063802f02f92bbe0038c24868f11741a380a495d308bc8ad490b80b6017465c4347a4020d1a355c1c91885082603191ee814b1ccc4858209014a2ba43554a27841a289a574c00726aa310a513c2f32499242e10480a501d20b94485830e93ab00cc203490b800e0edc612490185ca17e62df863c8413001c61486c70d9a08241e280a5262a1b0c2fc8dad1a26362c1cc834515d238b49aa862f1c6117e636386cd04120f142fc80a48f67083411f4675816602dc2a145f9a62a001c610809f26aa1eca104c0071852001c61b8901014a4c5492b81b9262a17e400386c10d86312c60e8c0f093e180c1a28b091216082442087230f5202b406680d117fe27546198007262a30741a2860305ca2c642e28c470d8619d434286c9061a17a415b859d1629275624f83d50d86242c9ab4901813e029417292c891fb001c60e827b187630cc16c849700be0f5493a47df893e39423afc4b31a191cae03b915e814b1ccc052845c83c30bbc32240a5814a1cac0f086ab8d82027c8b9815b0c7318e43c0450b8a16458231cc00724b9110625885d6851b001c61b41e18e56029436686c7078a07846d68e311a260e643af41e183c2031405c86c70d9a02941e2872b0d86027c0e68441051a23f4158863919fa4aac68146398c720e64355875f8c5e4b72355c9d51aed18e69988d5288831b1c36683c5088218e467e8337196518e61cc92dd0d561d7c30183371a9d078636386cd014a0f143958d1f03721b043ef8d651b5a38c4689805d073224047168aef1b5a344c06e806d0d9a1b2c3608c6f035223f40c180c913ce14fc31c854503c124066d68d13073238c436386cd078a1b0c6c583450c5e2ba23efc0a50e561f7c3c0809f12021b0451385431aee129c9564a278d82289c577c54300ee1b0c06484a7051a0ac432882591a81289e360854300ee1b0c064828d0562275612c8d4c931318bc5a549018d8232fc47ec0770d9a1b24361923105191f7e36386cd014a0f1439584410f67001c3618c4b183a303c3018345196911063618441262e48ba395d35b0e551eae8b9809e8f03001c610473f8a86027a39cc72701591cde24b92a08e571b04395809e8e67001c60540a5800e30a405283468e43140c2b6445d800e30a20adc0071895029605281cd013d02960038c0b000e) (ReplayFast.packedGroup 6 0x15401a40a18b42188c31280a0a46f0714918c101026548be0e383591c7148b6303837504e60d72915c7e510b6489e31786e4a44b0aec188c0e501390c2e18880b50615430e13a862f218546c62998097035946662818566a2fb17b42f48ad29c1338241e450b388ca15227fdd1490dc91abe19f86ef03fe0f0c1e482e7072a072c3578ff58a0a1afa357c1ff067e1abc0a84e0999c215b26f6c1d30a9537962b885909b83133c27a84e299eb092c31890b298a716c44dac7c50ff125d6267897493631ba42a5898b8fe2216a4bac4f50dd2138c3e5885692bf14142988566925b1bbc37148878c5e1b9a3c1d1b1102a1d2c0358783110e01b46f247838f06262c036807100de26c48af88150fca3702483c617108522c61ba83c28f0725d44da852d11621a74360895f0dc624b43c18906925b25d44da86ef125a01b4037899786f60d343c6885d0dd11e0e4ba89b50a5a22c434e86c112be1b8c37689970f0633d4036806b02e2314c038806f1bda466441549479016457a46fc2ed072522c6036806f06e20dac45888df120e0c5c1a787890e86186c70447838a5a1b044ba89b50d3a01b4037895f0dc61bbc4a3892d035606b40b881d3120e0dec3c1834c92bf1834038806f1362457c405895f1b7b1a64415494792ea26d4038806f0dda265c6de88b1012e251c30c917c9b7b25d44da86ef125a01ac037861b06020a943b68dbc99eb01b4038806f032a26c4307915f0c5e205440587bd1b3e251c7fa84530c7633d44154ff59fea3fec177863ca447039c26552218dde487e19f86baa4371d340c552178b1e1ff4408519990164662903c69b1055480e41587070cc947ee40b876d227d47d6073809ca3df1adc33f859ca3930c543bc832aa36f1a342d051b58f9e21128d8c07100de46628d7c7c90ff6163c33584e0a343133c3e484e092eb01c403789751066203c8ccc9b122bf183c8af518b86f60d328c3c06b00de37f28c2c6191049460630c8d9ea2ff05c40d546098c2a210c3f48608a2fb26c46cf8f8322bd0cee18a837f067545ee3e584e0a2ef20ac405860a92eb45144af84f712e9457e3178608a2bb07ec1e1514786ea0d7a805c52d1e553e0e3f487b89eef1fb42a44f2b82e2148272bc5810069394632686e49c9b1f3c41d91449c871f8471ec7cb09c538e617683909c6320cc8a24e2d8a561a7c5f94e27897218642384e1d8b0215fc01a4e1989f6138c270810d07da06b424981d3096e153a708c06b00de0bfc1524e0b86d21b8a704c06b00de0dbc1b8892d116237f618082a49bf304540c54df389ee368a6f6c60f1361379e405882a9bcb062c46f811512bd375e0a281a69b9b210c18b929d069d37168d386a69b83360c4af4dbd8d8a1a644af4db9862e0d3a6d8c20f0515367e038806b1b3d36b6038806f1b0d36a625a863e9b47469c8a24d9f897211c26ccc06d00d607640c44d8d9b1a1f826cac1d30785363641a91449b0f15cc3054d8389a2144a6bfc2ed06b24b126bec7bb0e9135ee03980e3019535de00d82389ae714cc8da836f019601cc0d44d6f8a5614923fbc5b1100a1fda6b4c04f013535966368c5707b645ea6b0c051047d1c4e0e180eb0e25354e34f823e9a9f14c40d64d4d807e10346a3c22300cd350617484a90c7d15ae31384908acb15ac36985649a7b03ec0de818f02e934ce06a804508da021a696c0ed061934a6284853a8b93129c2a045c7806203f407f841907cb171c2e4869087c70f941f186909a4f01bc16c922a9a470b9c1d28d16877b067c69183b5877a0ed43714d23833a155c18783110192025c2654c7b857631ea68fc4d10a19345e076830e99fb03a467e4d1380c2072c0654c5f80a2317c41143b187621b8a688c03908da34360338d09a61a0212683d1d30735340e174830c99ff0eac17392f299fb0eac1874cfb89361ec2678c1cf071533be1d28ce785ce0c3a672c3890195338617381cf0e3133060e78cc099b3151c25d4cd3879a102a667c0f902652fd60e5806117e9331e25a8ca4998b12c420c4cc185ea461265fc317069132ee61991c9069132e62368084996b0cac3b88793073532ce2a381dc996316f420c46ff8b821bfa15ec2bf057a1b8a657d29d108532a63d89224994b0bd43214ca189be046a007c00f0dfd327e1ec8418992b009411c444d82c211341404c91a31a0902647c7010edd32161e6840c9903129420c4c7b890a0272162c4b301950b0616286df058131d630b87f298d70dbc0d34c698f7e12ea632c19d01311f6627787d90ce1317e017812498b7039c241809c87bf1b143cd839c87bb0f7c1ee869098ab013415f84870139314617a839298970cac19c877b0edd311e38686e49887211461dc7f10a91214e00f917c888f01ac223484f81a249fa009c49d00252136037930a9097036c25d484981ea4c62423c06b261d210634e9186907f1b0c8d0483781d245da392c0650e4920be0d99394905b12648fa482980d64882411c05104712066030919890271b048c5406780b2019a2c9c6970b2505860368160810f01ac043427d80de09f20b1c06d02c5059e0368166881f017c207440d80be1032041c06b0105112e038844a8817017c205441180be10420b2c06d02c904be02d812e889301c4224408580d60212044c06b01110cbe34d832e865b1a6c19643318d36))))) (q (q (q (ReplayFast.packedGroup 6 0x454791c32d0ef220f48a24f0786de3c2c45588a109f6451441987c903e6399e03980750352068c296810d1e4e229a47dc613116d1e1e47d80bb005649341db83a500e601d43c381a30af6399a3c3c78725b1399e44589958c1e3f7a3c3c0bd017602e401080751ae64aac7ef457b9e4615ec1a2878691f70db40398077058e0b0431292f090db1ffc3ba4737867e208c39b88331fa51cde1d988991cce4c3c19f882311f621b41b680bb00e601dc01580750ff649342f68fd310721d6c3838737043e3ccc16382f9074a0edc136857b0f0e0cdc4ca8181030a3c1a799c60d0c4a24447b689048e6f23ec436836d00f201cc03b82c105920be41d283b70c1a3c8c3c389110e6e17b4301865c9ccf0cfc41183b3113223ec96c4903862a0cb247dcf0b1f36240c10f8e67021a22fc18a832f0ef220f447d4e6786da01cc03b8075034606ac1db86dd058d0ece19f88230766399a785c36f00e601d47d24f09821a06aa47dd14509f223ea782c6151221399e45f88e7844e0c5481c832a87674c3c1d9802b0526006411c88e7206a01dc05d802b249a0e947b348e7817600ac9268293015e01dc4738e8d04ca0c3483448e780ee096c4738e67074a0cdc7514ea18d2a0e148a643b381760a4c057830d0765231e90d86c48f0f01cc03a8f050af50ece1d986e10da60cfc41188c7078a0dd4750831d0f0e0d2a750c8d312cb09d434a8fb30a5214ac4b2894d0c42368a463c29300e6006401583a71d420d1446382391e653a86149801900563c2a1d9d30f067e208c7f08f6911a607fc1d948e784b6096475048c785320a547a443b387660eec1d383b7017600ac926903b11ce231a46dd18f1865231e1498019005608e403980771ece236c34f86e30c46231c0408f371e120cdc7a1503580ee0bfc81a48e784ea41b411388e6a18321cc0ae893ea0db25948a288e71e2320cc3b88c329e173c4411c8f0a9e2301cc03a8299052a3c4281dc293003200ac11c80bb249a01cc03b886b044e3c2c7b383451e673ccc14b903e9ed30cfc41188d31ed221ac1138c3320731de441e8fd29ed30cfc41188d325b23da246dc2270456236a814c275069d231e11388c68f0f1e1c41a8fd29ee315cc2c84f69817602e41ca83850af53c8e03b8f691e46060c0c28f709e473da403980771dde06047914fe1817602e403c839501493f7e34a91a71fa717b43544fb3a386222a7d2c53103f606a27b1c695127313ec6d148d78c2a2532469c36f017a02ec05c802100e601d40f992c5034606a46b9810d0a5a233497187770ef21f3c46992d712723c9c49f48d38d2a3d8a466c69511ae231c46688d30c424aca7b3d0391f4a0cdc8144f658bd216427b1c6210d893c9e26884e2932b3d8c77281831ec9208e48b930f1ece208c448831d017602e4039898112d64b644778115065a1ddc3e78dc1134607fc1ca83851e4d208e05d802b1fbe49347e9836f063a01cc03b80750dba14cc4b58699104622f416383b703464aac08691c711dd208e29689950a66254c03c807300ee00ac03a82931046068c1d389bd04ea110c7d990c09fbf3e6c45e8fd30a6614b44a9899500f201dc47789bd044e09d4221903a9f673ecc19b906c9fbb1de43e84f0b80e601dc03a8f0b1fbe0a5c7f04fd386de01cc03a81f303513e6e1b7807300ee01d416082c9076e1b740d44f679ece3e6c91988ee9ecf3e6c05d802b00ea3f4c9268f67044e23ba7e9c2931f3b006401582389f370c7405d802b117a0db4988924d11de1a6c7cd821f06561de47e989bc9f3701cc03b8075059218944d7822f1ecf3f7419b8f9c9e0b3d9c19b8f631f36061c782531186da01cc03b88ef2412087c11782c90c4a26ba987c0b9005204ca7e9c60f0d8916d62da86909ecf01cc03a8fd31ece061c7864cdd90561c1c32d434f80ee01d41a78cdd195d4c366a982c8904320844154fd590561ffc2c74f6980e601dc03a8f0f1faa061c7b4530b858e4be605d92f89edb15cc7b652f9815e0c3a978c019005608fa977cde70c0d4b8641587070cc14aae30786191299470e0ae898e9eeb183c30d88b69edb179c2c8457b80e601d47938f6c802b15ec00a4f27a5563dd40c28f269faf470c42b4f6d9eda3f5a956c77925594b7618b91c6a5b300a400c8124905300e4033930d10514b5e4a184fb127125964b284fb13394b2e0f983c2a58b01cc03a853103ea06a2384c70909c53c6e0c381811e354b0e4068856a57702ec057830ca5731c1c41552b389f6134471ece3d104946d68da84e0a5631b841e452ad907a1aa27b6cf6d030e3c52955c18103063bd2954c6150c6e47921a4c61504ea210c94e8348a54f086c10e8690a54701bc1678728a5430834128529ba3ea0dc404d52998a8202cc2655297a3da113a94ac0ed09954a4e07b91f6a5130394156809ca50f071c1ac8174a50303a493fc1c1019549f607492798386032a937c2e3061949ae30b8de4a4d3134428751598bce16548ac86a8a4cf15cc2c95265a496032c03a919ca4c70c048b7525f8cba497638388389a8f351c205525ba5da143a92cc03908ce02120b0c1b701ee058292bc4d122cd494e3f888449943011c650524b80ee0bb4065524989be1cbe033872f0235491e24284caa48b041c8f051f780b647da921c1b702c24cbc097523d80aa48ee2cc823ea473) (ReplayFast.packedGroup 6 0x345c86e4fc580ca018476f8e7309d63b4a19ad0b7018202fc8618335067e0e4c8364335a16e0cfc03080c1017e247c19a839306fe3f1219ac91f216e430c467825f04b60cdc19a8cb4a187030405f8063067e247c860c39306fe425285ec303123d42de283907700c20194031910f221243f47e0908d09d642dc35090b9849625ca85bd10f00ca43f40308fc109d6030435d86ef123e345c18190d0a0ef030c05f8540a0db018473983371d8d41a632085d4987730ec374504f8c621b9281dc6e5187730ec42d503986fe1ba481bc39b206b1e6c42e4eb184b23ac2814c37123613fe62968171034d3fce06080b1061d3e361b383c49cbf3e3472f82631ef93f8612f825b20793ed62be85d29f67097c8654fb18db64c326e8c7150f5a37427d2c36906bd3e7e2e292a09f3711f47bac3db08b13dce16a80d324ed086610c924c9edb026404e8f6b86d645a27b4c3e90d213d9e28d855c9e93014c2034f43820a04ca7a0c82b10161812799c80b0fc5162634b876f0ef21c0441e85890d4d3cc60308f1383fe052a783c06304a200ac0654f0590661fec2c7473b8de21cea640c435190210e2733c5730b1d35ce2988568933b0704925498f8c1e250c335897b8c0a259690586e4929b377417a863c928748ac28648fd8cd613742c948fb8dbe1b740d481a700960272469c57d11a511d641587bb08e923de30b862f0ae6485c30248db8c5a15d430248b786e2189c04b82c691170fec201803490ff006c47e475b86fe0e72357c69b11b50d263ad80bb069201f41b683b3017a02e443f86af072a15041c290f28eb7222c05d834900fa0db41d980bd00e601dc45b85f70c4a18fc16382c905f2087c3ad48d7a0d6421c30190908eb702ec015924d0eb626dc4de824b0c5a42423adc6a9106620e43b8875b186644f447048b791160ecc05e80bb00f201dc45b90bd220a18fc4d98603222d22de44583b3017600ac92688b6917f1ff440f48b78496423a44cc5e3136d222e2f6888b0bb20ecc2f189b70a0e3072445c349076602f405d80b911161a841ca85ed070a26f4320862f21e9222e2f683b30bb2197c1a4807d06da01cc03b831d0bd226bc31289bd059223bc307821f0d3621aa434c6a10cbf1bbc35c434980fa0db41d9807900e601dc45f834905820b2417c860d0c4e189447b8911120a17a42b9822f0b22413c79890370ff6119c301881d0cbd0d26488860f06923f7c48b43498766222c48286ef069217d443486b8911700640158587047d21ae41291bb065501f603e886b122e3f4c34a88991e0a469a435c07d07661bbc450834910d21ae42f98909113202f405d80af00f201dc18682ff049641dc83489110c7e180c83f4869817a02ec35085270a72242448886450c6e44521e3c7d309e10d2628283b31e164c3c014801903fe04940a6407d87660d24378807d078e141435d88b7017a02ec05c86a1116619141ca8637070a43d21e3c3b31e1602ec05c8077078e222c13a8395070a42da1e3c3b3017a02e403a83c70a1205742a18ff8878f0ecc3788385078e09d403c807510d6263a1e3c0bb017201dc1ca90b680fb01f405e80bb017201dc45e83950c820f1c4de434980fa21a445e896b069226f2469c5f10b3523362ba916086931a641a448ab8ae21a5c8b048a380f201d4296852291030b5c3d8486990d20dbc1d986ef017602e41ca92ca90d30ecc4408869114202f405c853b1145229e1f6917a91474c3c45388a32119229e03b80751f3e3ed413a8fb2914702ec05c8337072a43ca450c0bb113b00ac9264869817a02e429d807510d2229c0ae8ff8912b12e462148818766149c43fc6ef10ef141c35d4527817a02e403c80750d0215042934873a4a6152a435c5290a4a1a043c3c5050d7517f6268834f90861f74287407d8bfa1a5403e8349863a0e141a4407d80fa26742fe834f0f0e25343108385251d1e1e34a8f750fe620cc8a286f109e607fc39bc4c30ad90f1e1c290c2869f0ecc2fe807d11a601e403b886b0a5214bc39b8275069e21fc3c38872869f0c7434a82750c2a0d24362834f06ea1db41e390c08e6f17f403e83b311a621ac2978529111601cc03a894d1f661cda435c88110d614ac4c2815d133a0c7430a902890d70ecc4408943010201cc03b80751e8225947894787888642e2338c67105371f3c270407d8bfa01f414d85450f0d208e299848e85370ecc34a807300ee21dc27d886b228a20cc3b887f318660a7c14d8f408f0f0c7434a80bd017602e4010807300ea0dbc0f981a9034635cc296810d119a0cb43bc86c50c42235a03ec5fd07664c3c03e43c7878e020417c82a480fb1a5403c807300d201dc03a861b108a1fcc3f88833228a13e403e897a8e6f0204789407d863a09d41a48ff31f623d0485c8383070201f40c19293092e15322fec3b311421cdc434831d00e600a400c80750bfa22ac44a8125022a07fc7b98f6b03063bca2fec69500f201dc27d914510661fcc47d889d0f0e209c45b85fb0bfa42e23c3c07900ea13342688d6f114d1cde1b78f0b11561cdc2688f330a5a229a39bc4fb00f201cc03a9145106620ec3e487f11cce138c27081d3021a153c0d58533113a11b42328f4e87674c3c19f882307661cdc3c38f0711453cce03c8075099a134429288a691470c7445088691e6613dc4514f33912a)) (q (ReplayFast.packedGroup 6 0x8029b8c20f047d347672285471a394dbe4058ce8a6c718449b1536b89c64da6337832ca6cf185c50353638ae645da463c699022a231a9a5c61717d94cd627d84f51575233626788cca363185c3078ad0a0db1cfc8d84f6d8bb641b2693c6c31ed9314e0dc8d2692df176c62945dd8bba25ba7d8c6d71f61374606d8dd09ee701ac7b9531581ae077294cc4a72531171e25985c68027036c00948c58c2e2312616c68d185948ce308934a8087010c91952ab80ba4aaa4c7c62f131d491e073924692bf07d44af4cb981aa32e2940c2e72501490e07b9242a537134c28a4d1181aa3442426c2d91099211e01c8846a29b1a548a652938a5a4d8a935c21704a5499e24b93348a7f072429f521d83924c6283bc04125253cae299907699ef0ba48b84ceb8c22499a674c60f11b5337e2ed926a99b70dfc3744c51839e314263dc0e7253522d60738c7a9027001c40946fd80da1b040388ceb233e33a40378cdf262a336c37e8cf70d0a19f445a417b8d821b0c0bd8031243a031c62b81c701491cfe05f86c101861cfa60cc2eb1831367e6cf936701390a3e636845b00660f9c795828ea6cf007400f828b0192116a9b2c66b0a254d8e0b88522a30f05c4290868f23393d96036806f1b71367e05a80b7051600cc22d498d896a0bbc06548b58b5e175c3c141898c124d940c44811831604544b14471897215220c4cf6500da01c445a88110d361b74368860d00d6367c238899b096e140c2b681d303f62224362874d031122d67b288110d361834038806b116a4d8c41587bb08e60fc44b148b5931a3d9434d860d116a455c8c3498d9eca24c24bcc07112f245044c653658f761a6c306882aa6c718944d453618bc21aa29afc1fb1ae53d96038806f22be183434d8de69b5b20ac3dd847090231a6c306807100de2044311894b1bce457a472d15705492046408869b0c1a26a46f388cb80e201bc8af48118c1a239446586271022252a472c60d00de01ac11982a70eda1a6c36248cb8c1a22d4408cdad0ae620443fe88c5845e3d92304d35f0c12231431393628c1318249b288d90c1a01c403584710f721fa49b04609a6ca2364306807100d6182446293670f76232a304d35f0ca21a5c038806f0c4e224c30488e4a6cf21649af86510dc94d969af862526c70bfc44948cb919611ca9b0cdad11c94d7e472862f26be4d8444948cb87e2232a9b0c60d00e201ac03782a50ece1fa48af535f8c1a189446c88e51b5a17a4407881d0cb937962ef822b0c3e37929aec2e504a94d66017801b047d30b61af836506d230b2632c0e318c94d5e1068252a6ab1a342e953538cca49743535351879a103a9a7cccf02a5078625781e0a69b0144092534b87e2499a9a4c60f0c32185c5be53478c3629429a1c0ed01d2159299fd19d055620fa99ec11512e94cee5d683f11705165630b8595267322fc32e423d841e08f299bc585006947a68f486e4a66b0f3c2328448a6630e541c98367233930a610a8c28a65f01242c683f68a7f12b428d853e8c7b072c1c9463b8c76032431e532d8c621b9c42b877f10120ce433685b098a715c4935863118a53c1630e858e92df15c478286a892b325bc4ac84f912a925be27d84f712dd4cae29981aca64f064404d532589a21382991c6e52297452c8a253218606078a98cc51b02ed47de0d980dd23ed4c5e11c85a0a5474c0c3b292a2a6271a7c39d531184be4052986c11512a94b663f88798992b0ad464a52d7833a1b8a959c6170d89325600b8c94a527061c94952ab80de081c37c529381a20212929c335133d48ce14e8086a43715f42cd5217a4ba198a8efceed2387097c77851b19fe60ec61dc83b0a34f18c48bdc37f0dcd45a63bc83308a9f07642a7513d8d52477c1964ee184be433a756cead04c23b82896c86d0b29441694f86a8a1874ab448150bd90661dc448150b98ae618442c850b78afa1672758ceb11d39213e036884e8bab15c42c745d18baa19fc2e850778c4e025c249507587aa1122817c1b725253fe64198fa98ee20caa7d3c2270c2a21aa7d1c36b1ff1399601f806707ee1e8438849a58a82423219ac5070669237631286e2866b41dc19a48d5899e138219ac33500c6005c01290b71dbd0cd6032806300c20cd4377833f20ee423435d90fd1f821a847324335866a12dc0328017004a235421b85f50be608fc46e89a5218608bc05880c1061e019403090431f4e399627590b8996b0c5465a48d5866a01940318e65205e235483b90a091ab12dc03284370bea3e8c46a84f5119d3e8e00b8025047e02c4060830f00c601847d18fa9205613ac8824fa380c6018413290bd09d63e8a6a6c3cd1a9940be03190771d35399619a84b70d4a0304058806500c6018400b8025086e17d411f830f205e41d47328e8f09d642f283ad02f0932018c03080db20ea3e8c27584fd0fb6374283ac06300c2099401e8fa900ce13ac38a87db09f940be03280631d2a40bc1329074866b41dc19a5105845e25c2861c24b060624aa4d2c24b1349237612588dca0db49ac436832a866b141c0318017004a0cd47e2906d216f42ac131825b2272419c2fa823ea0db141c19a806120da3f2c85b90c2a1bb1e841fa50c39f8a01840318faf0182097c68b8fb8a16f0cfc85b506da16e0cfc032833509d644b42838fc500c6019485080c104be) (q (ReplayFast.packedGroup 6 0x283c08a9430831b50ac9de8e430a565264a2b869b0fe62074422874b1086452441287cb0c4650cc90d949b1b8227dc5a081d9031a01ec2498bc714b612dc31883010cc1526e08a948fa09e282aa19ca0f022a50caa2bc6230d362ebc90d884317564524827542ba77a2e84502869b14d6186c41291bb27db04544814e43a77a390c6368a45095e50aca2b4e438876188ca4793471c86186c5328a791a3e486c3f293ed14e9390e9a3861b13920454721548f8c46523c21d94990d36526ca4f93c6a937527c5d753b190861f749d853bda77a51662969187051e188ca1e53bda8b24ef46368a45095e515e8cf843b0d36210c8a49457278e4f0ca4e5457975e4f0ca4d53bda91e0dac34f86c30c4614cc3719457268e4ef437794a18c3629e29dec6f3243610ec30d8a65277a29d2a2bc43b29421bbc5d7945717b5528621d86f3293f486ca4ec69b108645243ee949b1a3e413c5eb549ba09e2eaaa2cd48f28b250ae8cf8c6d148a50aaa2cd499268e186ca2c8a64a9331a6c31191ff1b46178427d93d3175550ae251942aa91f1a6c21d8bcf14d6186ca47547b86d607cca3d81a6a92f08cca4ac5e71f51523ea478bbca9270f6c22f4a458c32186c52254918fae1f82a47c4d322c9456e30d861714e132d6180823319693ea6354915b106619b47d4548d80960262a45c233239150a6a148a66a9130dfc5a65487846651caa42d19d06be0bb41455483a112097c75b54818d2a3712a3fc15528fb0dd41b0424384864512a3dc10d120551e60ec875aa8ef13e45c754758dd205548a354738d36472246dc6372732236a9d3d3a7051551c634185d2a8df1a6c3f947058e0a1aa2a36d141172150b617c942ca8d7134c5c85469a2822a8aa33c8db28cb482ca274801845e32d214dce6705362002a31c4cf176d518634c87f2a8bf464473351638d32458c532545d8d32458c5ba545b8d32458c5e953a78b024e9aa2cc43b1b19515e34c8d8d278d515630e945387e246d2a28d24d0ba53dae3618f6aa89f18dc372544d89a246d2718c315104e38c2a25c22b22b523f647e91608ee707643b94e4394ca390c53554498ce619dc2e6544784e6361a6cfc8252376367aa22c6110c2a286a72bc5a30b3a101472b5443a7d22e72a20c86d066150fe81b917aa87b0dac295845302e2461c290868b0d1e20fc1af85a105da11f414581a9286a00944ce543b8d1a20fa97fc79b25fd50e63e88dc0a7974f2c48151b58d3246d2a1bc2331ff33fe48a25435811a07c40d454338d322f9c41287cb286337045e4542f9b82296aa16c1d3074150ae34d87f31066501c35484f30bb210baa14c23326c70c54195523387e2184c34c8845104a4d8c3de87fd08e60a6491951878a5a0dac8c34f6987ce3da28b4d1690d89509e1b3892ca84b13dc27d8bb89b3f08cc1984a438c22290a509c6150c26284a147cd9f00f20a3c1b581710352032406391bd03e60e4a8e4d1c90d89508ea11861f0c3a2912a11ca710c422df2521c6150c26290aa10c081108a1ef4239541f89f6507608a93cca837013404d541186fe0f7a401c80110061de43e79411065d506617c82c2a82f13ec9e6541589ee2aca3b9c37f0ee5504e422918f065a1f3ca08c66f09c9503e073809aa81b087c195540b9b822f0aa04c4a308b5177630e85dca6d304549b484e4a80f1a6c6d153e7a7ce2f82a02c3e10956116aa01c0c9072550060de81c106c14ffe1a08148a7fb15cc30891910b213fe618a8ff89e8315cc3088f4082130f9c084919718ad382e3618e0aa7f7315c2518492a7f3031c1c953f78c5e47a29fac36d12594fce34a869715a54fc634a869b11d54fbe01780310522032462b53dd818a031c9ee4f77a5d63dda9f6c85b209d4f8608692e29b7305546dc53c58c2e4f12262c4c50195009e01393e0a7d71a7437686e2a7d313e45c54d878c22361a9f3c4f517894f960f380caa7c705a40d453e18186315a70cc533106620ec3e487f11c314b7634d92dca6cb1f3c4005177a55a4b8a799d1770cce19a43058f330a2545de42191770fba4d929efc3e907b6166a10ec21d041e16729eec2910066315a9edcaa5131e2ab26c6c4fb1b1a347a9ecc5e1209e4f5e9ca8856a7ab13dc5de53d387fe234a9e8c3ed0b354f3e0e2810102ed4f368a2936b90661dc43e4936aa7973f7427153c9843e0fb42d047738ee6240a9e3d16317b5390e68f84d109f6390a9e2c5e71b894f0e2f7857d276d486e2f7921aa2c7458c68f53c1901e4efe40e865aa77b347c976904ea77317bc9dc53bb99be197412c85b0a77349342e853b78d4217329dac63116b14ece3188baaa76345045c747c789a2360c3e384e0a75f452466d4ae98bd62ba29d6c01f047d4eae33986e2a7534d3c0a8492d8d3a24b294fd29f22894e9e10785a0936313d41bd81d913614e9626185010ac54e8e2f985cea7430ffc2d0539f8802124a9c4c69b1786185c9c450bda17a45123e8c7d10ef2240a9ced15f273718bc9ccc80b10b21b9a9cbc405046e16829cac8350d514e4e34a8699155d4e3e31886e6a71706f40655389904a46ec4815387843e0cc29c2c5e723fd4e0e27a8bc89bcf457c3078de6a70313ec27a897ca6ff0b8c187537d90661a9a9bdc69726c54de610a82eb05214dde21185d70bed4dd607d8124a6cf183c9b35373837a) (ReplayFast.packedGroup 6 0x1502523c50b0a5a05c40138a45148e1a6c41291bb28f5291e34d80270a160dac0b8852d148250845a993c7148e2ca45a1945989722a5e27a8c42948f009c1b5850b02e22904a108b530a5a1a6c9e38a4709721fcc3c98c4309ea29741808315074236b48e34a47a8421a6c54b8a46a78f508434d8a53152e2cda8b3c39323792d4e520802728421a6c28581710a5a0dac5368a9716a5458e256845a952f0c5418087f3238e1e4c8b14a418a16009c49c8a4106ea29149474a4186d605c4a54836100ee47748de493982e214b4a2c85228a17009c2859393293a24e45628aa51be62ac249cc50b12722abc0138aa1272613448b38ad89273009c2859393148224e454b84fb29712a5ea4e8a97088621143f294689273527449c8aaca4af0c7c0078118a16718bc6234a41954e52746f98ab28c4320fc9c38323064a222a285c0270c425084285869b2976299a285c69b1482134428590b322ce495a9c1c315238d495e34d9421104a46ec7218a46a1674e0c5f3450b94821a6ca108845108645243f2836b216649a4a56850aa167513442287f117ce2e1485993c694831a6ca1088450fca2ebc5b3844328d918860138621148a2904a5b9256a8771b442d153c9841e50ea92bca450d3652ec5254a4197261a6c6f98bb08c43009c520862096d71bd43cf83f69483290427d93c9280d29065b58a410d36495a520c69b296a29025b5d4b527aa501a520c8252376390c5204a3d89ee2daa310ca3d0c4252fc22194bca97f1a6ca5d8a50a97b1a6c1b58f08947b188434d8a3d297720948dd8e42a97352746d153c98c1a4f22285c69b170a3c2418a850b0bff17fc37253c989a21a6c18a914510661dc43e4882706564c942b793c8a96f13eca034e4d9c9a4c928d4d1a922891886a5b86210c262942a5bcb650c2a28f2a56c4431a3d5276509949d143d4f6e54b8aa5155a110c9ed483fa95a20fc2ce54b5a96a184c30a8a40a96b2de43108a6aa23b16042bf911ca68f183c9a354b38c365202202c5330c46007c049840527f552c698e823906460d72a57c3150671020629f8080a95b1a342c09484a95703041c9543d85fa0e6a013c36b004e05c4a1e94a90a66188c2a083ff294d52a605c89f6a94f129c2298488a87b188ca1e9292a947133c8da402787fe009aa18c0750042526a8dbc62f2359087610e91b6a74f522c1ae51b7a9464472770c075005652121d4d08b1dc23ae2013d3bd0de6188c98b853327f601cc04993a7294e4f4c9de836b03e61a8ca54943100c2009c24494ab07520d7411c91b6a9570dac0a88149085a06542cd868d290952a6299862327f6529c0398093286244729d3d3a701820a1c88e54a786d61a2c34784db0b4205b441f53178066007c2bf93169eef3ddc98454a5895a15024a1c4431285528e060828aa9430daca4281a7035600740fb809ca93f07040d3549d8c422a7aa4dc35f06c201dca45549980ea01dc1b0511d86d6522c01a816d2909406e88e85472035522e1918325006951f603a8073035551760f8814aa38f1a6c8e3545b90861f7498485131642110c5a05457860229e29fdd3fb092150ee171828aa423046c90881dca86b18bc81d543387b6116aa18c69f0d860c8c2c08690a85f110c4c7522d8aea18dc91686e6a857183c30d8a64a84f183ca505421a842184c30a8a46a84329e43108b84a81717bc35e4a458c1e29129dcc4f920754ec60aa835ea70f166ca1d85a2a4bf497c354536f821a4e1a4fbc0c5039e46f2040c081087651644fb898f149527de040940b233e18541b5869b08763c2431793b1165a1bbc9de89f718da00cc06484af277220ac9b78b96a817020430a836b0d3610ec7848b9b281615f42f893d313ee00cc00f83db0472167a9e9c62327a5502e5cb85e123fd4ef634f86231ed54ec61809389a2f60dfc81b4f0990861f74415880b0a2214340aa866b0c164a34139947c9b3f13e48f4494389a6250a0c6c1550a2502060c6808122b63c246cf93890d36272408a88250f9650ba9c4c081031a3c246cf915b0d36522c34d8a07022a20943e5940a9b3f456c34d8a6b140a2f7c08a8d9e9e13456c34d8a5129162e9a153c69b104a20ac8dd8743065e3c2415351938e861e5c1cd4f0980f63c228b1c3a11b5b04340e981a6831b02046d6818d13ee0f9c805808122b610ec8c9945b07e251720c6c533031a02046d6836b22c605c48c384530a421a3c1af948506ea0094a1a899d034e04344ba9388a2c710ec040915b1b5a458c34d948b28b547662838c20a32702048ad843b22c610eca2d82330bd2464a8a3c68f228e1ba26d6d15b0d3629445d3823323b214b48c38dad051d476621d93b1173136b6299896114a20dac0b8918708a61484139868f06be0dd4374943510aa492c3b48389227e2cd20c6c08122b629aca438bde810336b40c683ed0d3610ec8ec8a45010229ac502942116f147661ff818c9c87089c9b14dad831a0f6c1ff89f788be14b41479186831b4ef434d843b28560634040c081148a1a6c41291bb27da21143f889eb097227dc27a8548810329145288b6513de12e40408dac831b50ac72193bd0d8614ac311818d268e50c430d8a79284e272408a8a3903b2296c27a91d8a8634d1c27d861b283a27220c6d3bd1c8650ac29586232932515c34d86c3104a1f2c0c68367125a)))) (q (q (ReplayFast.packedGroup 6 0x2032153c28f004e1a5c377836b1ade4a341ba82a6a8b705540d3540d862a4a2a43bc28f0dde456c340833f10ed4a2e961922693ef18bc2f486e525163dc2153c33f25950a3e1478027054e27dc496940d28b651ec491869b285e2b42a3dc92d288e2a6aa2dcabf288f1a6c491540d96ae2c8ca178b46a5ff0c4c1af5233888648ca4fbc027054e24b414793db13ed44fe1ba928c96574c24a3f86e8948f21548bd49f7925a0dac34b89f70d2e291c5a084d30fe6516c946885502aa0dd482786e506be0d845ac862b0d061a3461493a2854f009c6b782a6948f1a5c859476d88760c0434b86c50eda0aa403d913f10561ffc675860307da4bfc52342a796560a3c1538155281a009ca238bc328d22ad2a23d3090fca216c42286e50d3618bc568540d804e2f4ca348abe96570a9c0aa828f16564f6e34b8922a62f01ec1f6843b25fd2cae34b89f710861f749849269165527de386922716950a9e0138d6f004e0a9c4fb869b124642cc5ab49f795a218bc3728855262e1fca153c02713ee0a3ca23836b0a664f6c1ba835f06c20c4c139837f0d2e0a9c5178a31281a28e2a36c2332397336c8e59362a88f0dac9ed837506be0c4c1bf869715162a4c544940d8ae6489c26992c2a7b71a5c94642a784660a9a9ccc6970fe54e1e317939911b715cc303486d845e21b2147c8db02e20dac8ad868f233a0a3ca5488de851f14b40b8828f0a45456e296817106d6402c29294a92949236e01388db1adf183c8ad48db86d605c46b7868f06be0dd446d91478d364a32818c68f26a527de308915a91b7009c46d8ad11552511434c87f310aa05c41b591471add239609180930355236e013836b0a5a141c8d8869702e235bc340868b0d1e3b848ce835f11be09cc61482ed06ea031c0f389f70c82069c0d485232746043403d843b11b640c447289751429239618088e491b72ab446d8aaaa6a714b40b8836b1dc2237c0f389f726a535be0b8836b1ade402c22994a90a814d4e2918481890206a298bc699155121b69b1886d1ee14bfe25b848aa55315d4316925d849616c2818c23b14222a445448a8f049608ac27a90308a77524427844c5895a14ea25ec4bd09890b1603282c490e708cc43547cd90e649a23e3c44307e24c943e387cd02aa202ca23919c92730fc4a51492d9486508a26dc6c3290a467401784da91f70f8c20c44db8066136c95346b387e20a6a040c59b00aa08e2013c08102e2009c47d85f50d6523ee040836b02e214b449c94a9295a24e4013852d0d860dac49681712952150405b81f311f544762f6830326a5284e25a853a8a1749743324081a23a284c28585f5148a20fc0408aad0d32248c5494a13942644761ff84050c46142c1b585f5270e166c03a94b69e134bfc3624a1381024f6c34c8a13216536b62568c6c983b0bfc32e4b53894631b2596c62f24bd291e18092e08103291c040947b107d21ce3f087cb264920fe283833f18391ae68a492268c430cfc32f421d809e06aa040c02706d651ec040852d02e224e4a5483350d66237c34786830a4a01e431086d116a61ae40a386b68103020410e93d30d362914859421d8102087434d8a4510861fa43f9885506d621cc59686370aea1b9c303837504e60d840aa883e9887222c2cd4b2d96922336317917a90e73c24221944f19b62c9210ed47b06d6188c20286b300ea05a41ff93170b360874346911d29560d7241fc69b108a1f943f98855107e21cc18a8cdb1692233459c487394962e5c596837f255120fe78492690886336c58f4081a8f60204013946d27a6291434d88450fca1b143bc87f310aa1e4c350857d06d652c4a5a8155107e2d2c6218a64907f1a6c41287cb0d8a1de41b584d1107e1b4436e86b709e6138c6d68872907f20fc2ce8313281951b634d94b9148a51b2621c301188552e631184050d6601d41ff859b296f0cd488e54b5a96249a466d8b4aa963336c59a54ad91be1a3ca4ed4a50a49237e8ce88df06bd51ee2fa8026a8db1fcc42a8cdb276a1b92a10c69b2975375e0a38dd68103009c04086ef277a5084a5a94698d3642caa10d4b50d3652ec53553c78f8a206a621c31526c60e84196821f03a604342ce86dd034d020604094b50d3642cc621515185fa1972621c081296a1a6c5a889238fe6215466d4081804e1a6c040892316bf183c859492394d62d4418086b30c3617642f787f317c62074318865c8d67188c1b583ff270d17f617f830314650d3e17e90388103009c1b5815502e2020437793bd296a0d3c377869b0fe6215419f862f0dce0dd4965434f8d360d3a040c17102aa1a6c04094b5108a1f9435989230d361b143bc87f30efa17f45a2831506fe4d8c8d2825922dd17f634d85fc92472e4c5af915109a62e22359c69b296a0d3e42287e5174249a45e7408182e2009c9de8081069e183c31786b30c5e1a6c0b8836b0c46183c3f98855080a01d48bd8923223a1b9c2ce837529611ace34d88450fca1fcc40e8155278e360c21d85330c46176435986b50cb612dc24781950322054a1a7c17102aa1a6c5e78a6b09a2186c1a740818d3629345d08b2f01024d1c180862f2572310a9e3ca5f168a0c042f786b5061618ec86a4c438a66188c33084b714830ffc2444027804e2914523939314822a845578acd09724cd46214b5386d652a447d8b29816e) (q (ReplayFast.packedGroup 6 0x16345a14301a70e009c298836b169a299c180862f158a08cc67586e706ea0d7413991fb11b516363b691b50b1a0a52524c02706d605c41af919d06ea09cc1768bb10a6e4a4c21d939b1b0d229e013853114a62cdc11592a289b71a847ee42a7804e299428482a703f6136c0b487378dda14c44af85050a8612fc2b644db804e07ec376836b0a621b0c9f581a9090a14142b642a794ca35bc153836b0d2e009c26d8845171d0a9e6b782a714c9136e26885090dda14c41b584c3274a1cdc0e188df0a8605540c884ad0a1e122c45387e0854f142401386ed06d614c426d86a10c7618bc77082a7145e14049d2873706fe070c89394030a850a9e34b82a712462cfa474c1f50e6d136e52484d10a121a74013836b09b605a437685310a02130c9d287370d6e150c0c885d9095a23a414d4fdd8dda14046d1c5f30d6d29261b58da30d4218bc7708a49054e2e32770cc8f0dca055442a940d2339368e28480270dda1a741b584db02aa18bc6478a49052a17646c6c5010d6d323e269925b0dc92996013853114ca07ec39bc6ed0a021cda5c9c6ed0a0a487a1c4c36b02e20d7c1c3838917612996013836b0a621b0c9f593531ade1a5c5c98c8f14ca0dfc9314c8f804e1b0c1b5853127d64d4c5c986970fe621544664b9396962e4c5184bb186d63b840138171290a46e401280cb08a614d49494b878d2e323ca14493983ea15b247ec1450ad921ce5d7945317091c865db893916ed17fe1b580270a621b0c31493ea8bf7130c390453b89a251aa153c5db0c5a0a52147c4c7097e032a013c5fb0a76009c153828f17c250945ce45fb8a76009c1538bdf14d218541478be1280e2b1a153c53b051e009c1538bed0bf613e45e145fb804e0a3c29d82a717da29c456882271ff10a9e0138d6f0a76009c2fd868f22b60a9c43988fd06262e1c7ee84cf0d2a45146c688331062209c8a485fe970f501c55448fd94c2185447e45fb970e009c29d82a710e61a545d88615288a17ec5274bb18a76009c5c382a710e623f4a03836b15522ad4267942291fb501c55f45fb94ae29842678d8d0bf638c2439d42527d114ee439853b28ea2b2a29dd28f054e21cc29d8a1890e721cc153943709f62ab45d8948714a121ce6d182a70c2223f4189887310ee501a439c6110d2e21ca6d1c2a70c221a5c147928b1b45160e2c19336a54718bc3b6484589a6211494687e506ea4ec428748fda54623f4972947594d608cc30f9495054d4b96951928f854e184494752a391fa2b2c47e8a190a7623f41478acc94b74b9427848fd86d60a9c47e92a3286e13e4a3d8a5b0d2e187ca3a547b854e50dc95188fd06d621dc308869728eb08cc9468825108a0dd48dd87e506be0cac0aa944b8cde143aa1bd2a3054e009c6b79406a8474514419883125d64524a3a850ea81b09cc40788da8a7715cc308853aa5470a9c951828f25154a8e15386972546287c30f8da2a54718449fe82a691fb0a9c5c392a311fa5034a1b8a64a81b23f430893fd8d2e368a951cac311fa452e8a59226970f0a9c1b58171170e0d7a947c57315d12e1e0138d6f170d4a2e27c933515452e1e1ba928e91fb13e427d8b8690ef13e427d8a48878f0f1c418453b8bd6512a153c28f004e0a9c5398ba917da185434c87f310aa489c5f642a7851e4e1c1538a6d290e2b32153c28f270e4a8c34b853b144229e42b982a70d1e456c53384d128190a9e147836b054e299c268887702aa49a4a3d87e090ef0d7c1ba831525861ba2153c36b02e2456c26682a68a774a8c29d83130d1e0a3c9c3869710e60a3c34b8ad90ae6456c56284d1251514ee951828f270e1a5c1b593fd0a762f6c3f9884310aa1f74a3a92688a7715cc14793870d2e14ec11986c510561de43ff831511fa0cba29dc28f270e0dac0bf887702aa14ea9fed3870d2e0dac0b8913f06bd482e2b9817106d64674139920aa70f187c3088a78a5ff49a4976d2ed0dd1482e31792272416181a951c28f24af2abc5298233176251ca7eed407156923a61f6848a852b187c34b87f310864ff440e87e90cba0a5446d47cd840e19c616792a28b131a5c18a87010ce21624418832b0b1a1a9a29dc69715762b1447688e915b24cd426793090ae61f3429d87e107de0fcc09587cb101a495c6e04f7191ca14925d8c61f0c222942435cfdd09c914ee29d850e851f21ac1478027173a21ac147802714d22f7c30a8699104a46ec7218ac694870dfc317943e90d70a3c5218acb14d608cc30f83150d2e21aa3b6c6110d2e1db47a04abd8c2217a418193391ee1290e52185730d2e0a3c55e8b9325fe28625c9c22b13ed2af62b98611157a2ec418a869722c2133c5c952ffa5fe29524fbc61113ed4c5e269925b0dd133ae2b9861110aa21643fd8769101e1c1c67582a90c0a4c5c33052ff89a65032647c315191d2cae049932a921b01e448648e58a5a05c41b5845511ca522a521c1710c220dac8ad868f10ef0d7c8ce837504e64e1a3fec7fd19bd0a9e3f988550dd245841ba92fe851f0a3c377869d004e0dac153887728fe1a6c5218bd31786508c5954a4386d6009c14782a728fe1a7437794690c1a3dac521547f8dde286c5688615067e07cc1e18aa906ea1a6494654238c1a3daca114b2b8fe62154374837510861f7437793091656055403b91bd05c60cfc1e0547b862a) (ReplayFast.packedGroup 6 0xe5c06180bf00c6015c01180170a82244c4c893bf232210b4215894f0dd21b941708e610fda1fbc3e492eb0fae3704934850d09e213bc08b81b7093a3e5474d90a701b634c24a7c4cf00c2215442d87c925d61fc42708dc124d214342a4854b021a04540aa846503a622344a7814906de14cc6eb53bf899e0194031806121563f3c7ca885510b61f243f884e10a920fb425b84309227266419a80c3017e15044b3897d133e1a040318061122642ac7e793bf1f2b0cdc374491393320cd406180bf0a8225f44b384cf133e21941cb868100ae008c00b919108564efc37486e51cc21fb43e48dc1022a223480583851225398617085490a96126c06f81b50e721ec43aa870f03b605fc08a81251cc24d147ca53bf90aa216c3c287c90fe237042a5810d022a074c446836f0a5a402c0d3891326bf0554968519180ca464442a885b0f921fc4270935f0a91464603280630dca18ac2e886a29e0b4644782424389f6090a9ddd17b0efe46929d8c06321194e9674885af1d691c2638486a6a7370c741bb8338a4a7468441949999332494a9cbc5710c2e215442b88590ff6202438393baa72717b417f861b24bd26664ca8998a70b0f34732535f87da12dc219499f92b2259c27a899ea6a714bc9d248fd812e23f2474c52d11d1236e30888daa4af1bc49af4ee18c4e4e5a733c6111ccd010e069804292bf1bb44af47378a5a1cda710c62524ad374634d93f29a8f1b0c770448d8d8238846ee919f01490ef607383bc8917123436e848a905f37442e0882f002200146a3502f80da40ba99bc307060a032a285c50b1fa54c0608a92e2a5cb0ba493e52c38c1e18645c252a380e601e4248529380ea01e4292528f8d021a0c085528b86d602e405d839328614a2691a8710a4b713442724e399c7207040e381a8a4af160411a859ca46705bc09081aaa42b420412d8eb2a41700d40b6949aa3f7070446f42a384ea0a8a8b0c31722c146e603a80772339464e36a81ac9fc301e47f05167839e0d7a8b0c37b06951cde0b78736a2b71b8c98081a8a25b1504291512786ea45327a5d0c91e960a74825511180aa166a65cc045197102063468211010140c60e391e09aef00bc6bb4fe187b600d27eec45f0afe0f6c2d04f7181e604ba788c2ed052109f6301827c9dc300cc01786c123c248540638df3991602926e6c69b2725361e17882509acb0dec1ce451f8a5a13640b7851f22c6149228fc52d0a3e148422d816f232d14ee29d946317352bae1bf8aea9a4f00ec0334a7b94f63a147f0902c99d7089c1364ce5844e30ca62dc04f18b52e1e0e6815094f72e1c53d4cb5a1b63b2412f909697630bcc1284aeb870a2baa5c3c26504b23a420b5c16b03ce069a5b8cebd166f434c12f908e95bb06b40d581e723c1208e04b8822952b1a6c6e64a7ba0e23f847534a65870a2b723bfc77f10ad296e29893ea81ff03f407f86909493141c35b41f183e24f92314c62920e2098c75348fd8a6615aa28fc52d0a3d229e78886a8908b0c0c81c476d811606a239bc4d90a4118a6130826b1d21131e34a8df2897f0e1453d448586fe2a22240d3d70dc90e261c38ce4854b0a942798481004e14c437881fb0ace1db42b684bf098e0dac2a18171071206a433d8093090a349a2abc4b1086d11462478d6508a24622240c4811ade1a5c9c244819ade0a9424084f3004e0dac36186290e6e1b4436788a70aa2155c532868f20151cde01384c30e6d18a6314857306d6211452d83151491211634b8abb158a23f41898844914f009c298836b02e22a5446f868f11d201e48b380c1114d2a56013836b295207ac2b2473789e62a540134481804e1bb41b585310d864fac4af81f50eda1cdc8188480952b14c449c4a65804e14c41b586c302e24d4c0d4855108f64a4a486d12d065523a60b8852491cb433c8838651222118a65ae837f0c511f1e05a80b307251c8653b823315ad18a653c8ad9196a2d722ffc4af12190e260b883890e4116361738392854b0a946b793fc8ab70dfc1cd42a5854a17fc9c3867b06261a5c013853106d61b0c2c686290dc61bc42ad925711ca1f1c268944d07e223a45c248e595422b6451092331589156e01386f10d1e14c41b581712016149429b85350ab601e422d81a922ce007c05a809c8f8f2d34533948919691636013858d0f8d143e271810d034e0554287448186d605c42408524914f1a3c45347c7a70e0c4c3e38a5b11ca29242b98a79069e2d72524c697149214ec8b048e58d1e009c298836b02e2402c292853700f2459c06088e494b7294ca368b368f8f1a5c54a8aaf15b22aec2b9862f099e1f1a524cbb7099e2e1a47ec697158a2b6429d88e98ae645822ffc5ff10e6009a453c1711ee121ce29888e88f8f4b0c8bd42a78ff64efa152c2a5125a17fc1534721804e1bc40fd853106d652148ce94a10352007494491f511fa0f22153c36b054e229c390853b0d2e29243e38872949321145b848a7854e482c5e484cf10e50a9e34b836b17220a9c4228b9a854f482c5d742a5854e0a923b6c36b02d252a2152c2a5004e163637881fb0a6217ea180ca5b0dc90a969c3869706d60c045e48b5d108a2f6ca2b8a79270e009c298836b02e20d7ca42919d06ea0a1c1398bb103d606a403d919305490c069c380270a620dac4538a49060214ec3178ee114ba))) (q (ReplayFast.packedGroup 6 0x14c40bb52a1809a47d294fcdf307b60292726c4fb1c9946fe46a84cf237d4a2625a92c08b47188c2d152498c6246b2920c6db0db2069a573c38515cd488e0da80df088946f61778290a06b092c9cd4791a2860ddc3c8475ba06a1d6a8c6c56301d6159a893c5e728bd43060e6845b006204ca850c5ed214142ae113822b15a542862f485e317d5227644e80caa0cf00f403350378072020a807c0f7025d3f5e8c68d609f9f03dc0b14289a54e0a227e3c4ad0a363dd27e2c1b313213ebe28481768b7316e43484f9582f61cca7c3c2dd0f613db61ea849d08193d8601c80669da7128ca194ea1863a0d2a74dc6250b3539ce376856c9967037c6594e618afa17bc2ce4e51842a0bac9264e3189560f8420c4dd7a71e0c0c81b4d8d85d247f42b0499987b6458a37fc33d1332016c37f4d3185e60952686c3670a42149425683db0712526a635c2f325412cde34d8e30848301544ea824095d313e494f4709899e13dc384499f8d16148429283e922c5266619c833d037604ba22cc4ad08b125f631885e11d4125de30d949692e718bc15390b892db201442c496786da0f024b0c69523fd25763179127078a0be492f4605a78218124adc0551fc1256623d922292ab1fb442a8e510a9124ee3768d8c922713dc929914491f318a459b48cf8b5e16a487f48c99fae1ba2446c36b06be19ec1b080771ed6189c8de48798506009a432c1bd02e921860cf92d681130f5424e805f00e206dc222931b02fa4a0c948844926060574044485f832a05da3e9c03b01ea060406b81632512019a286c4190066094a277c49909d6334a266c49d07aa102a1ebc0f50362058a1e3c4691a190ebe080921c874700ec9244335875e0e8c3714249879a137c1fa42439bae1e4a095d08b066e43c205fc22f1ed9015e19a8999018602fc2a0895902560924279914510624524374932305c2217c41d87f10fa620cc3e4806300ae232426788d50486152427884ef0366037c24c927724da0f1c48943358a1a2564095824909e626648a2883122921a5406180bf0a82019403083150dd2336c991862b066a0f5c19b85af1f8d0f5e032806300c242847d785ad09da1c0219ac4f324820194031895d0bae15f42b7896112b6183c57442498256256427988cf0492043485e424992b204ac12484f3123e45149d78830849314344ac812b119e21844cc84f3018602fc2a080570046005c1cb824912aa25b48a29323253e20cc41d87c90fe24c941f68e60849313cc4aa833507ae45149e68833261a1e1443c82490a5a07cc63543d780ca018c266868b0ba625cc34a8e310aea25da19ac5d90d4e20cc3c287c9066a1334271930d10f214b40f9836f034e05540b892d111f10cd62ec86a710661e1434a8dc504921484295893a8493055496893cd261a4f5a095c97d12b2030c05f8541133204ac19a88eb028a04342798967111a25d41eb8337276104ae4ac80c3017e15044cc899f066a051c279806300c24fc447589671ec204ac49982492396096481c4249a18224ca095c3d710ca01940318057072e04b409583371d3634c47c3412b82560c54267933d12ea045c12443d7899e0194031806109e20c047398faf1f8e1f5425085af01ae1f246a688d4849304b44c88ed31d3604b419b8249048e1ba461d885501be126441383d724513d868078f611f41267e4ac84f3018602fc2a0899900c205240e9833511d6259c446c4cf0a961fb43f787c90fae3704278888d12663d848604959818602fc2a0899f12b24514418914926121ba24acc959133f26644cf897d09ea0cd44b3497d866a25f24cfc99f018602fc2a0899900c601848558fcf0296074c7b0c54b0fd645247ca4f2382e21a3c1af499f818602fc2a080630046005c012812502fe3c8c7e28335133e42ac12f825b21ce419c11c8293056e211c7b04f23821a233c7918954a70317d411f830f14f53c8e4cc833527024f344be493b8c3224ea286c3350a1a2564286899f12f91436791850d27ca030c05f854127d2430606080bf00c643029f4c0c3017e1504791850d27ca03041c9837f2072097c76353e5866a24ca9ebc879201623e2791c999228a20ec3f88f2310661f2428693d711921a9403093e51b814f5e4cc850d228a20ec3f890bd021a1a9403093d69e472664286914510761fc43528061119e0c5479193e5821a4f5e2a581d327fd4f1687a85af21d94efe0b8897186d60d7a286c50d12b225c2984c06300c242ac19b8fce9baf1e1485849719bae266428686a50d2a019403186a312e24c8c31585d10bb217c44ad86171b8925c635286a30d2a01940319309264618ac2e885f1278a25c2984c6a50d4616941cb91452483133c419883110761f248a487d30fe2370446a86e90dca13bc2a4854b022a0f340da84a101be076c920840ca323057498450b1862e0d2a84dc4cf09dd375e2868999119e13e406180bf0a82375c0318065214201847e38337253d375e4cc88cf018602fc2a0850d09f21a9403180611bae42ac7d79191216247a425080631d3610b421590a721361a8c06d85a51a99464646784ed09f21a942ec91911191375e1e384cf11910f1e94f8337078e4512286c50d066a23aa446c061021a04540a481f3111934c608a81171323035c0ed894fa54a019a489d3451d35143619a897d12ce133c4cc899f10ca) (q (ReplayFast.packedGroup 6 0x1f401080b9017a02bc05d827682af01f4131826902ae245c0ac80bd017602e401080af0bb209de44e8341061e23e20acc8ef26fa0dd418a8c4a82af26f403e8263017600ac9268343112201f402c80bb017201cc03480750c8a0564340849d07aa1c8c13b827907660e2c49b83771e763fa4067803902ad1c8e039807700ea3f9479b8183030a40140a08f7a8d0301e403980751e7e1c8c7f6415980e601d479e8feb0306061480481411f01055e0ab81592451191602c807900e601a403b8075210e3ce47f3908520d6033c01c815702b212741ea827704f248a21cac62307fe4a8a044c5ab1dad01f62ec88b300fa4aec03e807700ea17640448349255a0d8c1d286450d06197c4db4089a5f201f203fc07300ee1894450407d80fe01f405d80b900ee01d42ec8393266219143418621136d01fe03e80bb0056176492680bb017201dc03a8885266101f61ca807900e601a403b80750bb201f44828863137a24dc45e8681261e245c48483771cea3a8c72d8ec31d5239ac13b827504f2034c24e83d5036e03dc04487392452110c927807f02c51a0605d807700ea0d8434086df11c122f61ca89bd126e02ec03b802b00ea17644db82511222269c48b836506c24ab4477868d0dbe22f42ce8615043e47224d3c90906ee16ac7494905872a01f42ec8905134e191449749a7817600ac2be86a128a1244661785ab182924161ca8911134e191605d80bd0c8a00ac128890522b1269e05d80bd0c8a26cc317837f1d95244605e80bb0c824f0a484c07700ea3a947608e78920b16ac73848e1841242da03ec07300ee4df403e862506da0b1a459c0af004202e405e80bb113a19042e848a186d20b1a442c68326a91a062e8807700ea0d9461694708af701cc03a81a3110a15ec482452780f201d434085270a5214921cac8a11d1202ec05c85d9122239c42d589a7136e26cc3088395116618841c948b391c24ab4a4388b2872b02ec05c839512113a361c2928c9ce302ec05e86431ce123ce1a2837f11e539c605d802b04a201e474b80771d1a3a7c2d389b292231a0c05d802b04a202e403b807526620d9448489b3122216ac1c28e9292134c3c05d802b04a202f403b86451ce24ff474685ab070a2422746ce8d0c063a7a9fecea30c063b2a738c0bb0056094403c8ec31ce20cdc74b5069817a02ec83453e983060772450c9af0bb21a8405e80bb114241a29c9c0bd017215029bec07700ea4902956c07700ea0da41b0524186ce0d824d7c5e9135d465605e80b90a853b061a28ec0a3070c3c1604e89817600ac9268e9500323a228acced70b523a52744c25d047e3a2272bc0bd0176190270bc6231cad2efe3179392972300cc01883269613188c2cd486d8c2221b247bc493091e0fb421d88f682e70da40b98285274d05ce01a817329350c6e36186c11611043e18d810f06592e2634f94029567369420f8da695432abc1f88aa08227044c34e8b8915662a8a5c4ce171722137c34f869d17122f14117869f0d3a46545e24b89822613ec5c44b918d3e1a745df8b90a24f146c8c149f981b603646d745dda6da173a089c5dd022607d470b89f909be50349be4fa9845e2ea24fcc1130bba07d44fc8e1727f92efe5c593e91f5127c69569362822717740ff84f3021a1a740898341029d044e2ee81f51c2e1a7c349813b15462ad44e784df0226371c6ec8c23177e10a46e48dcf0932036c033870f0f4e449c20845dd9c2e13cc08686d90d9e1a740a9814b00c245642ee89f10ace07341a0930f09e61b64367856d0ace129c34f8ab50456490450a4ab3a66a2aca510cad3045628829f9cac7045628622eed15927e6137c2798e170d3e1a74a14823b182233e46a48d350076035ca1b841f0852019c69b8d3f0e1e1c5c2a384990f4e1e3c5668ac70822177466c54378db21b3ca18c4290ad950a68ac84f3021a052c03081531c2e1b64367869d06824c3c4f8856d0ace129c0e69241a66e1b3c36d83c506ea1a748828aba93e30434279814b248245649f989f10d3a4cd28acc4f3021a052c8ac9241a46e4902a11c22f044e29a28acd3f309be27e49be822f0c2e4562a06c22f2329500e15b823aa7ff19b419552a580ce4a940f253f39c2e4fa49f953fd8d5220cc3b893e926c54fce551869f17161a747d48b90a7e30f141a053e98d3e2e2c1178aa2a67b1a7c5ce822f154d3ea630b8fa88447088c2664e378c3e4cf268ec1fb0acd34562798d1d1a2a151c71b53e588fa101a9ebc4831ad14f3620d84231c094f06622841f1855449e30b85711fa92efe6ec841f1b8d2e2634f869d0d262e245df8bb909be185c8938bbca763036c9a249f98d3a27e29bec69f26fa2ad24fccabb0d3a2e4408a89f8a737049c0a7538f8c3a11d29bec11513e5385e34f869d0bda17a45e244c98db21b3c26481fd0ad90926023824893e327c45598115171137c62758e1699d737c467547c58f8a1dba8a1c0fb243932ee1bb9143073609cca0c4519862e32ea1f3c3e70a32315a99ec2331f5146be8d7937ca61b0a141b152e585e208628b3c6250b3941f625a92e49d6307248b34e8ba0663ac47455033a066097c12d9048a06740cc132907c9f4306dc0d88fa09cdf016402d805f1cdd437e24c849b21bd4c26019802b004a00741b593a6a5af08346b0521181e606cc90852c18a52) (ReplayFast.packedGroup 6 0x6c01180291dda0b7416882d71dea3bc47778e59184a522c1ac8351267e3fc612d8eea984b3bb41688ef1042e00a41668ff105ba3bd401180cb05ae3bbc0178c25060e0e2a7f8ceed05be3fb67818feb896a3bfa7f4c4191fcb12c477f4fa98936128424f8efd1df23bec03c87249f2f3b040334f8989360b8493b4f8180ba3bbc037870f0f623bcc751cef503763b940da8e5f82763ba2696c70f0f4e1c44691842308523bd477c8ef705ba0f347518eef040e4aac0788d2d05d23c0c25085af081934b67518eef1a463bd438a87550e1e1d7410b8d171a5a45c41cb82931dd24c0c42681b506863b9c72f81da9d470b8c7514f7d85d24b1a79fc3cd0942169420687af0e2e00fc79e8ee91e7e3bb479d8f7b93aa3bc279fc03f079a12842d2840d0f5e1c5c79f8ef11e8303640334f3f807e3cf497e8ee89e7b035c0334f3b9dda3cde7798d231dea04ec19b8ee484fb0b6c13e4ed79de23c043278f029da749b49a24ec181b6396210bc2171d813b2e03380090819085e10b8eed1dfe073c73a4ec3905e3962760cee5039a3bfa75ec25f1dd93a9619b8eec9d470aac6964e97a54e0a42747c0d91cb139c62e2825099fb128478142179cb202cc062924d041a3bac1328ef1061e396477982651de20edc1d282171dd1331e9268eec842f085c7808e5901ae3bd40d780c500b2082472882551dd63bbc2e285bf1df23c0c2508e5b24da419a10bc2171cb119d6155830c842f4d04134820d1dd504a610a8eef00de08347758ee5198e0bc477f81cf0406169473882171df604a477e80ed19f9085e10a821705e2073c33a851b266139c67758ee51dfe080c01580250196129c2568efd1df63964094c3d500be00f48fc80130f5204a437c4cc7842a3bbc1068eeb0056009416d8f03198e330477f4cc785b63c0c1678ef11ce2331a745c1cb02653a262568efe9d0b4c1c7754e79892e0f3c22542eb9cf23bf41758eef00de0b94778805b059a1ec43a780c9018a3bfc2a085450ab23ba4740c39903c539e61728ef105e6305273ac3371de939c672c85bf04d23c02663c0ed1dfa39c40748ee91cb206cc0378059019a419c77f870f24da1ec472d82db1dea331c7814e71892e1264735cefb1c623be2628c3a518a1398e155830a9cbf05fc0ba4e5d836a0b4c3d84e5b80de0b6493b4e578952154c2a04dfb87ba48e26f8cd2924cd33f61328ef09897093410b8215041a0b041b4835d19fa085410682c1049a00ac0318c4b1dfa333638c8efe989708540178ee905263bbc1a182030932037c6668f0305b6312a666c215041a0b0477589011e0209a472c4c9d874a3bca625c05f00de4c0c941931b036630be0998ee4985b0edc7794c158ca23c0a5b8c6511df90f9e25683e695cf3bbc9178ee695cb193c78049d584be39624d9c4771da526be28d919e934f0dac99545bb8b763bca4d1c2651dd516ee09d8ee9036248dc77345b58b7616d24c0c37f070a2b924b5c37f15cd254e1bf8385144524de1c28ae2922f245c7cb84691df9245e23684651df51ece34f87b29223066c47749099caa386c2d78d70920b13ac08948f9993620b2479c055080d20a6067882891df012c09248bd809e1a7c45e48e180a6049245ec3db27c922ce34f801d13a9228608988638d3a228443184f509f22aba431c8a10d3a218c99e48a18d3e1a74450933d09ee08bc5f048a18d3e1a7427a84f91f5122662758ccc9123330c7098c9d1be2044a442c8850b5216ac70f48859aea169c6af486389ee2b323adc69d0682376239cc73920ae423c12d8ebc8e731ce4131825d1d091ce681682691d211c8e3148b708103020411d43919cbe0e44731825f1f110e461c882611cb91c36745872302b21c34745872302b23a0a391ce8b04ce09a412e8e8e8e1b0984740468186f645ba2bdc36b258a009a184c4cf09ee138a0abc115238d00862f6802080fb1d6c66d402180fa02f40168419004225ac184857b13461a640ab93d3130251644a9457b804226ba291c0bd017201e403a912c804301f405e802d004210621c8c26304d63df2010c5d9107e1a043508309017a02ec05c8021015e01e4039802900ea176428386b70d7a395c1c885410da61b549878523113a173c2be870d15ba08042f4857a8e1b01cc014801900ea04940a081a88d03395c03e85d90d0202f401686d50a0e2102340c6a1017601dc0158075233a1a3492693a2861301f405e802d0612136c20c465f86ce46e2322c6971e81149e313916a86130c24293837526fa0e1448b452782ae451c4774349a49a173a184c9bd02ae02f405d86410c5e02ec05c893707260dfc8bd8dfb0e1909e6016841884ef1a0c34685cc82af183c4de407f8c36498a03ec07d02ae008405c80bd015e02ec44e807f003200ac1c98279255a0c2413b427980fe02ec05c826b004202f4057889d0bb209e48ca85270bc641a481c892e84f3098c01080b9017a02bc05d889d00fe02ec05c839300ee01d4837909511e63fc203fc5d900fe0ecc434834880ff008405c80bd015e02ec2ec889d003201dc015807526fa4cc4341865f074a01fc13bc23902b3098c1358269205501fe039801900ee00ac160807f047d055e05e80bb01720084057807700ea17640ab81591e1609dc48b802706c62274442889884ef26f403e82690c1e1abc47741598bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d66268ef9182a3c0400984291dee0f341a88f03094209e472c8059081a49cc6918175061e3bd477482e301ae16d20bacf37002705d477c8279042e3bf41058efb0b763bbc03b8d3926da3bb433a80611dca39642fc801305ba312a2fcc1b30376245a2ddcef904f2396477e820b1df630bc44e8eed05ae17e400985bb1dc922760ba821700c60b9444e4c2f84163bec77c8efd185e31369748eec985f09e472c91f90f524a0c10382d70026057c7798f031d4609f4173933284173bf40ba812d042e01e49b68eed04160c3c5d8c2e71dea0cdc6174675842e3fcc69c420b82ea085c03c936d1dda3be41058f0305d2032c0308ee50bf33bcc1d28e748417126472c8ec104f2016416f825b1dd63bcc1db83a51dd23bd40da86751dde3e0472d92731d9505d677c80c902ea0c3c13c820b1dda2ec477e85f91fd9312e64e8ef48bf3396416f8ef3074a3a8c00985f89763032406180bd042e3332105c20b0dc21b74157ce51260e0b220bacef901920c3424a80c91cb20164096821705262ec436f830f055e0ae47778eeb00de081412d8eed1de645c41d28ee9035a3bd406b81b505b21ca49ae8c370eca312c4268174976303241878c4f189a0ec4779491797623bd213ccc2d1dda09e40af8f030b5e3be460a8f0104f2057c7818423083e3bdc7f2821700ca34e477785a51c623bf424d8ec11cb23bec48b83cf0c06112c76987b484f330b47768c151e02396413c8d03061a3c0c16682e705c616bc77c841f1dee00fc60a8f011cb2108c77e8ec109363e04175cf3d05d509e62d28217060a314477c80651dfe12c413c80ca98a330b477685a50b5e18ec7814c2d8b4a4d72162c2e90589305672c826304d23a147764bb187563ba24eacef11dd619d617186748ec70b5493b4719861a0a4c13e45f99d123bea0bac1751dcd173624c8c848b874d742588ef1083200cc5d88c148b6b3bbc0da8e5a86a316d472c83511de23c0475e80b50bf116d61a88ef10b6a3c022dbc1b51d0116d625482170b720bcc2df8f0686a33c041a88d4088f303b468b83b10c4e0c321a8c5bf1dda39642148ef7007e3bcc67b8ee901ae3cf46968ff085d730b4774424f81da3df20b3ce5902ce093c77880651df2127477d80631dda3bcc06080b1092a313c626825b1dd60c3464a82b920da154423c84ca82cf0bac10b816705d21c62175c07900423bec780849d04ef108c77c424f80c63af20b3ce591de2097c7768e5902ce091e10489a282cf0bcc75e412d80621d8c77c81671dce04b424a849d18a23bfa096ceff048e173409681671dce1d8c77c85b51dca008c1758ef10ebe3bf41278ec31dd1093e12382eb1de216d4772824f04ee3bb2175c24f0b71091e1278eed0b6a16dc772412d9dfe04b47608e8f0b9a3bf477880c90b8504b62da8ee5025a093c7768e5f1dea091c1738f7a848f0bac2da8ee5049e3bb47798e5f1dea059c773805b06a2085c98d9283048e275477883a5245e0e2c777834326060a4c1854e5f8b6a3b941278ea485d73bfc0b38ee7006201c477d84ad05d5314677d82eb8a36315a127c5b51dca093c1728ef11d1e0bc477a81bb05d5309625691268b9b008c0148217019a3b0406584a71df909de19b8ef51de60e94979416782ce1734778416782ce3c0c13b8eed0b6a3b947798eff066e314477a45cd84ee16e20b3c2771dda16d477281670b6f396419b8c251de9059e2db82771dda3dec2da8ee504ee3bb477983371dea1d8c77c84a1036e0d44036805b088a1ebc98d92350b5e03c40188217074a0e2c1a181670a1239641878d17016e3bf462b91f91df516de0118029042e39aa13bc277005e094a13bc02f24a23bd413b8f010b7e1d8c77c8f03094216d477281b700da016c1a880f1005e085c2db8ef11d1e4934728931b01923bbc91a834502ce14242a18efe84ef16d43b181550bb209dc179824e84ef4a3c13b85cd0d16042a3b1c5b51dca1d8c7768ef3066e3bd472c8217184a275477883a50725309617391c28ec71d8c01785cb0b8a30dc76b45c38b6a3b940118029042e170a3b1c0311fd1170e67080ed1dea4db475245b785ca093a2dac5b50b6e3c0c1748ef105e616e64ea8eec8b6f1d8c2da81011dce01b4082810306a2313c62685b91de20b9477685c3184a39641318f011cbe16dc77c4e5f9dda0174250931b1d82035c77e8f3b1dd130962e185b50b723bc41728eed00ba0404773876300da0d44612931b1de6396406b8e5e8b87040477385b50b723bc41738ef505c63bbc1a282e51dda081c3b180c906a203c40189283246a0a040b386030a12315c77d45b993aa3bb472c802f020604146278c4d04d63c0412985c30b711d8e2da80c902023b9c0118029036206e47748ef525020bc48ef8e588b6b00a401182170ec6032c2da8ef5049e3bb472c825f1de63bc41d287c69a47348c7794763816e16d477a824f1dda27547788c9d061d16d63b18feb0ec6093c77681050206313c62690050b6a3c04804c2631cb1401631f8763804600a410b87631cd7033476080cb1dfa129c77f4c258942127c73547639e06040477381b906ea093c776805d020600bc6128eef040e0d143b1884d0526396412d8d771dd51d8e036835101e21d8c941924f2636059c250849f0a123be48cf8efa984b0a447d2828a86a30b34017924d0062) (ReplayFast.packedGroup 6 0x1a548d586491b8916ce19f883f0cb616ca541c5710af22daa513c5870bed287e3188cdc93a71a543f949238d424f0c7da8a27216d238e3a182a890d319441d0475f8872327c21b465b8be621a22fcc105159612e48d445b38bb217d456a87ff15a111460ec807c8793186432d4105820a114456c8b93063b2114549410588a22b643508ad5209e215c40486310c76041455c831d0a02092c3ff85b315a217d47e884eb22750c762288ad91a46114456c85d9127504a60fa85310a0a39ca082c3c9039a04cc082831d0a62114456c83c9039a1bb42fc9237199e07d42b681a31046129c09485250a8517e62288cf6863b2ab434c81270bf22a4c491845115b21bb434e860d0c36186450f8a9f0a5e382c541831d06ee23222fccaad13a62b0c2288ad90dda14146968ad5209e518442a45c38de214c41b78e090bf111462f686950d52441441983750b862a0c1bd8a930de2398c0fd816723fe0dbc0fd85310792238c306861b0c322b0c50f8a9f0d820c1404b84510ebe06a2731c69513a62b0c3f945c3a20a170c1bf8a928a1f13442874e5f821a516a2e1c6950d862b0c8ff43c98b862a7c30c83c90dda3f7c56c45c387921bb456c8fdf0b86194c32483c90dda2b643788a9306fe45322e1d1b107921bb456c86f115264f4c56a85c30c620c0c90b8fd29cb30c0c2ad4ac38c322b0c2978a9e9c7b0fb44694d1d8a623472691c6a10bc62b5267ac5c30bce4f4c56843c999ea2a7c1e485030986158a67acaad19ea2a4c30c83c90d32140c2b381d3282133d61e481ff23310f262978a9f0a06348c54981ff0dc2379456c833f1a5a0f2456a863b26ba33d26f2c5ed113934b6350921e9a4714bc54f8619155a1a644914d038c4e382a67ec57124b9237634f88dc99ef141456c4ac38c1a186c8d89313143d274e4e986c30d8205e4541815d158533be2f991d88427084c2cb8d6099bf42fc7a9829721a93336317863117dd1156295862308aa0ff424845b18aea18dc2d848bf85fe22fa153c6170c5e0a9c7334cc78c62163a658c06f256d0f8e5c883e2993b394412a82f106b932562f192a8990b510466f4c57a0d60d148404c518d3238f2627d1d3067131361bf8dd6989708bc2c8482b903e202492e47ffa09e18c49cb45918d3620ac36287ff0ef24ffc2c84c2f89f245124b2c62f12c91bae8f586ea905f12644174c2583660772486c317121930562df8d308b470ffc2d1434b90aa1e14975944b0695122e249852b18ae122a053c7a90e22102c0538066976303d41d14b718352012c0d340b9815e02e41004ae781f605da572c04b281d275607189a38096026a48bc5d70ba618ac2ec91e8841719cc33e820a917f17a430d86312672379232dc4b90cb5227630c896090bf1a6c8b7482386e2069a3b2c051029d1d8e30c8cdc8e53128c23d8c6c8e3301e425692788ceb1b841e145f98de20dbc8ae45e1888648ac288458f8c2e176c2b8865b117e163a2e1c5e115a916ee150876b065516e631285a08b6b08bc53f44e186e205b48ce82b103450b461b582d087670fb421d88fc86a30dfca1e42eb89ee0baa179c12120510bae26783f109c10b4680588e91d625292140c1cf0a8109e6313802684ef189c411425185ea49fa126c47d2925091e07d885e842f03743b1416786de0f12096c6d3232504a623d91f5003e5022055c04f1fc1004e0098e5901563bb416882dd05ae096c7788ef51dde3bac77983a51cc502ae00980ab02523bd4169824d1de104a600980ab0251004e0098ef11cb2097c77680131de204b472c82471345004e09681671df2004c05b80b5042e03b47d48efd1e06125c1288efb1dda0f848048cb11e0109460b38ef909363bfc78185cb0b85059e24c84a11dfa3c0c0b38efe848f083400980b51cb209441238ef104d63c047cf85bf19fa3be2123c013016a085c0768fa91dfa3c0c24c85cb1df104b612382771dda04a60968ee50026033405a8e59249a09548f98eeb04ca09a47788f0101da03a42e28efd1dd23be4094882e84ef091c0968ee50026033472c805904be40247788f011de603b407483a51dfa3ba40d982790f6249dc3879273268a09dc77b8009049620b420f8ef884f301bc0368ae684ef004c06680671cb1091e0968ee51dea3a941238ef11dea093672c93071dd600f4009812d1dca03b477e81bb019a01647288eef1cb649b47cb42479cb2099412f82471dd608347764247802602d472c825f198d057e2aa8c24825b04b410b81328027004c0af85b882eb145c0bb415f8026057c1798f0316e2057c1798f0300262b9413b8e5902ea004c9ab89a282eb057c1798f030026093472c82651dd63bcc91e8f3f1ded057e00982471cb1004e7788c151e02004c0af8eed0b8a4d720afc1751dfa3bc40098065042e0d440af849b092e3c0c77d82e900f2032a0afc3511de63bc40098065042e09e478182e902be032c1d983a526f909e6778835100260194096821704f23bec03c8bb1019509e677882791dde0b5c0ba8efd1d82396402c85b500de1ca43b2820705d6180c1738281070a3bd22dacef31de233bc75143519de23f9400942eb80de1ca43b2871884f3396412d89d482eb3bc460a8f010846004e13c8c151e023be400983511e0605d42148ef7079a39642148ef7007e128420687af0e2e0baa105c6270e75)) (q (ReplayFast.packedGroup 6 0x434481810486970e14374815d06953fce297856c9fe30dc47f6c0970a6606a27f5c18125a13f5637881fb02cd3c2e30b89608b8707ec78585c31a390636299818c91b71a5c7ea47f98ff21fa446d4fe9816a45d27a7cfe91e9e119c2328f4c9e9f43dc2368f4e9fd33d44881846921f13f969b18903043e0434814942d0ed925161b8894496332c64161498d838e527a00bc01713193e5e00b8f968217005c0854ac3802e2b0a621c0171885066600b81988b87005c2e14719802e1c622c1c0170b053f8600b92188157005c0554dfb802e37ea4adc01712b5093e00b824e84a3005c1284173802e05ca70ec0171c393f6e00b93a69fa3005c99b4d0d802e34327dfc01720f92e4e00b8b9283e3005c0f84f3b802e3f821c4c01707110a3e00b828e897b005c25e4f31802e522a70bc0171c2d222e00b888a933b005c4ce4d39802e34e2791c01724f93c1600b924a9df3005c9324ec1802e4a026bdc0171af51c4e00b87129983005c6604ce1802e3382065c01701953af600b914e806b005c01a4a83897244724dcc39b04e60be445b49ab8c4e4fd20c6c371012e23f40d5843b031925163138097059124ce30b8a9492570dac79188e8924f12d42a0458f87e2163a48fc36b22fd193e327839a90574e6440e444f90560f220bec17d089d23ae0b68ef880c3005c8c3900b050a3cea02bc0e926fd0096076936c802f009400b833f002e018402b48b9879a0fd239fc4cf18a1142e24c8d4c8763096460b41e58496178c9964017802e015a0efcd2504be34aa058cc3d1ad6096c6a1402383ca028c0ef4017802e20cc42a8fd3244e26e200bc0250a0602c4798801700460494298836f021a1bc439f8771076223ac18a832f1c8608bc45c88dd13550ec601286f103fe3cc400b8023024a14c42b684b70a6200941b786f103fe17ec39f85ed220a0dd41e282f90a16183448f869f076101862828060918b14240b147fb8ff61dc49ff88c4923f185c30c89448edb0dc448f40258eda009248fc0970c4e0b2a48dc3710c4a296a012d0390049230605180668edb0c0c012465ba4262ab22f8c61d0cb504ae30e85711e0902c6281806180c202c40a840c182563efa058c1f51d7901963b6904c80c71a8435d402580ca03040588063002e00942f8893327023fd402b45f18be224ac03280c10162018c187936114f620cc10f877126c623022f8c5f100ca03040588063061e1c8a2f8c0c10162005c01285f1061e08fc032806314f51db62d79058818715dc541406580ae246c0328ec11265019606180c100ca018c26d85011256190c318912f215e16ac3b6913a9237246c49389329237247c27b891a924f247c06180c109b624ac32185e30c620194030876d226213ac7e8476d8bea1ffc49341f783ee1db210ec05304390a26348835b051139e61768e789f6f0ffc5844fb5992a4f1c32e4fa98bea50ec2fa859f8d6e19fc2cf4a558b0208342ce487790ee295427b8a4c9f43281ca0e8ba69ef3508c9f94f2d9e5a06140c18f789e5b004c0c08f2c9f3f193432c90ea9f2f01d49c54f1980d601c478c4f81894210427bec36906b9116e231845a9ef717a45bf4f7587e24e3a7b5cbed131e2f527b0c05f094249d279dc4d91e753cfe0fa853110453cee26b803482171a2c0854f37824e06cc7d08fda9e0f07041004f03a19613ac7db4f018ada070c2b14eff809a08fa77ec69b022a45a24c6c07713193bee1b3835c9df304840d148cfa22e233c8474ef7a26a193c8704ef589423532167c06f059e49da49cc6dd0da224e2779ce1923da1332645c1c9095a478c0188c8a9de31a0c34685ce9ddf025c31393fa9ddb4e1c539861517d9312e30b8c4a921b08bc2f4890c9dd712bc7ba4ee98c32210a121c1550485312e2f48c4a9157185c4554d0786ee341c81a480186062002773c5f1216d090e121839c9dcb0d040a646e183a601f21c7c6e10daa12941c74ed78c1e0412769c61723a13b2e317860f19b93b0e10f90b69d7b005c0118ebc988738846214ea59d4a1d4a760c6a5068110fe1c2843e9d7b04940a74ea5a4c22ab2085c10b0b053a861bb8ea09acb07646b24ea39d46405432790249d47196432690189d1f1a6434d8a869d1343bc864865121e9111e3078b6481a7034c2234e85a3e2041216cc2dd05b241aa740c1811ac939e6341867b0d121a3c74b4e7582063a2a735c4671051399e1c286e8957306c455c4e638c3645423e9c1b10fa5395e0e78e5685471854151415982b240ca28fc02f0a3d0a962c382a49c33127483a4e0988ca39e2696c6ef1a5934763788d1c841714bc1054dcb8932334a6e2c2b123ad35a60398dca9a47033c7b044c98a0613224acc4a312b12dae257860087af06041eb402d805a2daa67bc6ed26a527560cd89d499eb07149024ccf81ce4f5a5c9c36b24151ace30886b28537184414d451f8036147a5b5c019251517ee29785fa82d714b40b54ad98a56529a084c51d02112b560718d6895a31a5434d8ac49597038c9934ac380a2476a55cc0d127d12ab60db900e953f0a5c81b4199838e492a0bac1c901f606640ba42ef85de36c2520c52f0c46130c5204a9385e2095232dc3f109f646ba2fcc4cf1c3116ce33f8a48863b189c7b54105863a04145658ab90bf213e42d98ad88bf3041456585b315b217e454f8cf523d2) (q (ReplayFast.packedGroup 6 0x13d45824167a6ba059a77bcee5161d3bbe2f48ba89dcb17945884311809a0c4257ccaf70bca2be258bc4d1104d28ee17f8a3a94db186430b8b2294bb17a458b4a5394a6297427a8a6c82171a340854ce9a8ca33a2750cebd0ad93a569f38ba882570fc40954e81a7aa2e82726cbc917ce13d45d74a2386060bfc5114e378a663bba534c61714d132ee307934a8ffb1ff44124c37803a02622abc5570ebd2b964ea8ae50ad92bce57984f709f62bf2534c61b14d12fee30e86c4926f0dfc49b4bbd86fe2d125dac35d038e46725c7cb8727512b6e1c2837f15b52de606493f896cb18bc9d94b37870a0dfc56f4a6586fe299251eca3d175d2c0e30c861716fd2a0e3609056947b0fc45c2495ba93a1482335c6cb0d821b24052929f0cd525260d881b30e6648045fd444585ca08620bec17d0889018e3778062924f249c2d485ab2201249e84285a7212102260448e950b4e3a7a489cc3724a20f12044c5a9011120f606780d71e491c268168f39053241aa382d103078519ae2498c6c8bf30aac9e44013807600e400941e381ae078a2f8cef7227643a432891328b174d6c493458981d6132a2bdcba709ea2f0a2adc6c10a5a2372287c76d116e3cac13b820f00ee01541ed895b17261cdc9f744c789f252021f9d1611d024b8a19dc61b12c1003e4ca81050bda27c41138995020a0c542f6800f227a0cec1f7c9c9022a294219dc995020a003c1f983ef0bda131c28786a9106620c43b8877b1e9217b4354883d0f3620c43bd914910664bac18a913d021a27c410f86230a6207d42bd836b1f46069c595815502da38744b085a128564d1c1f684d11b060dfc8bd833b0ab6244c8a9811100e20e7416a91f68a1f239c51c44c78bda003c8d043f387e6265400781050bda1aa4419877110621dec7a48e4314710fce4ca800f020a17b435488330ee2009c72184c687df0fbc2f686a910661dc40078995020a0fcc2878a0727da2e9a287c5ed0d5220cc3b88e3713924fb452843f387e617b435488330ee220d48bf8695054a24b441244c794d62724a0f8a5087e717b435488330ee220c43bd8f4887df26545ab8995001e28e42f68e3702090c8603b80732615003e4ca8105001e17b435488310ef620cc3b8837f0e090c2633584e4801f003c4ca89e7020a0c542f692e72279003e4ca85ed0bf21aa4419883d0ee21e6c0078fe50209003e4ca8de5001e17e42f686a910661dc48028f3f0f0a05547508af102e22dd497587c90a6207d41b88b6f16ca13dc287400f932a17e4384800f06120c845bc43098c320c22190c6250bda1aa44198771200a20f43cd883b0fe21f243c2837109f604144f8821f19762cdc1908b0322b22ed2190c4cf06422352184c709132a3d8c5de84f7098d0bae2968171133d003e38485ed0d5220cc3e4817f132a1a54175894b16fa2dbc51e8949099e23541f983ef098e162c2c48309001e209a263d40702090bae38485ed0d5220cc3e4899505d617c45e19349098d0bae5de82eb17bd1c262fc899517422d945c784f9088e2a0a2fcc995168217e45a885ed0d4a2cd4384810d1dc917e64ca83710bda13e4353883b0fe211c45938627012e17e459a4b3789f613447268321966e0fb42b785a0831b3c9c992810d0319003e190831f001d46be1bb91d4a34329144b043098f921a542678309104e0c8408c519581b6019a88ed11d154613e455351938c1e1fca772c53103ea140c7729237034e068c36a85fb0ace15b40e68c7b003604ca8c3c88b0b713d262f687051c863d228bfce4314e11c169b1870504b252ba8bac2ff145d45ae3b68057128945a61258a909e77097c8644f199e563cec13b48a3845e08ac50843c7819e0f1a0f7c52903dd0186451806083ef0db40fb4a9f819e2a7a66cc0df19b120be06b882e8bcb183c2f24e179612385a48fc52d123d147e018851e961315fc5844e7980da3c621aac3551cf134369498d0c8c0b183c30243c7808a0f1a491c5ef12451ffe2f487fe89c30c942704e5d81ba3972860c4ad2181336624c8cd892e7185c4b945e58bca25820b9d2ad02e53f6ea4c8fda9e930ddc51543dd87ba3d22778d35b1de13e7e294852f16e923ae0f988ea9def3e7c77b515da0de4b320c6c3ed031945666f68fa2a2a3102484d514fa052009a8a6c6d10daa0b0a188c2b70621440e0a891031d1544d628191318de24af22c4c4f7099e1622897c6f103fe17ea896c1ff02a5449e08a8308a23b13eca0a5117956a0c24554510382a603e40a850f78d1e1a0c10c8ef0a1d705b401a50bf89f651da857c4370872105420342df85be081c3018cb095eb5094a2141ef83de2bd2807c367201d316e18a815692731b7c0fa893918b6353a458c3671161160e2c185cea12b0dc446e4b0987fa2c22223c619088d41f629886f1236541d6312873a94eb183c30d8a749703183c30c8b8098871894621506f816a03242654af58a6e15a251ec4fb14792bce57984f915e941b605b80c7040141a608a8c50a0af14a43714bdd97822f746e08ba4965302cc5945037809e06b222fd1a110a910061f688d4812b117c200809527f540d62a081c90a4940ce1618eff058d40ae02a8432a04b344c0a85019839e032a4aac69512aa1fcc32986472771405627c9322a0130be480443c98c5e0f22807c3891fb540261ba8fd4a00b) (ReplayFast.packedGroup 6 0x1ccc58d8721136e23a45ec942f170609de25e827690072b5c34d91e48eeb183c5f7473395ae1a6c5f7860f0e650cbe30d877486130cbc40187770b261f3c18447759c86089c3ba87431fb91cce1c28ccd23c91c8653b8bef0c2a508456b42a982ae2eb204ecfd515ae07ec378853106de2dc40d480e50e660aa458d872106c20274171888c8e673f540fd853106de069c08681a901ca01ec5b882f90de21c8453b809d0c361ccc5f5823311c60cc2399d3bd0f8a2c6c39992df068a0742390cfd503f614c41b781a90de2025c15b82bb0e4242542ad8b17014a36b47d1472197d642842fb8bf7045e352483e42a995ae07ec298836f034e043497187750e863f540d480e516e20be4378845d0552237404b8beb26762432154c07b14ee027430d82a90f8a1c845f55213867e33ba905c0d71951481606b92a48b431a7c2d086c90d2131ae2df8c6aa403146c22c51fd894e40622abc50119ee130c2ab45db8bb62a3a8d9c697236547ee2848538a3ef416486a829d1ea542ae11d8d49144328848558a72944308bc51047878dda1e1a839c6a12815307630d8c1c99d70a0c1428405051e3c623bfc3390efe1ba2596c5e305fe092c6758e4292df092c4b742a385fe0a8a3b5c60f0bda2cb2151c22705461dac6724ce78f8e339a754c30305fe28d21f9c79b0ef21e341f94e93846e08d401a40138026019a65accb51d2609ac13190729d273aa41308e92a3e3017c038849d24ed289e23687a38e3a1e8c93983cd0b9a0fdc2d28a269147228c5478227146947b62f4862f225547ae36a86d106164bdc69c82c89fb317bc8b34a4f949e089c55447fd8c2e1ff263dc6232741240e37887c58d3e3f622a8cc950f8a240a15fc04d18f64a8415f8550a3d30aac11d51df892e1194425488180de22028edc03f00ce4ec406b900ca07f0dfc5914ec985720c2a743ce8720ba436c1328ec89d0f3a1c7548269207d45d618191749d0f099c1358e86a2ab03248fe42c19ca24d741605027a3f63e92811c2e71ef93f66311915492b714b44ad4f6f8da64ac2392c7250bad110625a8440996301746584bf78bee42845fb4f6b9a2e22da751cea32046409c32890168887110c7b54cb1840e0b5c6584f2d8592015c16542f396120bcc8ec4f1b9e5a3f647968f1b1edd47667108035046e385a793c6250b0208d42d04d9fa39e3c9a263c4c71b3e13e432491aa93571b0429589aaa3af12dc8db51d18c36178c31892b91839262e2a4898b209d470e307861b1471456e299862322b52fce2998bf2a3671a6434d8aa88c0b283c08a8bae87672eb408a8a0c854f0a9c1d986048ff318bc3fc51a5845e28728c1c191058d04ae34b812a96570dbc0f98b2a88bf117c372517f8c62311a8bdcacd266a2aba33ac6d30ce945863178104a2b30a1498450c9a6b24d32049c53301264e7a825d0c92096099475950bf82da4672740d0bf1d01454e2eb84250b9d452e215842d1e5544ee61e884718ed42e633e93aa9657048c59550b180664eb272fd2e31cbe42c2785c23b20a5179e2f38f0a94a3272485c8a5098eb1a5c63a513387e21392880c25923492df62388b7c867b0c54481833d021a4e6a54dc6170c322a6a67ec5df19f907be37881ee8adb1b1c36586c10a7215b42618b53014a130495a48958c3222524aec60f12b9025600f80949eeb1a647ba4289a5aa0a22486c617121941ee11789f0a0a717b40b9934912c140de75885409fbb0bfc1544b6f95261c322adc3710ab5111e5b784f7088d37960919036945b186c30c8a2c96df183c30c8b6e96d3183c5964b178d3e167434286e295f33f740524af1885650c2303c60f15e105ce829831520f61a7c4cf862502e6003c7ee86071fa620cc418877b15f241f45b485b90ade15f477b869509f62c5c8804b699dee05cc83d800f133e189434f90531fba3f4c418877b15f241f430384f3062a13ec27b8ee7001e0fb47e988310ef620cc3e4910109a207cc272810d0296049c19e824b1775181e4cf8b690b7215f42b785ed0d4e20e44028833101e189483d83711bca111c3038b6504e6506492f4de58bda1a9c419869520a60c544cf8b690b7215bc413857d02e613446f28b750bca2dca880cbcf0bca2f325b4cb691def111c7ef4b6987da05cc2f686a710661f2446a93251bca2da257cc0a506ea52bc57792af247e1e02411c37103460ab41e24173933e189483d90530bda14b435488330ee21e14880800f02e607cc8998af925c604349af882295f33b9c77b84fb15f144ce82985ed20f6267c2969101001e05cc0f986a910661e14861810d104605549688fdf22962bc630c8af0a20341ec29686c10c4a1a7c39d800e933f29147ef41738a5a147c2918171133e16e420183fb111601840b98f31050a073c1c39330a17304549b586a6a0f717b483d844712c141ee2f686a910661dc482993ed1fbe27ae307861913d5415e34a8824a0a72654082486b822a21ac9f6500fa7ee0412471c8e30ee93ae68298eb904ca433a0a9c153029e06fc099460796ca111c303925d1755401630c91d09f4734742169256850f0a1c8074a838de22a0a7b1d21520953d26131907a8a3b345c28e82769e7f12f42494a6f8c2e29ba792c07700e602bc05d9182960b41bc68b4a3b860628ea221cb7f17aa110c5f647f98ff242e257dcb1315f6)))) (q (q (ReplayFast.packedGroup 6 0x4c62041c0ed20e2039c79c8e91010642443889291051a355439184b70bb21d8a146c82900860a4c14b902d05de41aa13fc1b5211a395c84040879a463a42041d08d019a03b40738f3901d6401c74880391e7a29ec388929120e202d40438fe703062a7c041906b052636c2043c71125221c3c13f908301da41c416a8e9100b2039c79c803900d603ac80380cd051a39743d8908103663eac080808708d2421c28d83af19ea05fc54f835920d5021e0438085052e05fc943906a851b02cc05a80af0942127c84290871ece146c147919a84ff03b483882d51d2201640738f39007201ac0759007019a106c84284a1084e3cf438787b103663eac07580b3269d09ee91b8faa849b1a5c48342438e9e03642a3932083a332b465586e2838b15cc04b88f7096e0a9a0bcc37f0c6250fa0b7c1ab04e636e20adc3770485034e2fa8e208143173c2e984b30c01027e1f68594811f1a8435b40258d0a189401283ff0b35009636586c10d8604242318625052600949bc808f046a0aac2cc82b11e2246f42b584931bc210ec8cf84b7182649c46038f950f022fe40ad84a1008a1bdc069408f804a1b3434486850cfa1a1c31285a107fa023c1658813068d023e03b86c1049a023c24182ad014a303c3c0865102b6330404f40258d0a3b8436686c10212189401282c901421cf41268346804b1b3436586c10d0a19f408486250b324a8c0b78179058e15ac2498c87233e128c076815b1816032c0128f9503a20b9c60185d708ba16bc1a2927a82f31b040bc87ab02f2023c08492850c4a1b2c2cc92a3052612240e282db0d82467c938843b1f2a07443c08c0f18264954601815b0932081c257825108ba0d140dc8670838b042413f4179851a0424942862502de023c1498179038a1b0436585990912467c21d827f05b649c43c08f9503a21174607827b1826300c1a284990f990b6e21e815a84ff4a1431c41c58d961664244928504fe1bec0e28ddc851b25245ff427f8d820bd42ff41c58d821b2c2cc8489233e1a1433e862b0bae09fa0bcd285241a02947ca81d10f022ffc14692cf036203740ad86fb0c06127c6588c0282df031c0b780311be6073c04f416f8c4a1b2c2cc92a3046a042436682931d2605bc942817905b607141e293d3129a09fe317827e85b706bc06380b3018a1a14343920d07d6029414681d10f022ffc2048e71039e344c96787df01ba123448582df180507162cc928502f21b2c0bd86fd091210ec1f081c5013e1b0429c41c5818a1b2c36184630a8a15a40e68cf118261e0422e8e6f181e2ffc13d84991cba31a20bcc1c3013d05be06285990d9a1b2c08484630c4a0b1c2b58493190e10ec0ad8bf91826301c7ca81d100be128402282db109e2ffc8b88aee82131a7c1b88097021205bc8148fed01f605e418e85270ab6456c8188d47018a031c33582911ed505e60b7902906e23fb407d80750212025c0bf84630526161c0bc81c5128a22dc11b82351d26387478c92f722aa0f2c58483fd08aa009412788fd233e175c00785f5068201fc17993a5107a39944238f4c838b05e4363816f20520dc47f680fb00ea025c34f81c51d260ff422a88fd1ed20d6c9ee9244838b05bc81483711fda03ec03a81090eda07142028e1d0b720ff401a8285072907163b682e306e205bc7f681790d8e042434f81710a3a3a5a0bcc16f20520dc47f680fb00ea042433f8ee102f2071470b85b90d5a0ff401a8285042a35fc0078aeb06823d8a1cad2f723c107160bc816f20520dc47f680fb00ea025c74983fd08aa23f40e293dd23c107160b7902906e23fb407d80751d262c24356809708aa05e4084816919d61bca0bcc67f1dc21a0c0b7902906e23fb407d80750212025c4a288b7046a3a4c97b8f1908aa345c81191e082df05e40e28533072a025c1b891d9024206ac0b783ff1c6d07160848533072a05e48b580970a660dc42cc8e93246638da0bcc109012e14cc1b8869f00622c2422a817917e617d40e242f39d7e211c7a941c583ea1bca0bcc6c315ba0504577410983e60bcc2fa80970bc20ecc81483711fda03ec7498455046e08d4179859911fa04240aa8f2b0946165c299869f27a6452c31d86a3060a3f440e2815108f2056c31781788d4740a41b88fed01f622dc39086a30d220d6c5c847218d864f748f145e187660dc431281f320523fb407d8b2b1c3a4e82179c2f3076701e41ff88fc85e707cc179407f8eea01fc56b83b32705027608682a880ff2b5c03f809d06fe2d6a03fc07f170618648a3407f8d3602745ad807f14ee1dd434d83df10be1b140e982f90ef240a49b7876c8487090c08692e30ede1dc494e8793137232fa121c533012e0dc481481ab03a6090a154c6992825027656b809d141a0c543ba82a8813b200c390809d060a1ccc58d8283116e2e0c1b6836102e22f64a178bee813b200c3998b1b0e420db431d85e10166031c0b481e9013a2f947f68b83099612e448645e197de26dc2f085311d7a44d22f0c5e10d1e238c21d888c8bc3200c3998b1b0e420db44db835d06be0a140b680930bc22e0a049c627097a024c78c45e190061ccc58d93bf17b21c841b6835f02aa1782486c7331636200c0b4924104ae33348549121066e3f340e6913691c7200c3998b1b131e2f649df81710d1e256a401c37517de33343078802911b) (q (ReplayFast.packedGroup 6 0x6cc74880592112037c6aa8499105e13b484681750856423c01082971fce01b414e871d0e8249dc16a9071054e3ce401c8183010a11bc7e7925922c90b56041821705a642446609080854f3a4402c8143200e04e47d581b32112037c846817508560a5c7f3806d09320a7493b82cd05110a7684784091d2249cc9368d2300ce3ce400487230e7220b449382e925e90a5e8478e910a7e0724843829724da348c79c87230e72065494242978042020c8f882cd019612d4055417582723eac0a1900721123a4484684990812037c27980831aaa420c219803f27620f346a685d90e2249b494883eb1e720a5c7f3819502ea14fca46872713450a5e41784ed0366016406f806d01ee1be418f8579104e1fdc3be8f8906710a3e041846308da268c79c4289a5ea1ce211ec143200d086e84481e38a72142474893b10e1e1e749339087095a1aac5c3854083b7120c23b8f39019a421a0bbd3b108ca0f3c86e871082cb020c25184ca820f129c26540ef955a3f9a066c2231a4502be74880db1aae35640578335076a4204629906b0e4629ec2cc8dc4815f013c0418c55090e489453d40ab8c9a4242046c13d1f55022e24d90911f7e4232041d08d03b6020c84480cd015e401c0b280ab21063a448ed803f0e1e1c4438a80ad25221d540838fe7011632e44c881dd1e721514072919b20e214241cc8163210203dc077408b811a3ce40579007020e3f9c0c08f7f03b603f404588ee820f02ac8418083015e3a448ed870f0f3a022c0ed90890166041c0bb921d05bd02360559083010602bc74891db0e1e1e74045900703b64224059818304363f9c843810702ee1424933408b81163f9c0bf80ab2106076c057900702ca020c84480cd1d22476c01f8d110e1e1c544c88f39015a1d5407281dd20e215141cc919b2102142473a816301ee3eaa045c17f0156420c0ed80af200e059434686830d1e020c84480cd016a355c748805923b634449368f3901ca0f94045808d20e20a247b3906b210e125c16740ab81563a420b2c1b503664204077ce751f5502ae05790070106422405981651f5606cc055908b0a8e03bc842841f05aa1c5438b87550f1e4c540f19087054e086e0c3828e83c7020c844849705dd03be275882e815702bc80381651f5606cc02c81db01064224066841d210a126407780e5009e41c411e926d059e41ac10d81e300e201b48438fe7020e02aa0f1c1db015e401c20e908501de0394838805902ca3eac0d9808321121264066804f047a49b4167906b03c60d54840423d83b629ec16a82112475078e0579007083a421407780e520e2020c844849902ca3eac0d98059073239743a783b303c505960ed80b3020604ca057c297210602bc05b80b51e4641c40598d7b1e723a440419089047a118c0b24297815e02dc05a8f2320e202cc6bd8f391d22076c341868f010642240668d571ab211b414b8fe71a2220a40c28293053a3dfc81680fd00a22b0c64883cb0b0e399214bc0b3016a02dc6bd8f390106422423680af1e4641c4748829710510b7e28482f2852f076c34686830d1e02d46ab8293052e0b7a179d267210d0b7e144906a85ab3a4469182a79e72039439141db83b63ce4041908901ca41c4179808321120a9c842849903b63ce41a3908b1d22038c80380e520e2423416a8f3d0006090c9449080848701640da8e5d04850b56041908903b63ce41a3908b01c6401c2a380e520e2423406687150eaa4a242db9080854f0a9c84181db1e72020c16f9088854f0d1c8458e9103b63ce40719007010642242a380e520e242341f683e523b61c5c3c7865123be424484383e1198a16f421c41db854e02bc05b908d016a076c8038f2320e23a4416a8828847b20a4149829d052e40b48358055047a16641ca42c9892e421a153c4630879076e7488039068e422c84680832112151c79e87110e2a1c5c94887550f1e2ae47f382c921060a9c231846703b50a9e0419089019a02cc83b808509763dfc24b82a685933a441a3908b00723cf438b878f0e224a4404190890a8e4234059846d1972477c83b82c8851f0a3c7bf43e7830614245738fe6868f0f9c1a39085211a02dc077871b200d10f6041908908da420c846816588ce266484340ef9e723a4401c80832112126427980cd03a60c74077871d0e821d4c3da87c305f2348c38783eb2106059425d8ab908c6119c1fecfe703b73f1c843416580d6020c844849900be03346aa8545233614241fe846708de421c28d8fe7030606c40ed81650f620de48b743fd819a02cc83b80851c320b221f5cd230e221e8438787a7007211b46998dcb20ee22e430d873e87cf0d1c0728e9120e20f94841826b0856423a1f2c0e520e23a440419089210a126406680b7016a35342d286510c7e42421a3c0832112109484783471e7203941bbc65920e10d1e05b8425211e1074041908906ee41c474883470c9a42442b0908301064224236908d019a355c6ac83e507ce421c24b84bb076715145944377810642242128376872b020c84483778cb2423a1adc1351f550d1e3e1831da4da348a179c6512121021e0438f3885df020c84480cd0976119c2328f3921060b7e07290710cb20b6e20f908e85ab0a4c14e8297205a36c483542c99efe0a9e1479086810703340738f391d2200e40418066851f05fc0c18fe701f6) (ReplayFast.packedGroup 6 0x4e409784bb1e72421c2318d23080e1c5421b87550fb6166482984ff09d642347d59201026a3f9c55c9006848712641ed908703de1f0c748812f8002151406d8139025e12ea0f7c27b2116010c000854524e649b426684eb211a3eac74881351a46401c1218f38810b12b422c8f9b08c63ce406a84ba80533a44014841b211100a60428f39005200040f5846308ce421c03c84ab0aba07bc848864d05b507be25b8083083e423c32c907105d2032c0f792f683d7348c38b878f0e2a1d543889291019e010c00085450976126c24b908d2122421c90e8079051a3f9c8388ab90116401a042c043199e422474880db02721f0c9369067205a4a140f54029808600042a2808301f203ec7d58fe700b601b40db80291e72268c6678085211104e60218ccf2112020c4d180010a8a036c09c408588fa421c24b841f1d22423c06d81390f7e1ec416682890c5100a607c8fab01f63f9c0db806d00b600a40418d571ab2107c20d8e91211e42240678d23010a1c3c0c19007211a070c25885c7019642441668cfa84f7140c00041dd808600042a2828f27623354425419b8a12467a021c27b2106010c79c819b200e06547f381b1000205fc2a28e91007e035c4a781dc84f7010c79c819b200e06547f381b102fe000413d8e910a8a035c0ee875324da0a1c833902c850f120c6ab8d59057e423213dc0431e72066c80381951fce06c4036817f0002151484480df03ba1d4c3ab926d0f1e09ec842805f093232a4748906702720bec816831120e109ee74880431e72066c80381951fce06c4000854502fe422406f81dd0eae1e3c3a9926d20ce40b409c831103d7107c391413988c611f416484ba808700040bf85450086420c74881eb200e04e48448199854e423209cc1391fce07ac8038e91000201d4067817f0a8a020c69187110e2a4a443aa81dd036a423484084a703323384123d06b153e41c209cc1eb200e3a44000854502722ae211ec553211907ae021908302fe00040c781eb03f63f9c1ad823d0ab2423211ece91019e01640359089010a423c11e81650932107c842423d9d221c3c6914165836e02b43d88161059a0e041a1838b210102160db803902ea348c23184670e1e421c0568fcf0a123bac05540438086033c74840438002010c84580851f5605fc2a28e911a2242242af9007184a04e618e8752810b04e4021c0431f56021474880ef9fce00042a28d230e2a1d5455c8135200d021613d804389e64234000804502fe151402180850e3e1d54612804b83ea401a021c12708da42242ac81508003000407790830096010c0bf816508c611ec79c8045037b3a440bacd23019e34220b2c00102ca012a0a1d11d22f5010e02580010106010c23d89a280873a4479c80010096128c02180010096128c04184cb08c620a41498c5e80873ce469187112522020c81684cb08c620a402182930e1241c49c68d388097050c02581398272422a025c14300960734846404b8096000407784f3086a12944d2404b82863a440779083210e0f3c0008423210a12740258f391a4611a4387879d211a112425381cd1a51012e84380010846421424e80ef2106020c0a18e91007e016403880730096066c0ca90071fce035c79e81b10e1e42343d884a7039a0b34065404b80964e440a1d08701de420c00080831f56050c21684232116421474884eb007e05d406684cd1e721eb43d789a30b821c5c2318aad1e7a3bcc7f390070a1206f412341439f56421c0a182872115050e0008421210a1274748908f00b601c40779083211a050c0bf823d052f129c01f90850042016c04180d703663f149a28d4d0e1e249c05687b11cae0b3484080cb06f207240b08fe6828700042109085093a423c03881db0e1e1e9c7b685a5124e395c8408143200e39746a09070850f0004279908d094e086e355815083b73a4469187230e724a1479c417581de420c01f817f078e3ce40cd8195200e3f9c32d8f3c81df0004213841b21163a4484281751f5613ac0ed9087019a133479c87ad199e17040ca80ee83b73a44842908b1f5613ac0ed816482eb000409a842700232e3c84640018436420c8448297026a3eac0008499092e4214843841f00f2423c04583768003423414b817521160004275908509621aaa000c2970436420c0298011210a00040db8fe7031e4dd2097c4671e71004684681c30436420c029908901060f6420f84b1211e3a4401080db01960b348178fe701f6063c69e9373050e00d2000c1752116422400080110e1e465474840118f4e08c42058011025d090e06f808300e652344d1846308fa421c038849709761f0c3e0926d1bfe3cf48338009205a112c94282b111ae41c4660824321010a5e0ba829702a10a9e06f80391a461c4438a92910eaa021492c8ab908c60ff214bc0f91032423210dd08d043605d684484f3028604e48038e911f5605d4842841d084a420c84793b10e1e1e7484682a71fce0a5c1bb42a7896214fc0e48df1210d0a5e9d887110f421c3c1188021007e42140d9805901be020c6ab8d551ab201b407b8aad052e1ec4846849b092e42448438cc10b8e0f848408333054e1be4101803500a2048c816828f265d0a9e1e883d30fb10a5e01f8083059a0a5c840908d0962406214bc08306fa0b647e2817f03063ce4156948c82eb050c80381391f56))) (q (ReplayFast.packedGroup 6 0x28c846808b00f2020c16680cb039e420416c82d320e20ab461b828a814700047bf8041200e02347f38181036203d4036908d0116021c23d908908fe118c014908300f2020c6aa8f2b034e0dac04d82cd0196073c84082e105b21cac848409b89320f3402f80df008e1ec493b92290e5a1e7c939811907ee173411287fc811b022c84681c90a36150a045c4ad2119021e02090070052420c043908901be022c24a84ab095e42148488e910c623532045d08d0082401c0008f7f011642142ae8f670a123f9c3e98e9081173a440439089093200a484183cd00be4234020900701be00047bf8047087635549d88d4d0e1e1e9c0568dcb0116151429f8fe700da03d40d881811092058c3db86f52282134c18b85792381022e04390890052420c9d887150eaa126402f908d0082401c06f807900023dfc04180f901960b340458fe70a3631b2045c06d03620604905408783d6007a020c01f0106010479c8087094611ec11e40878106021c38c908c810f01e400f9089010e42142558425027a3eac01490831d224ec493680c521123a4406d80590106023484081bb0136022c69c8e5b20d5026e847837721110236847908905ea02aa043c01f011a126400f802921063a449d8926d01b60164041908d0aaa14fc38c8fe7059a01b40db9276808300040148f7f00823f9c0c28e912106011c0ba846304850106043801e8053007c0008f7f00523ce40208013030e06148038fe7010f057c8464041848e007a014c029003e10ac2139089211e12bc055402988fa50ca00fd08d00023dfc0208f392116007c231847b08fa42248418e9127621c443d08249210a00a40f1401f810e007c8b140879332420c25680011efe021c7f380f500823ce48458083013605fc650872d015a31b4284816301460e8c74840d18ab2132a043d08d01a205fc04340d181a2422484580411e724234256851b1f36420c0008f7f01aa3eac0798ca10e5a1e9c27789af210903568468101103103460208f39211a146c3944041a11600047bf808300f6010406a900701a2061c009908d01ba3f9c28d81c90a7a3f8484184df01de3eac90885450a7d03be28d83af03de33d41b58d4f20dd037606a9007211a00047bf81870026422c07a81b1025e073406e87311942077484187510a7a48d446240dd8ea6037206ad08b00f200047bf8e91019e348c06a8fe7030a2ec411880130272420a06ad08d0a3645cc009817f211a021e28d921d00624622042c22300cd004e0008f7f002603cc7d580f501dd004e14380011efe01040098e9102ea211c2318293010a03541208599086d02160008f7f00820214748808702e90356149807b010629ec9378708810b42240008f7f0082421c23381bc802742240008f7f00823a44009908708ce05d2009ce9109e60a1c84480d500023dfc020807b002605d43878711015a483c08d8199200e12e4846800101aa01ec20e908500261c5c3c7849907b601e42aa80850a7e09ea0ccd08900023dfc020817508de0a1c1f68199211a151429f944d07ae3f9a143d08921063444748427b8a1208c47f3424788ee07aa118c0011efe061407a870f0e2202b4948823102c5090e0008f7f1fce061474880cf0106420c6888bb12112422c251823d8abe132a118c0011efe061404181b9211a4204256899d1d82091a0f7d3cf134e33d20f5c4a3010608f426541dd80023dfc0c0908b03ba3a4206ec0831fc2128c0008f7f0e821edc06e90711a720b9c62b40dd80023dfc07a81b10e82058c28480831fc2037484881eb233e42120f5c1b100da017c250821681bb0ba417a907101ba42020eec0011efe06c4659908901ae2ec4841853d0a121f4a09cc5090a7904be0e9800109e6053206ec0dd0e05014e02990891d22036c0008f7f0076107c033908f0e2a1d5409781358042020c32c864d20e20b14848412f8a8a423407cc0011efe07340e181c91f56401c7f381811849021e231940480a7140c0144045a836414a021d3b119aa477a014d0832112151474893b10e2e10e43c791df210e0f842558e310b7a424424d845b109500060218029210601147d580f9000242241478e9103d6014a000c001008a3eac07c80871d21000604180430002130c4d18f390e2a1d540228fab0a8a04d48038ab901df48dc7f34045808a421402180010a8a020c07780fb1fce04bc844842303b61c543aa908d098615644d1900715723ce2097ce9101de011484280292106355c6ac81dd0936171c84840ef824e03bc13d815081df00a48418043000242342ac9089051e3a440f589111e71021e0218d2300a723bc79c4045808a000402984c32111011601490830086020c4d18f39010e421c23480451f563a441e38d230e1e1e7409a908d1c32401c0e683e6808b021c843849d0106010c4d18f390052420c2348045079a09ec84580010a8a13ac66987a90f5a1e843ed83f70bce13fa043c0830086268c79c8053211209ec84580010a8a021c7d584eb211a156480380ef22863f9a077cea51571021e0218e91211a0ebc07740538052420c24c81dd1d2100a613d808721123a440218ccf1e7200a484280532116348c3878231024a03e407d8fab1fce13ac5564087805242140218083025e1f0c93681ef210e021c23e89a2825f00a4842824304f6422c24c84b700a600042a28e9101b6) (q (ReplayFast.packedGroup 6 0x3b0c58641bd95fa028c2678a7f09e606c408693ca8363141c19f8d2d161e092c53f800126ba095454983bf019207cc35589d91f22069608a80a2833f0c0c340408f8bde023a0cec6c524061e6c25b83a103a639ca0cdc52f1a05066667e89b50ba9063672891f30585061e08a82a882ef44442ce416f8d32311a0b2d0d520b2099475f415f9e763aca0a4c927119d019612d8064827b513c4b685b082732884697413587123bea097cc011822228461e411b8506024a08cc62f0a66189c0e241078d3e41d207cc36705060e1c1b040f58c461b0434f8109004e41f400740ef8496000206ec00f1ade185c1b680ef01ba14cc04b81f3035a45140868833217a1f2488b40dd8c2e0374077d12f15e9037676b860f0c2e3e8206ac4d1031903462998371012e05bc4a240cd9d023932057cebf04be4352053d3a51d7d028e5538315014e2e7c05180bf173902b620e8922814f02b490980a6815b02b45ce80a38146293431280a71742183c553869b0fe6209440391bb192a4d8c5cf821f1cc102b6597837f165e200455340ab8c1e2082053c0a71fbe2e8a053c60f1741028e553809b8c365082042c62d06063ed200ac08d0bce023404d801506823aa411d830b207a228c1d093950f29005604285f7002a3aa4046830b0682169411d903d1d4e00f479e825b0e1e00043d385bf0b8a435486580a31f010216754809b06160212051c4f7149d0056754809b061600542fb80858682434a00ac5a501463aa404d808d06160d0486786a7106637442818f79149e5204307861b0452286c45688af14ae0214a0b8221099e0ca4088882707a60052051cea9011a026c11d830b207a41248238147085610942168fff1d064104821904501be52042359384813717b4046c30b147608ec51083412079021e2f48a08810b29cc52b84fb0107494c617404b8c1e186c5354047988a01166a4804384ca36ea020cead1d31004e64a8b4a802302d417485dc8003423400890070002420c021841b2112107c84781c302690006020908b00023dfc748803b008600448038013210e355c6ac84df02ee42242528423211e09a481680450e22348c0ed8f390e4606741de8311034a491a022c0011efe010484584df1d22004c84383cf008600ec0bb90890846423c134902d0022401c04187a1241e0fd423184691e72506c0bf8191010e3282020ce910086004c8438421084a1074844908f2106036c23283cf0081010e74880011efe00ec023804502fe010c0099087210a0f5402f8011200e01c46ab8d59019a13340538f390f5e483c0c887171fce349c07a80d90df204648388221077a40b402688b4808f42240518013210e010c84284cd0f5e1c5c046404580864214009908700023dfc02290891d2200ec06d8084808b010c0089007008e004c843908507aa00047bf80831d2204f401d908b019a3ce426680a7199e1eb43d090830fb6092426f8463008a13f2021c011200e011c0df908d01560344842809b2116011c008900700963a440008f7f007606fc2748013210e0f5424e805f00e2355406d804300ce13d438787110f4e483c7b6813301e21bd408f857906321c04413876f0efa0cf2055d085211a012c00890070026421c24e85450ab2422474880438022401c009908700023dfc01d80db0086019c84187170f1e12ec231846715aa3ce204dc011200e04f4023404b809600448038047037e004c7a19237013614b4292409b8a724232025c0110095013e1ac8f10808f3eac8428013210e00047bf8e910076011c04d84cc808f011c748804f1f564214275908d211600448038555038600047bf803b0026421c84283d5093a02ac84480db00ce1c3c3d3879d1eda3864056844a8157421400890070026421c8b980ab0a12120c70c8f39063a1ed2023c0011efe3a447d58013210e421424e8011200e420c023908d09d6070c8458555015e03462e49088815f004480381c30026421c24e93b101b61c3c6a6879d1c12499c056c62d0a12284c84840ab8022401c2aa8083020d013e7d58011200e020c231804f2112423425380d0808f011c669809b8f5a1ebc2e0871711823dc2027c4630026421c008900708ce119479c9083009e2b54565817f033e3f9c04d80a381b63a4204dc0011efe03cc0099087210a127402f8011200e01c484681c31d2200ec03380af02ca1c3a046c0011efe349c748408b84220c9a00fc7a50e69004600f81d30021021e07a8fe680a7081413e401fa11a007c029801f2106004c84385450aa642240218e90803f004c843801f210a0f5424e805f00e200047bf8083084e10ac8448e91211e037c01d806700420a7438787410f4e10344938cc1210206d472e8e5b20d6005c0e481cd1fce3eac0c087b70f223f12029c013210e007c842849d00be01c40008f7f0106420c02984a7085a3a4484780d71a9a4d1401089270e1e09fc3d882cd019607240e68fe71f56060414b4053a106004c84390891d224ec4387879d23f6499a00fc1d3003d01062f48e64803f108402984b1003d00a681a8538803f00040a481cd0a81004e0438f390082401c0008f7f030e004c0149083008e007c0f584630379021e8468087210a010480380011efe26bc7f38e9103361f4a043c041200e021c23d908908c600047bf8029210635540468fe700da03d40d881810136) (ReplayFast.packedGroup 6 0x1aec086805b00c605348bc85f5159e2aac08b84cf0bb204148b086b3052a030c54e820b143905360a6869b022e016c3778063034a06640518b6303ba27b425c861902de473457b928d03a622c20ccc115034a053434d811700b6018c0ee819913d212e430c8a96834b0434896414d80b61bbc03181dd029a066429781ff047906660d28a02829b04340ee811700b6018c0a68115099e13d4061862f14150536031805b0dde45e462585f51749045e02d8063171a018c02d8ab7022a07744fa405b822e016c37786bb0d0645e4031817f01de305412b8a9326ae094c9ae81111df600741df836d18ca053431b90f523ee0e14512414d820a3a141f783851e95045e02d86ef00c645e408b80ef182a095c549825326ba044400e83bf06da31944e189ef0c6e337a08bc6ef00c60dbc077811195264d741e0405b80b6018c0ff82410cea092c0f1405b8dde016c08891790bea1ffc55a4111822a016c37791790bb2044408b84dd0c62185c0cc4117862a22aa088c6ef22f217d40ee89f28187030c372405b899e0434318805b015a13d482780c38602216c09387f11bda053202dc6ef22f2018c08a8111022e077418a85d90dde016c1258b2d265a00044e3837526ba259a02dc631099e1a6427a904f08be262c18088550972016c4138571018617d4441420b841602b2160d12d015907761b781dd03e6440a158c2b1088e3f7a15fcb6509010ac6153912f001d0a9e4ca8e8083ab0bfc1818a38838b0994826417d862a472c1bf903904b21dfa0b7c15d0c323a340ae84630c3212e40e286350c6615140b782a70a724a6428482b103ae07540be8281070a37a20bec4ad0962388c706807100be0f540be42b182ba12e42a687eb055b452473342a782ba118c30c84b9038a18d431986310a8a05bc71a82a71a3615342c487ed094a128c9758e151c5646441ea92971ed90a9e2a281d703aa0a9c25284a31c2a38ac1ea80711ec10a9e265929501ce36d461f8c7900b2348c9368f72838b15143728c47235a216442d87070fe219842a681c504d630fa0e2c17f25322ca471f84b50a82072467681810306328c4d18c7082df18bc623816f2532162c71f416f9c9e457471a415d82de0a9c0e2816f055a185c5e9857b02ba3ddc3248c8e855b46cc74641c5838a0aa634b8617188e18bc6258104838b05bc0e28271053a0a9c5d3857b099e26c45ab89ab1ade41a408242a78c1e18bc8d98c46853b2fb465d8dd1216505be0e2862307fe4f4c14e85f50c763edc345816f0552413c42a885b0f0a1f243f882a7055a20fc4228b34855b18c429585450c1e519c158917e855314ac2fa8fb70ade1a2c9e9863b07fe188c2a282a90dca2154156860f12f61fcc158c43b1c9e2b6401442ad975626c441f8b5885534f4c3178b650d3226c49da89ab14ea3a320b7c1c527a60aa41a58bd7172e183c317816e8553151429c81c527a618ec318904f1c9e215442d914910861e143e492eb0fe2183c8c882a717310a760e293d304e201fc827885510b61e143e487f1054e4f4c138807f209e215c4048c95175d07160e282ad05520a74733885518ea484c5bd429d86860a7456d86e8853b215442e8c750f36359459141c5855a0aa414e8b63038a26c4592429d855a0ac42c383850dd221743cd829d1aca2c7a156c271055a0aa403f8b67056313d415888551ccd0ac63e4946111aa183471e42ad84e22dfc58186971d1909c613884c68553413c42a885710b61e143e488350fe230bc1538b670ffe413c42a87850f92216c3f882a710ba1e6c1a1829d163e2d841bd81d90bea15341cf838d0cae19646fa87f2854f13d426784e31fd6152a14ec1c516c10a5e3508da2851f13d422f428d8d2a464a042c60f0bc60212145c3850dcd04b63688f2d025905d601c8174826b197c09a42898d821c82143c4db0aad09fe02e888084fb4d5c16040fd81fa4d3213dc57d1fb106de0db8fce84e313e44aa4249a5463cfa123c5e3089d090e30d8dfc84831bb411ec50504632e3c2b34225867e14142e141dd867e0772012c6c70049088e1b591b921d652120f5c315220251ca0cec3030339078e5498000815b04140568995159902b60f18223158e18940f586ef04620894350921b015a1ada112cac90c5a08c41118ac703c6034c12585e304a60892118c2230bea2b1a114c24b044b18ec85a42238bce2b340f592130ffe2b220f5c1eb151903563e492eb01a908861818a430209078e1108acd03d62a3411186a103c6176431041e3a2c2286417f81050c2a078a111cac90bc645840828a19192a202440f8c1c83d745840f54221943217b4082861512c108461fd88d283df191466e846511b507ae05181050c1e518452341e38cba2074a3080a283bb1bbc96541b194fe070c0d88b0d03ba2c4c0e2c5f5107d070e0e28b0d03c6070c58941c595c60c0c53f81dd162607140bc8b0e8363179c0d88b12837b077453f41b194fe08bc0de81c30be606c4587810d1909078e53f85eb20f5076e117830304e21fec3ac41c383b6070a0eec6a503ba2c3c7e988330f921dc47218a290c4a234c0518afd15e610020eecee5162506f60de81c283b72c4431781c5161a2b8c58885b5157907162f781bc83872c3c53f81bf862a02fa0dec6a1037e06f491041bf95c624dc28386a10d6e1b4453f88012396))))) (q (q (q (ReplayFast.packedGroup 6 0x25600b807100de02543f1880b22be222204ac00b002e21f40368071253621ea006c00b002e016c006886f012a21f2006c00b00da01c40068d990e8a1f7428888d112ae047e08a8772801b002c02d806d00e201ac46189210a221f9c3a6800c80d31a5c5fd401f8d2e4aca006cdf91239002e006801f00e201bc8af88170f1a002c02d8308803f016c006801700da01ac0378889121e24c48c5878b0e962044082400d814a005c0bd836903520784034800b133614a40c493ea801701c403781a08007183c006800b000601b4038806b00de11cc6de920726f6062c1fc801f023d01a60f8860f05b601a443841f19112252c6cc8d7d230101a6038806f1b321d243a6880b00d107860d4836900b624c448c805b002e184c052817b00e218bc16d89250dda14a446e89290ae625ea0d4c05b00e201bc0d489310c1e457c4059207118506a6052852b002e05ec1b4862727d6005c038806f035225948af41a99112266c0cbc1d91b321d143a6874b22921fd43cc86e510d215320c9c60f1e65005e00b80a580b626ec465880b10b2336c49a404f8d323ba200bc05b002e013a04ac37f00da01c49768510809f013c013806d012a23c496892fb1ccd025602780a5012a0b7a052c06d00de0bca04ac37b00da01bc1a687890e8601ac12140698c16199c362404f852201ac038804f00d23d72027c04f00d60a4403780691e8d013e0278197032601a4148806d00d63c72034c1970a71013e0cb8291009e029404a84c500d102560b481e71fe101a6148806d00d63c74027806906b2163445b4069a2b20a440cb804f014a0424299827900d221e44a28095047d01a6027806902da024a052c06900e201ac0378f451cf20a0c0b48276809f0294038806b052201bc7a282851cf2013c7aa819705120dfc49240a5832e0a44036806b1b5a3c740cb80a503c1065e148837100d201b4035806f0a5a065c0b8891f1cf206a47878285050607e428f81f10246115c8cb41f98a5a0dc40b881a908a607c20cbc197021246cc0cb810903f201b403789a9121e24cc08241f980e201bc6f341978a5a0a441b8806d00d601bc177831103f23c3c71c8f15032e0bea0fcc2ef03f20c46036806f1282070c051861923161a64657430991e23d94461428980e20a2449e898f12950a460f0809705210bee1bd88f485df01b4037891911e2186454a88c285230a4448c82db12610a46038806f052206844a54291a3024ebc3dc40a5814a0a26038806b1c4e0b6c3dc87dd12f107e60528171032d0786038806f124a266c0d0d15f10162164466419780da01c4035806f1c4e1ee494e82db121e462c49840a580da01c403789191296457c4c78817127a1e340b8918b11e9005e00b80a506e20bba0c9d3dd27de4782052c07100d601bc36186c10dfa0294630828918dd029637e8d470d821b0c04b8193009e0a4405280c918d9064e37e807100de362c6458d90802f1bb4038806b00de005c37e92d518c2362c969920d191635ca00bc18910e6136c28085310dda296c00b81930ace06840cb81c92462052a0d0c5310dda14042b3836b09b607840d091f5003620640a541e18f0601b4035806f1e1e39e460c81e11e1a3c842d785a91e2e108c78f419394b61bb434e806d00d6156443081931e39005e52d836b0f0614c4376869d00da01ac0378e730ac63c040fc886103263c3c73c801718323c8478685af1c623c5a179c997112d0b7e1a788f085b31a64035806f0486186c8ab405b85be0b64282805a85134fbc144417b82f61bf2177c18914b50b6617782d9111d0bbe4dd82ef06ea01c4037939c85df23b416f853100de0bbc48a86c305e6041c4d685e9045e1fe44dd42f385de245416f8fd505f201b4038806b00de22ec11382a10b761d9c33783130fba4efc28a899285df3d943c4880b00de01c48af89ba85bf01b4038806b05be0bbc170899312d2360c3f087e723761f2c3a688ed1bf2223c72188bb05e604346e0897e85e70b7c17782e103e601c4036899312d2360c3f187bb00d640a4713895085df0b844d042df85be0b86283805a85bf01c403788ed13760b7c48a8f65128e1e2216fc9bb05b2223c1b789a1004e05c4036807100d601bc31782db273a25441ba809712560d845b58f2085b701c4035806f1c4e3e0c8af42d991da25a4036806b118e183c4dd42d5a6520b2a169c3311dad0b2601a8f312619019603280a6858b456401342c199764b0c0849426852b325c64c86e28517289c699405b867e016a120c20d1dfd08f676e90a704be438a105cc750eb1078e12a80c90a190776728935d058506962588cc50be621020ccc05d1f0d059e12b926b15263df20a6c38503c9045e117861d07e20c22088c62f0515030e549816680b7016c06180bfa09e215c4048c950209018e1b683c105563bea02dc0c300b61bbc8bc80630bea0c541258b2d000204441b68551017e29c2061c6ef22f217d408b8c4b0185045e061811700b6018c3e88bdc822f018c3779179022e186430b814d0bea2dea0a6c1ff0a5e090208bc0c300b64e0a061c0c300c62aaa061c063156e016c03186ef018602b427a8dc112ea1f241ba83850fda2a042a583671b29030e37781ff047a018c37791790bb219d47b7852f06ea0be45c091610dd5016e02d810d00c605345558117018613d416040c38dde) (q (ReplayFast.packedGroup 6 0x33cc25889af0051021e04683970db21a7c33b86730cf61b6c367869d0dae32ec0ba8183060a0344065830d010e06bc0f69135225e140c2b392cd039a3ac40a585cf021a4b5c1578ae502fe08248be92dd14b9082669093cd188a3524024899081a31a7c34e84170699021e046817503060c1418683450d3e1a74777917d061a060c18280cb197619dc339867b0db619042e782091ca22ed452e83170d5e4b740ab810d1142021c349869d0d3e32ec8be86c50f1a3bbc36d80d102d60d54221853b28a90d1606586770ce619042e78e55068a073c72543458d3a19ec36d8df71ca22ed46c98351068a33cc0e48e4a86a318bc58e430d8d3e1a741a641838d3e19dc339869d271a2fc4186833d002242820bac69f0d3a02cc05b80e901da0394183834714420cf469f8c1119f23164850841502ea50141aa84671a7505d662c8d230e224a4436b8463091605d483b817f0306322466b80fb11c1023634f869d0dae45541a780ed01ca13241a8940507c2118c24583ed083a02341ac8293188a20a463e43598d3a1a7c0468cbb22fa3bbc1498187227617a474a43518db21a7c34e86d7091e2c0c36c86d7091e1a7434f808d05260d448be8eef06aa0d6461c8e2518e611a40c3884686b31a7c34e84b90bd22f821aac69f0d3a3dea1a8cc451c7638bc7358c7c869f455497b869f0cee19cc34e80cb00220d36850833886971a7c34e814315ea25dc43b42498492414a1a3c69f25e23f4411d41398d3e1a7411d8138867f4bdc34e83410d3e08ec69788a30b1a0dfc6e1424f8cee19cc1278724867b1a7c34e90aa86731a7431d8ccd1ca90cd634f91e8865f18bc5f440b18d3e08ec058432d86f60f7a194c115064f0dfc18a832d063f21443b7431da326201c64a41898d86062401341ef8ae607ba18cd1d523a64712189d3ed14090c262f684fb283e403a17ec61b0c1e28aa119ced71866181a113cbc90c0a50e2025c04b09f64d1a0f5ced70c1e089c528415b8bda35bc4b040899ff23b5a038c08900e103d61b48fe920da3e5c813406980d207ac5b64069956e01a45e08309021227d45c6811502b608cc07a415b80d22f04184810913ea2e3408a82fd167e056c3b98bba82b7056c37682b100fd056e0348bc1061204244fa8b8d022a0bf459f869f02b62eec2978d0316024b8c3b88793235d056e0348bc1061204244fa941f00fe17d42d98fb680d30bf459f8ab7061201a45dd81eb16da189c2f3852f00fe1a743768e0b1602056c4fa83f3003d07ae30c82fd167e2adc0f5800d171907ae1bf83150f361de4385839b22024d8a034c2fd167e0dfc55b831316da01a430e885f0e1607aa189c2fd167e2adc18988cd178d0c4e17e8b3f0612215442e87710f363f94a3c89f4862317d449d42fd85c20bf2184cbc706122adc34d8fa714b10c2618a8ab685fb01fc17e85e717810bf603f8ab711ce296417e8bbb0bda009444e8b6c85fb2adc03f8b8d09f60bf45e088e714b24514a0f883b13ea1fc4084847116d90bf62f3807e8467183c5e341f9846607e217dc5ef0d4224ea179c2fb05e61b9442b880905fa2ccc9e98b1f0c323a3c62342fd992a2cd217dc62f16690bce5988c4b150d0bbe1ba8e5e81eb471c3378c50808303d402041998c1e0fba012c52f004a041a001c0030331085e001821685db000c7c442df8006488a16dc0030dfd0b6600186f48543000c3d84291896a0a02147c0ad0a3206c208bc3f1045e187408b866d0cde164c9b2913280b7186434d84b900b507769ab81dc85130b842fb42798c5e479209ec24b027909de312802515f109365bc828084870fb414741f98c3e16420f8d0c9059507865ca89fb022a44f20d4cbcf13fe507c5cc41a1938a430c08a8a4a832f2f542f4886d17b5064e1628b9283170bfc1818a3083130dac52d417b8c36076478440f581ea097c13590ac81eb3d2487440a5818a04ca04ac3e107d2175a038ce9d1daa16bc771406f85da01dc4ce902480db31ec0b9406ba22616ac87e405b8d5e51bc66e881d009f099c3304017821a0342006c6990d89002e9548807100a203c42c922c8007000c7e98833001a000c2f389a9001620cc00681051066013c3a3806d00d6186400b88111111013e41a90570005005e084894a801b183c4e98002801701b400185e710664bac3c2874700e201ac00588af001a05cc449889f1eca37e46c1889710ce03d4452400d90661dc410f93631125002e30d88330ed23842001c00b00b6230c001889b00d60cba005c003001a224c0058003001a005c0cb88a8802f029437685050606003400180a5239605e41178783011e22ba006c0a5001a087c113822b00e2182446c8e610f0633a4082400d85fa01ac03782a10e861e5c1a8400b8006005c02d886710de0b6443a4003801a000c04a800b0146260c036807100d6360c3f3874d1bf202b2001c00b00da01c4037804f102a1f944bc80030326002c038806f26f6261a001c00b012a0294376804f102a1f944bc87bd102e1e343a6880b002e05ec02d806d00de0624490918b000623fc49e83690f890626005804f102a1f944bc87e900da01c428986690c1e210a027c00b00e201bc027915f12f1013e038806f0fba013c8af824d1351013e3f3878d0fba0294376801702f6016c036806f119624c48c5890f06d21f144a5804f12c5) (ReplayFast.packedGroup 6 0x348203bc0f300ee3342031c00300c6027c6dd80b100061a7c36d86d701af083472880d1a06608ea05ac0b11b7502ce96b80b184be35c204fc69f0d3a10b42fb809f0d3e08ec01480030db61b5c05880b3041a394481940b3824e052c33b86730d3a175c25483411e2607b42a088911c8a241465340b18d3e4d6411d92f100061b6433b86730db61b3c34e86d725ae35849a681410bae0b5410788b70952039c265919919824fc204fc69f0052000c04f92d7026e32dc12f8cbc813f1a7434f80290476000c36d86cf0dae027c6418c93068204ec1e2825f031a323204fc029085a01dc6658cc30296044c44c84a7011b156435540778d3e4d6409d80030db61b3c34e83411d160f12031c69f0d3a30c46158c45079a10b49ac85f7187a169402b8c051032310202bc69f26b208ec00186db0dae13ac089840f18021eb46b0934d0b820b545568195181100a60148dc700570154001869f0db61b5c11d90b11aa6101c24182d48053000c34f869d1b3a308c0148dd90bee108c2d28dc90056097c000402b8006367406c8c6b1dea376a014c00304d6367200ccf0b1441005601f803d1a69000e001801900ee00ac0398fb12575000e0148003048a02d400a85d905f21a7c34e82551ca24c1c48085a500ae32ec031808d013e2abc55d81050286133c14d820b04de31d43ea881d0cba199424d80db1a9a426a04fc2f90cf61a741178d2f04da352c1d287591df61dc46198350811b015c01480150bb20be436c9135096e1a7434f8cbb0d26480a031c69d0d3e00a40018057197600542ec86d917da018c8eb913480c71a7c36b869d17da2b4c18a8ba90db605ac5f0809b02ae29cc50482af012e2dfc25c943480af000c983808d1fbd000e001801500521a7c1444003800600a400a80570db21a7c36d86cf0dae027c03180e5060e1c1421584931e1604e2031c09f00ae000c05a80630db6005436783c3005216940588d13092a105c382842b1a0a308c6e38dcf1b92037c6a640b18db61b3c1e186770ce605448a982911ba9027e02b86db002a1b3c00183c300521a7c33b86730d3a03b4216937717ea0542001c029016a005402b86d90d3e19dc33986cf0d3a000c28191350ace4b249bb4003802a0e9401480570d3e19ec36d869d0162000c211841f0b7a109404f8083028605ac30b86af0bce2bec77d8eb1066a351204fcc3d1c0638cc6f7805901b64ec493680d0800700a4058938d052606bc06380b3002a0e942d280570cee19cc2eb862b013e04d400184cb085a118c61e8e031a32384c41480d71a9a31dc24e89591c51000e218813f0006359c6f583371991000e0018c0d1a16343c06d850a800739bc0018cc31abe0cdc6f1400381be12640ba80031aba353460b4175984e35346ef40038932037c16e800305be1c3c3d785cd081a326c6154135885610a461e8d191c6635ac6f78e1300b2036c16e849905be0a843d7870f11f1027e01485d905f21a7c34e84f3010605ac09a809f086104d634e869f02d6050c17c84b70cc61fec40e40b1826a02c40ba86770ce6245a0bac6770ce604d405885d70c56005401485d905f21a7c34e8175178a2ea42678183096a32ec3758301066e35b20c1c69d0d3e2b4c7e8809b14e502c600a8029084a105c7e880b082eb19dc33985d70c5600a42ec82f90c2e20ac32e4135816a093c01485d905f21a7c33b86730d3a13cc04181350bae10c431583ed0b2a05ae57a8e94826b1a740a18015082e3f441a5809b14a502d600a805700521b6434f86770ce619ec34e80b5018a032417182e505d20c14144813522a64ddc6b791310162150404181431a2a037635781b080c71b6436785030461005603182e50d3a1a7c36d86d7002a2c1c15740d19a3238cc72481b505d9023634f80dd20a5018e031830f09922ca434e83411ba9018e17486730cee4bdc02b80290d3e1a742fb915306824ea202bc06325e60b9c33d86db0d3a0d046e1805706ba003c5754063876e308c0f983ab076e1b6434f867b0db61b3c36b808d1a5e2e2411d935900c64d34633829310ca0a54423818519c502360ff83b70052020c6e9842b084a10b46e38dc91b9e126406d825b1a9a30b400040838d3e1a740a18863045e2bd45e240298052020c04680ed01ca10dc21984f301a21a7c33b86730db61a7436b875b067e0abc2e990a081a30fb407280ed016e02cc34f869d060e0d1c7768a21067a304462c8d371a7e3bbc8508d230932169438787a7081a104426a91b4811b0234041802901a20cf4182816b061a1904a24416b81060cf4182802902d60954a2484b51c9505ae04180290cee19cc2e9833881a300a434f86770ce61a7485085d32892034425484b502d6351481587b282d709a462040d180521a7434f90a1289202340418183060a1902046c34f010700a4041800f0d3e44bc9a48fde81071a7c17c85e701061dac5ef408381060fb434f85e715ea10cc25b91a881071a7c2f38af5228a20cc3e4808d01a21a7c2f38af5228a20cc3e4808d0f0a19ec36d867901064c942738ab51766043408a89f305a205ac4ad935f15fd034634f85e717164054315944916c9023634f80a311aa2ee2043c18119e500a636c86db0d9e1b5c33c8087056217b46ec8e47028e140c20e8145027e34846228e0503a2334401f81b30eb60e5c4c881811c96))) (q (ReplayFast.packedGroup 6 0xfc02289d1154a010c01283090159011602280438bda010a022c03f005600942f689610c1e06a2021d053043e258430c89f1153100fe2f6803f0c360b8456891fe807f00fc50b89c514960c540ab912f008500fe2f6803e8087186c30c8a3e807f00fc19d81a0807f02b450b8aa509f652ca015c5e70bda2afc18a81e0805310dc21c875f0826101a00cc76f0ee245243c9864f0dcd005608c82a48007010c01485a500320054001869f0db61b5c015823b058e00fc0228c39182e308c60d805d00ee3114024804707da30e40708409093217342189273027e051c1678c0503663032024cc450d3e42c461593c1085622f44798c31187a30d423183d51eda015c9398c050f8604ec66c8c0c808b1b5c00186db0d3e08ec819801d058e42c49ac89f904d6097c6b38d710b4a01146ae93b10e1e1e9c2e68d5f0b7a19446ba40458d3e107c45e88f31abe358c04b91f9024a1ebc0228c8c807f010c36b80030db61a7c00c802b047640cc101801d058e42c49ac80290b4a00546d78c1f1af235446ce89f900ee36ec01f8da5156622f44798dab012e47e409287af1926011638b8d26807f1694001803f008a142c6d3404585ae1a7c11d829326b2000c34e85bd1b7e126c033870f0eba09fc98181af070604cc6d08341197a0e9c0d98d0080870054001869f008608ec107931f0526354c02a80451b5e307c63180491b490116021820f1aa6015434f823b05264c7c00c8015008a097c6b38c5d1aba01262368828808b0054021931f041e354c02a80370d3e08ec149802900321a7461c8c1717fa30ac03b8044808f30c432885bd189101163288d3308da311462487a30b7a30c2021c019005700ac02180d91821010e13283b08057000c60f80431a5500a600c80030d3e1a742fb90a1016a311200cc0030d3e1a7400c85f72142095c6228dbb0056000c34f86db0dae08340684019803200a400a80490052014c0228019002a1a7c11d80470b7e00aa023c69f0476011a029c019005200542e285cb1c76194472a4045803200a400a80450093311461c85bf0ca23122022c019005200540228e0f1c3616fc3288e1e808b00640148015009216fc21980450055012614980190b4a005434f804900a6016470385cd0f524a44699826518fe09046a540598ca20062029c00313f2390477a8e0080930114023c04704ca34fa023c65104ca352a00cc029002a000c36d86d71b7636bc2e28da7008e006400180150b4a00a460f8dbb0b8a369c2df8dbf1b5e012463180471a56437c34f869d1442414c231805900be369445e8dab23f230a43d48d792506014a02fc0db1a9901660018c1f007a00546d78da70b4a01642158da5079a17343d487a104560fda02cc015000636bc60f8da70b4a10c445e8dab23f20f543d48dff177e112a024c0031b7636bc0238d2b0d3e1b6c34e86d700f60b2c510905308c620a414f8960808f000c34f869d008a1ecc120823b1b4a00dc6318293051500a60018029183e00546d785d90c9a36fc2e5843300060114023402984d600a2022c0550f6500a600a8659187100560228029002a000c135804784d234aa022c0150006307c01482671821006672882c2802b0054216809e802b00a400a84a7098200640418d44803300a400c40158052005400cc0d71a85005600c8029002a000c0ef800304ca010e12d8d50802b00a40218019008e01140588429002a012410a925080930bc421480030db61b5c16180490e1e02cc79e80030db21a7c34e86d704ca34040e08d7b04922882024c2f108521e9c02c80491b0236141e68f6d1b1e10346c481cf094201e475e82911b2d016669b8d35079a3db42068d3b1a8a128403c871300c6352a024c7a700b2000c10282651b4e36941e6935105b213ac0788e8b1979011600c802900060112023c0190052000c023804588460112023c047086a00a46a485a50086020c26188b31b0e329404340478b4a012200cc0291822000c60f83b100523044001869f0db61a7436b8047098639441618018808f00a460880831879010e0238043085a3112021c0470006017c216804280bf011c014842d1a91011e02385a50052000c046805f1a5630446a48d370852005469a83cd01661c3c3d3840d0942352c2df80d984be3492059c0031e8234aa02fc08d008e169400180d70166307c6228c27186210a402f8c2b079a096460b85bf1892128420692731882000c60f80d9042e30342ac808281b3129c01486d90dae06d40dd81b9181a301460480eb22e61564080851b099604bc48884908167023400180b300060364214804281b3011c04680d7000610d406c82651b49036601e85a500060f34132825b1b3a35442df8dbf094210343d787171e7a34040a08c93114215646db40d7800630f41328db2816709946d3408d8052108c04640b19a92000c02140478052000c02380498d3e1a742fb4015802a30ac0248c10813f00a4046c003008d00ae1328d48805300ac0144087910a2422014c0030d3e1b6c36b80d7005101de0018086805300a40018077010f098c1308c1e80ef000c6a8826b182d018e36c86cf05ea073c75082908053000c36c869f0db61b3c36b8063084631146dd802901660742014c0630052000c21184211c8e4f340868c451b76036425280770746021c0a5808d1c95021e09d9237010e) (q (ReplayFast.packedGroup 6 0xe144df403d9392041467289da801300242f686a9106626542f38a070bce2e9c08287c90bce449c5e14037a6020412004c00f001207ec00286f10bf63c2a004c15b0bce17b4354883b0fe220cc4ca8bdf006e004c5d385e709f600245be40378bce26540078bdf006e2c540248375007a4f645f440498bce2ba45e1403d82e203e49df892b058a490434786830d1a2dac926900b088202543558ff122c500de2f686a9055a20c2015c04b0111008e0b4816d012e0dc431388b705aa046a004c4fb01a9001e98b8bc8800b07ec29885031a3a001c11280050bda17a414e40058a06347429881fb000a001e2b68106800b00142989135096e44bc26082250012001c82990b1004600ac6f940238a62018c15c80488013087c829829d045e2a82003c29d12e628f2002c6f1225e140c68e8531226a07ec2a2829306de05fc1cb80e100461d4c3a89273246a01c40038847240a018c08380370012001401e805d15e2101c01990b112263cd415d815880bb0e5c06f828908461694054905f00ba3d5a054cf6d081a02a4061906100ba3d62061cb532812142428d90b102c63f8a038c17f0a8a0e5c07080230ea248d43a992730a0634742989135225e07ec3788071180e037c0838289084616947668f6d1d9e2d4c86085090a3639b40db8e7680e307ec378853113662bc420d8ed51db23db42d280c30c7601c2070c5310de207ec0708e7b15e239fa070c6f1225e07ec298829306de05fc003884700c6041c0708f2900ba0aec8008265202503860bf8293108e14c46f28af1080e3cbc85882bb2006099480b40df8526407c7688847240a3d6c01e805d20c503662f68480809f189c2978062801b2a240068c4b167900365a0860f15121a6c06f8b2105e6036459d84b9001a36f476587790e0e18bc027936281b30364544869b16820c7417d806881bf2a2407080df13b903863118b4101b204240c48a2f05462b7a06fc2f3022a037a00bcc3325c6087c00b40d981b23f7c5a140dfa70603663078b408007000c1f140d780062a0a068c00307b902d600184448167000c87b40b1800641f204fc0031bf502360018fd6810f000c97240858006149a041c00301fd01e600188fa80ef000c705406380061cea02fc0030431017600182bc80b3000c3484057926e0a3a029cbab16ca4972024cfd500570dd4882401380560b8401580530bea012459c82f300262d1427a80570dca117c81d885707da12dc28387d722a210ba02bc0491311004e024802b00a6004c188867d123628c4024809b1515014e01582e100a601245458049045e27dc5a54053809200ac1708b46809305f4558837f00922afc0158aa50bea0e5c2838053015a14e427a8c3b2272448c32c8ce721cd014e0be837f0056136c6eb8ac08093185c9ed40478bd2076a015c047001e00aa023c02b0bce011c01585ed0d5220d4024869528562092024c02b002604240b9821f0bda014c453804880a700ac2f686a91062452441c87070026041454c83c916d2221c80480ac809300ac2f6862500260124001836f0de207ec83e895d0635012601585ed0d5220c48a48013021205cc11b82350c4a0124576893f16ea1794443805316e5012601585ed0d5220c48a48013021205cc11b82350c4a01244c28bcf037a17944438bcd00a70dd41088b92809300ac2f684b9054e46aa023c02b1fa620c48a4922717a500ae56281970006011c009804917b600ac5bb86250d86014c83e8bd109720b048db8003008e004c0248bdb0c5e1894361805320fa2f442f1807f11a62edc1218b9a80a72d345ed862f06064e22024c02b16ee18640018b0b17b62b1456880470c4a004c1b8802b16ee210c41286af253a46ec10f819f169a18bc02d8bd10a621cec0fd82ef04ed011e533809b1589011627a8c3a805700ac5ea83ff17b618bc009802b17aa10140848a670c3601142b7868d0afe16041118b9b16161a6413a92ee808b000c0158bd50c46166c2ec8bdb0c5e004c0848a67008a1b0c013907d169a398c40d914911990116585801300562f540848a6717b60a8c562402b8bd2004c0158a6703f22b12021c36b03d24f8a015c11917b5004e01580470026511a015c02b15160c544ef801302ae0bca009c0450026185c30d8a608027004c02280430a0a1bb4015808f0316186c518817914c5010e021861b14cd01160218013008a1bb402440458006004c022860d1c16183c30c8f9e808b010c009802b008a2d3457085050c2e2d1c047814d1691011602280430093183c5ed4045808a185c3078bd2808b004c282808f060601240228a7d1a0e2b02024c9d71a0e27f2022c0130a0a023c0bc8329172d010e015800e8027011400980ad00562d140218bcb177a2002021c02b168a02b402193631c86087c52f827b179e02145e6404380562d143b88793177a4752009c043008a00ac023869b08a2312c04d8b47146201245a480131696464c4034049805609ec10f936316961ae43b7404780562114545404580562b44021800f17b62d345e8860f03b25042021c02b13be0c0c52189fe807f000c0cd402b80560b8401f8bd518962b1201fc2e100562b14500803f14ce186c62d8b9a807f0b840158ac5140200fc170802b00862ddc30c93831589010e170802b158a280401f802517a22e6ca1c8bb6807f04545cd402b8056) (ReplayFast.packedGroup 6 0xe482882691d6d00e600280390be6442c75b826b04c643349838000807300e491b800500c2442c2fa935700023ef48588507220e442466290fb09d6092c0344061800a037c2ec8ff526ae000413090cd25ee45540834039800a33bc01c910b00c24d5c000806704c24332033c00501be33bc283803900c24d5c00086bd0d06442c1858d8d05564bdc8868363260a16a44b590ee80c3001401c910b19de4144133825d01ce433201cc005007241442fa8cef0c76443401e804b845e458201cc0050bea4bc485893590476012c16480350406083c10690bb01be0a4c7fb8eb72906433497b82b7260a3d4487780cf007221343b080668097001428391071fee015402680511d6e43e47a8804b1f1e033c5d84013802601842568280820f15048844101806603fe79882851ef903e606f9479001903be06f82f301de114405140ef81de037c34b82f306fe3b4a077c00501be0bcc1bf80ef15520bec078c1e5155503be06f80ed82fa0bca073d35d00010396347806081c315d4316824681bf0b8400240d9a6ae08ec6bb820d1116234a02fc00504aa017c34593b681af013c4b840c584aa094c062846081ab39a475a80a7019b13ac03440c38002434412f8eba8177177c4c040b39896272a058c731023901d67a18074815303148ee40898d32133c38040438c4a010c04493df00c101ee08a807a812b073c69440438d16010c6214093a06608348a6408980c2458c009404b9ea23fdc0c28f8e80930124009804b059101fe3188a0a80f7133c272407582060162038ced700db210c8a491610dcd018e28485428027148400940618a4a004a02ec5350025016e29b801280a7145c009404f82e2004a025c4d70025010e26c8012806f14b400940298a52004a011c07500450046062801080130dac004401181760042012c369204d005e34480b2800b00146e68b5e801f02b40e18f790d5d002619290be800f42bc0144005800a001c082800f00120c9a007c053000a0414a23800680130024302400780122d72002c009175e0024036800f17ce00940038b1d000a283c34c8825237600da007c009001e0016082800900da00145f382c1000e2c7434d88250d8a46ec3c6801700c62e12012c0090096009465d400f941e001c0448b1c800f003c0178006801f0024036804f000a2f9c0218b85097207cc0308baf00b6003c0bf8105062a0d0c00989bd00ba01ec1ba8971064a01c203dcc3b119213d4921407180123e344b892410d1a17e44119187021a045c14e40618012010c5c2800f00da013c00280610025016e004804f00862e14007806d000a004c02d806182aa2ebc02ec00917ce12e493492eb0fda017202dc00900da013c0028be700862e1425c86d303e6003c009836d034e04345d780cd1b3d001e004800f002601b40278005137a007401982c505920dd40aa800680870024036804f000a1b0c4de8533010a025c02188eb03e63fc40118305075a0b14049404f80122ebc361806d00b6012c0278be7044e041202dc00900fd012e00492c2801f041400480710012016c025806d06da26f431280d717ce01ec5c284b9012a05c4175851f01f202a47938e9b0b7249342ec800f046e135c03088e905a24b24a028683235a175c66640a98a5a05c40fb836d043a343426b82c8812b002402d807f820a18149c1407b80da041403d805b270501ee00481090c09016e00482c1141e002430692c3197601b41b686c11c5a186430b80d717ce016c1dc83bb27a601fc666863b03ba178c125901120fe42d40eb865721520ffc211909d1d3e4e14851405b801232ec961860d27a60024036836d00fe0774077404b801201b41b68b1d00b6283c03d860d0c32035c025407b8012016c082860525ba2c7202dc009175e1a6458e82c100b601b40828825108646ec94e801680b70024036800517ce0b042968baf0d322c745c284b903e6041441291bb012a01ec23a8f7507da0a740048625020a234c666805a812b01b41b693e1035902260b78bc880e3312c14e406d820a002404d8a7880c7033444a405d819a1522029c0090581012e0048be702ba2f22024c737002500f6318832e80570bfc1818a36801f14b428f85231d250026004800f132a15f403682b1043e3fe4082400f8bda00ac0078a7512c1003e015803d001e00242f686950212012435488332326282c1848be2805700f4015800f001217b4029810900921aa4419828d020a012c4be81b080a7014c2f2897d1455014e2f6833a807b00ac00485ed0d5220cc34a8771007900ae00485ed0056014c0848173043e3f7c4f88ed680a717b400786a910661dc4029869523260414189804b8bda1aa44189149283e523a015c00f0bda1aa441980270bda1a543f9804b03d600aa029c5ed057d01262f6800f0d5220e440288310ef620cc3b880a3051a014c08289ef175619b42bb857904e24d8c116810f04960b6a01ec173043e08cc3f9400f801e012401e85ed0d5220cc3b8805d12c20bf476b8ce5033245da02ec049001217b4361836712064682024c03d0bda1aa441987710012003c0128173043e3bdc4b082d31dae04544f5403d807a0014007403d933e05fc0048109007a004c52093d3087617b4354883325d6036468f8b64807b002436085ed0d5220c48a488330ee2188c007890301620d9c01e8887177e)))) (q (q (ReplayFast.packedGroup 6 0x4040e2820f015e412c318819a815f43d40578fc2842b076c0f08d688427394413e814503b202d436886d5055e024a108c105189600f2057c4eb0369029e00080af014e16bc7d941c59d6a071486540c1818205ae076816a8183443c59480a90416041c4728b2901524e4c2e491fd039a0954060420f87524d5c75c420b815236a2012c117031606e44ce8cff004a460c07a4209825e045409c407f8d3629143f988550dca18bc03f4207829a4632025c6990d36012a007ca69001d037e06f85fc8177037c05d40b381be02ca0cec0df1631003e06f800e8057037c015405781be015a002c19d0009081606f92da81eb037c07a420381be45d2047c08f0009075606f81d484030a5c00241ff81be288a096c0df025907ee49d800483f309ec00240d381a600120fbc0df23d507ce143800483db1e1c00241eb81be3aa20f4c0df1d91078606f915483bf037c81f41db81be4bda012c0df00490766839800483af167c00241d181be470a0e7c0df1d1d072e06f8a2c8387037c79241c181be0c820dec0df160906ee06f8a6c8373037c5bc41b781be24da0dac0df166d06ce06f8ada835f037c83641ad81be3fa2094c129000906a648d8004834f3ea400241a581be10fa0d0c923000902e606f80b8833f037c4c0419b81be25aa0ccc0df12a5065e06f88a2832b037c6c6402d81be00b20c5c0df0f8d06265248004830b037c5324183a7d600120c0ccf7000905e606f93b482eb037c979417392be00120b8d1ef000905be95f800482db1afc002416b984200120b1c0df106d058606f837282bb141c002415b8a0a00120acd1790009055e35b800482a31ad4002414d8dda00120a2c6a10009050e06f89e0827f037c5ab413981be279209bc0df16b104d606f892e825f037c179412781be2a12092c0df1649047606f8b228237037c4f1411981be270208bc0df0719044e06f8200821f037c5a7410781be0c3a07fc0df152103f606f8a8e81f7037c5a840f981be279a078c0df16a903b62f9800481cf037c18540d18bea0012067c6bd000902d635d80048163037c508409981be28d204ac0df146d021e06f8a3280f3037c673404981be18643078b268073001430693671cc2282a006c0df01da000e06f8005019e000c03080390d320124006903b099e152431587ef0fae426c2788409066620342b785ad152217cc9db404986fe000a01cc0df09ea1212009c0df06fe176c5484003800a033c00980031f2600e402485f50be603c402284df156a331c0344049821e447a01cc0050a0e446a009c003019e0dd400980490096011491b80df0f8e0e345bc81cb1e0a00e409d81cb0266273c73a801b1e360d8c04c404981be00e4009813b0c7a0bc45bc81cb0b1a0e3400180cf0a8a0dac02481a7016a00da024c54501a1004e009804900f2037c0aa8375071a013c98b8aa280f3037c0aa837500b20e32024c3750006033c02580450092037c4e7800d01f24b642a7404981be15143e38f0709e6052a009c375019e004c025804506ea022c4e781d9073a1e643f8854c8027037c0bf83750006033c2a2838d16f20d0c00980951f323f2c7fe80f32486058461d84f501621d02009c0df071a0dac2a28037131a237c34780128007037c067854500060e3403c808701ce048c016803701ee012401340f781be0932073c0df00f2000c01c838d0686050409b8375021a033c025897501ee073c07340f781be0e4c2c682f1139e00340ec8106810f037c03c800300720e341a18b79028204dc1ba810d019e1514043804b12ea0254073c0df1f9640847fe924303b20032043c0df00062de43e380871ca2039c7824087800a037c0018039071a0dac0bf80cf00f20d0c5bc92bf028204dc2a2919d0d1e1a0c04380e7072634a416682f51f963cdc7fe90a7218e44dc07b82070c5e1132073c0df0006073c97b823c80f3037c0018b790f8e0e34067854506a60d5c0e38ef90b1a0bc403c80d1809e02d6694823c80f3001406f8003007203ec1c6835716f24afc0a288e1086210e435885f300f1022e06f800c8007037c08680cf0072051409b8c0f0006022c03080d11db63f246cf837f066e429472890c501ce02d41b28f7d01f6317c50888ef20ca0a647af40b58d1e1a0c07e80b520ca099487040e786d6013c1b040d18116033c03084f501be0dfc006408b8006043c88f800501ce17d4028823b216208fc97880fe80b34bfc027400380720504067814500ce446c80d8c0f021e447c07380050d6a1ac41098083011600140418051024a0164068843100060692068c59901a245b411d410f9d8a09ac13180e721ae4c1c8494107a01a4c4473e40e79d8a001482d826504b609a486b9093223e17cc9ae40cf815a001426d800501be1414094804b019e1a640838a9101ce401454e4107819e0792073c0050dda1b847f940cf80ce0dfc00280df0a0a1bb414b91690252012c4e58699001a033c08380e7214d041e06f8a9102ce474450840e7800a42947d684eb213e12c40d28c9f10a6426426f8f84819f00e409d8137018a48dc8068f8503023fba033c0df06fe12fa030c0df06fe0bca025c0ef139900e600280df00c217cc01c90510096019c886404b80724144025800500c217d42f980cf007a4432067c00501be01842f9803920a2019e6c690cd04b234c40004061a216) (q (ReplayFast.packedGroup 6 0xac0078117028a055c0a68163001a00bc65a402b828a055c0a6800f035a06bc00681450c820104008ce210afa0d22007c001001a05140ab86d50da207040a0813b0da6003c17c81e100f205d4171801105d21a342c2857d1efa00ac0aa8191025a087c11f8055007601060cf8c4b00cd00ee7be91b3007646c4082916f23da03f201dc14502ae053401d9209087212dc0208c4b15fd01060228845025d00ee05681b7241206c2015c1ab0122042a007c14502ae1b5400686d1029a003c0c88041005e39440c68a551dce0d84926821f01921aac01581b70076436432a9128805700ac86c912904d63b1a015c02b22723b7c13590e6808300040a0800d028a055c36a86d1038204ec00781910122042c04b81e728ba05342e785d3096609442a08589028a055c36a86d10382042c0508361229a087c2e7862b029a010476b86071866013e7fd876e808300ec11e804f00560102027d0d90cb244a201dc0dd0159003e0a281570daa003436882c71ca202842be814502ae1b5400686d105960b5411f8055086a00040a281570daa1b4400682cb05aa08fc02a814d058e3944369814104e6087c0d58d7f0872105c2c48023001e015a015c18509ea06d2007c00f0056061465a402b89ea0102007c1b5196900360a28157029a074c00680ad01be003c1d087930ee24d8c0a686d1043e3b9c7bc400f8136021a006c001028a055c0a0803b001e1b44015800c8077053436a86d328fa02e2015c14502ae05340078437081210e41f6803b082e1aac0e9802b02fe03bc025804f01160e843c987710f924da40bd8a14805700040a28157029a003c21b840908720fb401d84170d56050409d81d30055013e07384f521cd00ee101803b09ea46fa01dc303025d00ae073802b21ce3abc7dc8f8b09ea036c01d80f30e5d00ae03e808a801b10e41f680e7001a013c101802a809f13d4027402ba1ca3aac131826920f20364822400f828a055c0a681d3096e00ac0d6906f27a646cc013800e805712dc0a28157029a1b5436986d103a600ac20b841b0b124a8c46984bd2366017c7289401001f003c6b791cc80bf05140ab86d10056106c469823b01ce1c32015c02b028a055c36392cd00bd01a625c812680cb056c6404053822a03ba027d1cf11a900060ae8000805f1b543688e5101260b94983819c80574b342e8401b82fa0822003d439023e022a000c00102da034400d91b3000e130c49685d9096e00ac66e4001805e001c00085d901a208ec0278c1502ca00ae017816b003612dc00386310056366c901861b14dd013e003800101a208ec0178a7a800305ac00d8159019e1b5434180530812013c0008065094e03dc2e4820b206e07340664065805e05ac003806b00564342027c04f0182014c275816b04aa03140548fc080a7033c34181590daa1b440b5800700a600ac032825504a62a4c0f18c9d0152295488c80bb21fd0196017872280a700bc0b58052809f00bc0b5800700d2080c869804f00a7432c0f18722809f00bc0b585ab0b4e000469890d4805f001c073401b82d6006c01780d1086d00be003823b01ce00bc0f5903d108a065a017c00701ce1ffc015903d0456469200dc00701ce078c00d841923ce29ea00dc4b10372078c00380e700360344391401b800e08ec82a819706fe43ca003c073000e006c06381e1026629ec39180d126b1006e027800700e605ac037805303b6065409980310832006c0008f6300ca066a00dc16b000e014c0ed81330062106400d802f275205d40ca806f009e01cc0f482b5047e071406881d880a701bc027800700e605ac53d80530e461064068808d26b20294321408d8002057c053819a80df013c003923715de01cc1b4835f0d1e1a0c08180cf0266054c06881db011a29ea027c007246e06e40c58e75022e01bc1b1400782d601cc00381b9194a01e400083a900a6106405380d500d2097c7814007820205ac0278007083202bc0b68423029e04a442940af809e05ac0038c9f1c6202bc0ed85412752058c47e92950ebe4454068862f042102be027816b000e106403980538e4629ec06890b0800f013c05e80b7018e078425284b10826014c06193a9029e063c0908123006a0b2428780d30246001c0b58e31083e3cac4ea80ae80a712c425281e1029a05b40c0838f0aca158c06886dd0a62053c4ea81f0809f01cc000816b01d2013c887814901a9013e02980c7016e03a4039816b019a129c25684370862034405a91fb0186035c027803701c9030e08993a8816b0da4577814d007e02d43418f7d06be030c0fb8182818701cc107405381d201cc0b580cd06d2526457781ed029a05b401f80b501a21a0c7be835f0506030c75e80cb0862081c03180530306083e1598a7a840f081c0fbc87f2581030e0a680b50d063ac406141ed81d201cc0b580010182035410d814984be4342074c07302d6033400081db03c203a469c8f7d0d0602d40a680c10a820354067825b01a2415415b814881d3076c07493a8829307840ed8d391efa1a0c19180b503ee1d9411f40cd800203340cd814901a21ffc0cf40cd9f764f1487680cd21e107660a4819b21e507160548063029a07b401490b8820305ac31d40af9e9e045c0d98e8880e7084c728821500e605140ec80b504824532039c213042a01cc1298a9326ae078c69880c5003a) (ReplayFast.packedGroup 6 0x1a6c002821f26c61de43b886c50f26183c00681b7034a51e4102400d800a087c00193630016002434d87790d8a183c3b887930ede452408b86e70c8e192c32490db0736447c0de93d300d9002e3b791490dce000c34d87790d8a183c3b887930c960e6c0bc400980060024005852f0d36001410f837f26c601248c7400b83f60514004852f00de000a004c00903f619f40a680030d36001410f800b06d201dc46e860d227e004a005c00b063e4d8a005c1fb0cfe06140da800b26c606943bb87791dfa1f3c00f807b0c1a4f440cf400b83f605140cd8631030a19f40a6800b025202140cf84b70b1e06ca004c005043e0024001800d26c61dc43c991bb0ef205340fd867d047605843e2869b0d8a46140e581b323a900360048117000a07ec0a291e7002a4c747ce80e726ae056c0a6853103ea05cc006805b0c760bdc750400d800a35dc0b98819000600240fd814523ce087c00b810d066201943bb800d07da1f3c92d8184802f07d40ad814a8013002400281fb06ea000c10f9363001b05143b7877122921e4c373888723aa05e2004c00503f605148f38015263a08e4984800518be039c0fd814526ae000c10f839100a6026c8e581188007001400180ad02b600341ba806100ce1a640048012802b0154032401383f61a0c0a2823b21623df400b8064801b000c00d80ac8007000c11081ce800701c40ae80050006019c0308699001300241b4801100520c74082400986ea002401491d106fe02c2004c57d011e1b4436a808102ee4c741ae40038006015c1bf8012800700248d9800315361fcc3c98e5900d1000e002821f0006045c0338013002a05748928547203a0034020896f007500560018067002600268d980088027005402b40099d960412001c00504760da431390b126b24bc42a2815d0012005c02a8fdb047e0b24798818b00f206e40e38ef9004a0b5417a84831d4617c42a380028013001411d83692162004c00480231e5612dc010401382ba007400984b70871004e8d991b122c21fcc66e885500261b9a010c2f9236646c48b092e0803b00149ac934d02ba08ec0068201005e052c91b8e8b02663bc47d24011800a18940e080068013468c0048051009a01540d1800d00223202004c02d006a2e4c09084e10012062c0dc899c8033055402c400b83f619f40d440078c4a234c0d083d91d26057402f4005800a17a400380050016007400c83030bc6168c5c0943f288e458200cc01d0016001c002803b062a006419591d504ba313a00ec00b000e00140158015a3660c0c8b786472711002e005802b001605140fd81cf025e001c002810f01160114329928c8017001c00581e501e1002e00380050016168c0374007800a00541bf801d000e00cc09783750042178c0ae81a70b46100c1fd819b026e022c1f681251e62133c435894301ae04e2019c5e301e1001e002837f003a04bc00a869b028a00340fd802b033e043c0458007287213d408d810d112a453c0ef402b828a42dc3688188803b17a4002401586fe002e2f485e302ba03f407f90b70da20802002c015029a07ec0a28005003a01840338029001604ac1bf8127117e00fc058400b802a07ec0a28005003a00a4033868302b6053401580fd02e2041476b86df001500ae002801d00c21a64181806a80530dfc07f401d800a005400dc1fb028a079442280fe800b006c002801503f6051400e819f037e066a00ec01b06ea001400a81fb0d0605140ad814d003a070c01f8fa51efa059c141802b00521c349a181068053056c0e4802900ba129c2588faf10fe10ba014c15b029a032c03181fd00523a82015c12902e6035c0b4802a803b001400a81fb028a056c07381f30e1a094c00e8033080e320200dc005002a07ec0a2801b20ba08bc01e909704b2436c0ca8038807b34c401cc03d2255006e0fd814500f22dbc7434005802a05340ad81d702e2188c36e860d03f619fc8b3869b000a04bc1f6860d030e07ec0a2807f07da18340ad809d1271005600d8039002a1a6c18a804b03f2459c084806f06fe0124097856f10860224045406f8d3607945c09447170209e409b404b802a012ca23946900db312c09f404b802a185c307817d027d005676b8015009646cc0364015809646cc00d806706fe03f48d881050c5e00540f78126809700e40fc8ed70c7645847298c468073006c01c8027020a3b5c08b80670c5e37d48f24039807205f40e840398d36039c00d87f310aa009c08b809b0332436c0ff811103a9006e00d80ad009600e40a1404b814602b408a93ed27061dbc3b8860d0c2e183c8a4879300963964087404b9dce03ec8d38be28037012c00d812f01de00e200dc04b000e006c01cc37f288e183c18c80388037012c00380b30116026c08d9439023207e400d813d01f1012e0258b5f020901ae082862f0155017e2be808f0d8e0514041800d029604c403a40578bd203f2020c00d03a646cc07f8a81159e185c196403b959e375c07e4007822a001a015c4a700c5005e02a9370800305bc0004011828e0002007c151000100360768001028e05140ab814d001a003c0d781ad0c8200440a28157029a0034017802b001e06b40d781630daa1b440e086c70c82005c2e780f50b0a038c07582cb26b2027c21c402b828a055c0a6800f035a06bc0068641005600460a280108057))) (q (ReplayFast.packedGroup 4 0x67c0ee8d5a800700340078011010a313400380030376176400980050251004e0068007055231340078011010a047408780e1027d004600382a9189a002c097811b022a154409f400f8c620aa4005831504964eec0038b2d01310036007800280170884005800781a2001a005c10501fa002c30880030bb203b431780ff001a1972005c00b001203fa005c5a5001500369e38cfc80170c0c05f80fe801303b40014005896e4922001c005000e000c10f91cb001218bc03640098006001410f804f26c5001e005800d0006001410f809b239604bc00380090006001410f81d1004e3bf408c400d800e0da4008400b800e000c002821f0016026c8e581e5025e025409a81370c1e3bf409c801902120494a1780370085002e1ba80070012000c002821f06fe026c097800b012a04d411b81370c1e3bf409c8193006215fc621400b800a4d5c2f186310451001e001869b000a087c8e48003000a087c30b860f000e472c09f4007802a00341b8860d0382004c0018005043e001c0059362802b004c0018005043e08ec6bb8f9d002a4d8c3b7800b229205142be8177047208342c1862b0dcd005634d860d2519004e001801301360662009c0090006312c0cf81b7001a1a6c002810906e218940d981c10c3212e4003819b0bc6287a006c0090006) (q (ReplayFast.packedGroup 1 0x1c001800706fe001400580010606011c42f860f17d10016006820080070aa4000800901e10006003800f00220dc415485a50496000c36186c90002) (ReplayFast.packedGroup 0 0x480070006000415480f10016472c18a837f23aa096c627400382ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38754 : (runProg 6 (evenMask 217) (s38754,get4 s38754 0) p38754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h47 h56 h63 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,Z7403,(R u1 Z3 1)⟩,⟨Z808,Z5034,Z808,Z808⟩,⟨(R u100 Z1751 100),(R Z5958 u68 68),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2732,Z6610,Z2732,Z2732⟩⟩,⟨⟨Z267,Z4096,(R Z7588 u28 28),Z267⟩,⟨Z1049,(R Z5335 u90 90),Z1049,Z1049⟩,⟨Z1960,Z6100,Z1960,Z1960⟩,⟨(R u121 Z2956 121),(R Z6793 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,(R Z7753 u28 28),(R u65 Z424 65)⟩,⟨(R u56 Z1197 56),(R Z5554 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u100 Z2285 100),Z6306,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩,⟨⟨Z653,(R Z4616 u107 107),Z653,Z653⟩,⟨(R u27 Z1564 27),(R Z5743 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2542 121),Z6462,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7100,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7480 u47 47),(R u65 Z24 65)⟩,⟨(R u20 Z866 20),(R Z5206 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u100 Z1849 100),(R Z5988 u68 68),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2792 62),Z6652,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,(R Z4216 u106 106),(R Z7615 u47 47),Z298⟩,⟨(R Z1097 u30 30),(R Z5371 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z6148,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z6818 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4439,Z7790,(R u76 Z467 76)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5599 u107 107),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2344,Z6342,Z2344,Z2344⟩,⟨Z3382,Z6931,Z3382,Z3382⟩⟩,⟨⟨Z695,Z4667,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5770 u106 106) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6498,Z2611,Z2611⟩,⟨Z3633,(R Z7199 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7514,(R u1 Z40 1)⟩,⟨(R Z915 u90 90),Z5261,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1876,(R (R Z6018 u47 47) u68 68),Z1876,Z1876⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6686,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4262 u90 90),Z7654,(R u71 Z328 71)⟩,⟨Z1123,(R Z5392 u90 90),Z1123,Z1123⟩,⟨(R u100 Z2061 100),Z6200,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6849 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4527,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5621 u107 107) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6384,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),Z4924,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,(R Z5802 u107 107),Z1654,Z1654⟩,⟨Z2647,Z6532,Z2647,Z2647⟩,⟨Z3690,(R (R Z7254 u28 28) u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3939 u107 107),Z7540,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),Z5286,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1923 u117 117),Z6056,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6745 u47 47) u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4296 u90 90),Z7723,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5513,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),Z6252,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3209 126),(R Z6879 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,(R (R Z4574 u106 106) u117 117),Z620,Z620⟩,⟨Z1497,(R Z5711 u106 106),Z1497,Z1497⟩,⟨Z2500,Z6424,Z2500,Z2500⟩,⟨Z3521,(R Z7031 u47 47),Z3521,Z3521⟩⟩,⟨⟨Z782,Z4984,Z782,Z782⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2671 56),Z6572,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3737,Z7309,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7416,(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z5045,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5966 u68 68),Z1765,Z1765⟩,⟨(R Z2743 u61 61),Z6628,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z271,(R Z4107 u117 117),(R Z7592 u28 28),Z271⟩,⟨Z1070,(R (R Z5343 u90 90) u107 107),Z1070,Z1070⟩,⟨Z1971,Z6114,Z1971,Z1971⟩,⟨(R u121 Z2960 121),(R Z6799 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4404,(R (R Z7760 u28 28) u47 47),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R Z5562 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4630,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R (R Z5754 u106 106) u107 107),Z1582,Z1582⟩,⟨Z2563,Z6470,Z2563,Z2563⟩,⟨Z3594,Z7105,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7489,(R u65 Z28 65)⟩,⟨(R u20 Z876 20),Z5228,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u100 Z1856 100),(R Z5996 u68 68),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6658,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,Z7626,(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),(R (R Z5376 u90 90) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6160 u47 47),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z6830 u68 68),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z506,Z4447,(R Z7794 u47 47),Z506⟩,⟨Z1296,Z5606,Z1296,Z1296⟩,⟨(R u126 Z2377 126),Z6356,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z6938,Z3388,Z3388⟩⟩,⟨⟨Z702,(R Z4679 u117 117),Z702,Z702⟩,⟨Z1639,(R Z5777 u106 106),Z1639,Z1639⟩,⟨Z2620,Z6508,Z2620,Z2620⟩,⟨Z3644,Z7216,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7520,(R u1 Z45 1)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R Z5268 u106 106) u107 107),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1893,(R Z6026 u68 68),Z1893,Z1893⟩,⟨(R u56 Z2881 56),Z6698,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4274 u90 90) u106 106),(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨Z1127,(R Z5398 u90 90),Z1127,Z1127⟩,⟨(R u100 Z2074 100),Z6214,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3197 126),(R Z6854 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4537 u117 117),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5627,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6394,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3455,Z6983,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z746 71),(R Z4933 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,(R (R Z5812 u107 107) u117 117),Z1658,Z1658⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩,⟨Z3708,Z7283,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z4056,Z7567,Z194⟩,⟨(R u20 Z986 20),Z5292,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,Z6068,Z1931,Z1931⟩,⟨(R u57 Z2936 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4305 u90 90),Z7728,(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5517 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2191,Z6268,Z2191,Z2191⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z6886,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,(R Z4583 u106 106),Z628,Z628⟩,⟨(R u126 Z1535 126),(R Z5717 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2504,Z6432,Z2504,Z2504⟩,⟨Z3528,Z7056,Z3528,Z3528⟩⟩,⟨⟨Z787,Z5007,Z787,Z787⟩,⟨(R u65 Z1704 65),(R Z5853 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6581,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3756,Z7323,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7422,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5195 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u36 36),(R Z5974 u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 Z2777 62),Z6636,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,Z4116,(R Z7596 u28 28),Z290⟩,⟨(R Z1075 u117 117),(R Z5347 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1975,Z6124,Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z450,(R Z4408 u117 117),(R Z7765 u28 28),Z450⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5568 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6324,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z6921,Z3352,Z3352⟩⟩,⟨⟨Z680,Z4642,Z680,Z680⟩,⟨(R Z1603 u127 127),(R (R Z5759 u106 106) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2582,(R Z6484 u47 47),Z2582,Z2582⟩,⟨Z3614,(R (R Z7134 u28 28) u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7497,(R u65 Z32 65)⟩,⟨(R u20 Z880 20),Z5239,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z6002 u68 68),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6672,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4235,(R Z7630 u47 47),(R u71 Z319 71)⟩,⟨Z1108,(R (R Z5382 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6172,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,(R Z6837 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z520 76),(R Z4455 u117 117),Z7832,(R u76 Z520 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5611 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z6364 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z6949 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R Z4695 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R Z5789 u107 107),Z1643,Z1643⟩,⟨(R Z2635 u59 59),Z6516,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3661,(R Z7228 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7526 u28 28),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5273 u106 106) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1898,Z6036,Z1898,Z1898⟩,⟨(R u56 Z2888 56),(R Z6708 u47 47),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4283 u90 90),(R (R Z7694 u28 28) u47 47),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6226,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R Z6861 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4547,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1475,(R Z5634 u117 117),Z1475,Z1475⟩,⟨Z2482,Z6406,Z2482,Z2482⟩,⟨Z3470,(R Z6996 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z754,(R Z4944 u90 90),Z754,Z754⟩,⟨(R u1 Z1668 1),Z5821,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2662,(R Z6552 u28 28),Z2662,Z2662⟩,⟨Z3715,Z7292,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5299 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1948 u46 46),Z6081,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6758 u68 68),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z387,Z4371,(R Z7737 u28 28),Z387⟩,⟨(R u71 Z1172 71),(R Z5538 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2212 u47 47) u59 59),(R Z6284 u47 47),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R u126 Z3306 126),Z6890,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z635,(R Z4598 u107 107),Z635,Z635⟩,⟨(R u126 Z1546 126),(R Z5723 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z6442,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7070,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z795 76),(R Z5022 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1729,Z5878,Z1729,Z1729⟩,⟨(R u100 Z2695 100),Z6588,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3762,(R Z7329 u47 47),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7443,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5201 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5980 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6644 u47 47),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z294,Z4200,Z7607,Z294⟩,⟨Z1082,(R Z5365 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z6132 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6814 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4427,(R Z7779 u47 47),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),(R Z5577 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2332,Z6334,Z2332,Z2332⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩,⟨⟨Z685,(R Z4658 u117 117),Z685,Z685⟩,⟨Z1614,(R (R Z5764 u106 106) u117 117),Z1614,Z1614⟩,⟨Z2602,Z6492,Z2602,Z2602⟩,⟨Z3618,(R Z7164 u47 47),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7503,(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5243 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 (R Z1870 u68 68) 100),(R Z6010 u68 68),(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,⟨(R u63 Z2839 63),(R Z6680 u47 47),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4246,(R Z7646 u28 28),(R u71 Z324 71)⟩,⟨Z1115,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1115,Z1115⟩,⟨(R u56 Z2044 56),Z6184,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3119,(R (R Z6844 u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z576 76),(R Z4516 u106 106),(R Z7849 u47 47),(R u76 Z576 76)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5617 u107 107),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6376,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3425,(R Z6961 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R Z4714 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R Z5796 u107 107),Z1650,Z1650⟩,⟨Z2643,(R Z6524 u47 47),Z2643,Z2643⟩,⟨Z3671,(R Z7245 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z7530 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z971 20),(R Z5280 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,Z6046,Z1919,Z1919⟩,⟨(R u56 Z2897 56),(R Z6713 u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4291 u90 90),(R Z7702 u47 47),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6240,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z6872 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z605,(R Z4562 u106 106),Z605,Z605⟩,⟨Z1487,(R Z5643 u117 117),Z1487,Z1487⟩,⟨Z2489,(R Z6412 u28 28),Z2489,Z2489⟩,⟨Z3509,Z7010,Z3509,Z3509⟩⟩,⟨⟨Z774,Z4972,Z774,Z774⟩,⟨(R u65 Z1689 65),Z5830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z6562 u28 28),Z2666,Z2666⟩,⟨Z3722,Z7302,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4086 u107 107),Z7583,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z5308 u117 117),Z1041,Z1041⟩,⟨Z1952,(R Z6089 u47 47),Z1952,Z1952⟩,⟨(R u121 Z2952 121),(R Z6772 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4386 u107 107),(R Z7743 u28 28),(R u65 Z415 65)⟩,⟨Z1182,(R (R Z5547 u106 106) u117 117),Z1182,Z1182⟩,⟨Z2248,Z6294,Z2248,Z2248⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨Z649,(R (R Z4607 u107 107) u117 117),Z649,Z649⟩,⟨Z1555,(R Z5734 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2522 57),Z6450,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z7077,Z3570,Z3570⟩⟩,⟨⟨Z799,(R Z5027 u107 107),Z799,Z799⟩,⟨(R Z1736 u36 36),Z5930,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2723,Z6596,Z2723,Z2723⟩,⟨Z3775,(R (R Z7359 u28 28) u47 47),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z7409,(R u1 Z4 1)⟩,⟨Z811,Z5037,Z811,Z811⟩,⟨(R u100 Z1754 100),(R Z5960 u68 68),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2735,Z6614,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4099,(R Z7589 u28 28),Z268⟩,⟨Z1051,(R (R Z5336 u90 90) u117 117),Z1051,Z1051⟩,⟨Z1963,Z6102,Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6795 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4396,(R Z7754 u28 28),(R u65 Z427 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5555 u107 107) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6308,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩,⟨⟨Z654,Z4623,Z654,Z654⟩,⟨(R u27 Z1565 27),Z5745,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2547 121),Z6464,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,Z7481,(R u65 Z25 65)⟩,⟨(R u20 Z868 20),Z5222,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1850 100),(R (R Z5990 u28 28) u68 68),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u126 Z2815 126),Z6653,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4220 u107 107),Z7617,(R u7 Z304 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),Z6149,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6820 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4442,(R Z7791 u47 47),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),Z5602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z6348,Z2345,Z2345⟩,⟨Z3384,Z6934,Z3384,Z3384⟩⟩,⟨⟨Z699,Z4668,Z699,Z699⟩,⟨Z1635,(R Z5772 u106 106),Z1635,Z1635⟩,⟨Z2612,Z6500,Z2612,Z2612⟩,⟨Z3635,Z7202,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7515,(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5262,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R (R Z6020 u47 47) u68 68),Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),Z6688,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4263 u90 90),Z7659,(R u71 Z329 71)⟩,⟨Z1124,(R (R Z5393 u90 90) u117 117),Z1124,Z1124⟩,⟨(R u100 Z2067 100),Z6206,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6850 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4528,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1447,(R Z5623 u107 107),Z1447,Z1447⟩,⟨(R (R Z2453 u107 107) u127 127),Z6386,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3446,Z6973,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z740 71),(R Z4927 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,(R (R Z5803 u107 107) u117 117),Z1655,Z1655⟩,⟨Z2648,(R Z6534 u28 28),Z2648,Z2648⟩,⟨Z3691,(R Z7256 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,Z7544,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),Z5287,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6746 u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4298 u90 90) u117 117),(R Z7724 u47 47),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5514,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u46 46),(R Z6254 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3210 126),(R Z6883 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z621,(R (R Z4575 u106 106) u117 117),Z621,Z621⟩,⟨Z1498,(R Z5712 u106 106),Z1498,Z1498⟩,⟨Z2501,Z6426,Z2501,Z2501⟩,⟨Z3522,Z7037,Z3522,Z3522⟩⟩,⟨⟨(R Z783 u12 12),Z4985,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5843 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6574,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3738,Z7312,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,Z7417,(R u1 Z12 1)⟩,⟨(R u1 Z830 1),(R Z5047 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1787 u36 36),(R Z5968 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2744 u61 61),Z6632,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z287,(R Z4108 u117 117),(R Z7593 u28 28),Z287⟩,⟨(R Z1072 u117 117),(R Z5344 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,Z6116,Z1972,Z1972⟩,⟨(R u121 Z2961 121),(R Z6804 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4405 u117 117),(R Z7761 u28 28),Z436⟩,⟨(R (R Z1230 u84 84) u120 120),Z5564,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨Z3339,Z6918,Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4631,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R (R Z5755 u106 106) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2566,Z6472,Z2566,Z2566⟩,⟨Z3595,(R Z7125 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,Z7490,(R u65 Z29 65)⟩,⟨(R u20 Z877 20),(R Z5231 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1858 100),(R Z5998 u68 68),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2825,(R Z6661 u47 47),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),Z4228,(R Z7627 u47 47),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5377 u90 90) u106 106),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6162,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6834 u68 68),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u27 Z509 27),Z4450,Z7796,(R u27 Z509 27)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5608 u106 106) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z6358,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z6940,Z3390,Z3390⟩⟩,⟨⟨Z703,Z4686,Z703,Z703⟩,⟨Z1640,(R (R Z5779 u106 106) u117 117),Z1640,Z1640⟩,⟨Z2623,Z6510,Z2623,Z2623⟩,⟨Z3645,(R Z7217 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7522 u28 28),(R u65 Z66 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5269 u106 106),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1894,(R Z6028 u68 68),Z1894,Z1894⟩,⟨(R u56 Z2882 56),(R Z6702 u47 47),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4275 u90 90) u106 106),(R Z7690 u28 28),(R u71 Z333 71)⟩,⟨Z1128,(R (R Z5399 u90 90) u117 117),Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6218,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6855 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4539 u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5628 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6398,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R Z6992 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R Z4939 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨Z2658,(R Z6544 u28 28),Z2658,Z2658⟩,⟨Z3710,(R Z7284 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4060 u90 90),(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z989 20),(R Z5294 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1936,Z6072,Z1936,Z1936⟩,⟨(R u57 Z2945 57),(R Z6755 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4306 u90 90),Z7729,(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z5519,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6887,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R Z4584 u106 106),Z629,Z629⟩,⟨(R u126 Z1536 126),(R Z5718 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2505,Z6434,Z2505,Z2505⟩,⟨Z3531,(R Z7058 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z788,(R Z5008 u117 117),Z788,Z788⟩,⟨Z1706,Z5855,Z1706,Z1706⟩,⟨(R u20 Z2681 20),Z6582,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3758,Z7325,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z7436,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5197 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1792 100),(R Z5976 u68 68),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 Z2780 62),Z6638,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,(R Z4191 u90 90),Z7600,Z291⟩,⟨Z1076,(R (R Z5348 u90 90) u117 117),Z1076,Z1076⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨Z2965,(R Z6809 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z458,Z4414,(R (R Z7766 u28 28) u47 47),Z458⟩,⟨Z1235,Z5570,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6328,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,(R Z6922 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z681,Z4643,Z681,Z681⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5761 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2585,Z6486,Z2585,Z2585⟩,⟨Z3615,Z7140,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7499,(R u65 Z33 65)⟩,⟨Z882,Z5240,Z882,Z882⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z6004 u68 68),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6674,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4236,(R Z7631 u47 47),(R u71 Z320 71)⟩,⟨Z1109,(R (R Z5383 u90 90) u107 107),Z1109,Z1109⟩,⟨(R u71 Z2022 71),Z6176,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3114,(R (R Z6839 u28 28) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4462,Z7844,(R (R Z545 u91 91) u107 107)⟩,⟨(R u27 Z1353 27),(R Z5612 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u126 Z2394 126),Z6368,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,Z6950,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R Z4696 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,(R Z5790 u107 107),Z1644,Z1644⟩,⟨(R Z2638 u59 59),Z6518,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3663,Z7232,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7527 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5275 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1899,Z6037,Z1899,Z1899⟩,⟨(R u56 Z2890 56),Z6709,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4284 u90 90),(R Z7695 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5406 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6232,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),(R (R Z6866 u47 47) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4548,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1476,Z5636,Z1476,Z1476⟩,⟨Z2485,Z6408,Z2485,Z2485⟩,⟨Z3471,(R Z7000 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z758,(R (R Z4948 u90 90) u117 117),Z758,Z758⟩,⟨(R u1 Z1669 1),(R Z5824 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2663,(R Z6554 u28 28),Z2663,Z2663⟩,⟨Z3716,Z7294,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4080,Z7579,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R Z1949 u46 46),Z6082,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2949 121),(R (R Z6761 u47 47) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4372,(R (R Z7738 u28 28) u47 47),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5542 u106 106) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6891 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z644,(R Z4602 u107 107),Z644,Z644⟩,⟨(R Z1547 u90 90),Z5727,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2512 57),Z6444,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7072 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z796 76),(R Z5023 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1732,Z5898,Z1732,Z1732⟩,⟨(R u100 Z2700 100),(R Z6592 u47 47),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3763,(R Z7333 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7458 u47 47),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5202 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1845 100),(R Z5982 u68 68),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6646,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z295,Z4203,(R Z7609 u47 47),Z295⟩,⟨Z1083,(R Z5367 u90 90),Z1083,Z1083⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6815 u47 47) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4430 u106 106),Z7787,(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),Z5579,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,(R Z6337 u47 47),Z2336,Z2336⟩,⟨Z3373,Z6927,Z3373,Z3373⟩⟩,⟨⟨Z689,(R Z4659 u117 117),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5766 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2607,(R Z6493 u28 28),Z2607,Z2607⟩,⟨Z3619,Z7173,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7506,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5245,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z6012 u68 68),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6682,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4247,(R Z7647 u28 28),(R u71 Z325 71)⟩,⟨Z1118,(R (R Z5388 u90 90) u107 107),Z1118,Z1118⟩,⟨(R Z2052 u36 36),Z6188,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3120,(R (R (R Z6845 u28 28) u47 47) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z578 76),(R Z4518 u107 107),Z7851,(R u76 Z578 76)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5618 u107 107),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2449 u107 107),Z6378,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,Z6962,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R Z4715 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,(R Z5797 u107 107),Z1651,Z1651⟩,⟨Z2644,Z6526,Z2644,Z2644⟩,⟨Z3675,(R Z7248 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,Z7534,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z973 20),(R (R Z5281 u107 107) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1920 u117 117),Z6048,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6722 u68 68),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4292 u90 90),Z7703,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5510,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6244,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R Z6874 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z606,(R Z4566 u106 106),Z606,Z606⟩,⟨Z1490,Z5645,Z1490,Z1490⟩,⟨Z2490,Z6416,Z2490,Z2490⟩,⟨Z3512,Z7014,Z3512,Z3512⟩⟩,⟨⟨(R Z779 u12 12),(R Z4975 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5833 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2667 56),(R Z6566 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3729,(R Z7304 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z247,(R Z4087 u107 107),Z7584,Z247⟩,⟨Z1044,(R Z5327 u90 90),Z1044,Z1044⟩,⟨Z1954,(R Z6092 u47 47),Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z6785 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4388 u107 107),(R Z7749 u28 28),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5549 u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2254,Z6296,Z2254,Z2254⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨Z650,(R (R Z4608 u107 107) u117 117),Z650,Z650⟩,⟨(R u63 Z1557 63),Z5738,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2530,Z6452,Z2530,Z2530⟩,⟨Z3572,Z7095,Z3572,Z3572⟩⟩,⟨⟨Z800,Z5030,Z800,Z800⟩,⟨(R u100 Z1741 100),(R Z5942 u47 47),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2725,Z6597,Z2725,Z2725⟩,⟨Z3776,Z7387,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z7411,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5038 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5962 u68 68),Z1757,Z1757⟩,⟨(R Z2740 u61 61),Z6622,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z269,Z4100,(R Z7590 u28 28),Z269⟩,⟨Z1054,(R Z5341 u90 90),Z1054,Z1054⟩,⟨Z1966,Z6104,Z1966,Z1966⟩,⟨(R u121 Z2958 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4400,(R Z7757 u28 28),(R u65 Z428 65)⟩,⟨Z1210,(R Z5557 u107 107),Z1210,Z1210⟩,⟨(R u76 Z2287 76),(R Z6310 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3333,Z6901,Z3333,Z3333⟩⟩,⟨⟨Z657,Z4624,Z657,Z657⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5748 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u121 Z2548 121),Z6466,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z7102,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7482,(R u65 Z26 65)⟩,⟨Z873,(R Z5225 u106 106),Z873,Z873⟩,⟨(R u100 Z1852 100),(R (R Z5992 u28 28) u68 68),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u126 Z2816 126),Z6654,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4223,Z7623,(R u7 Z305 7)⟩,⟨(R Z1100 u30 30),(R (R Z5374 u90 90) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),Z6152,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z6822 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4443,Z7792,(R (R Z491 u90 90) u106 106)⟩,⟨(R u121 Z1280 121),Z5603,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z6350,Z2346,Z2346⟩,⟨Z3385,(R Z6936 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z700,Z4674,Z700,Z700⟩,⟨Z1637,(R Z5774 u106 106),Z1637,Z1637⟩,⟨Z2613,Z6502,Z2613,Z2613⟩,⟨Z3641,Z7203,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7517,(R u1 Z42 1)⟩,⟨Z917,(R Z5264 u117 117),Z917,Z917⟩,⟨Z1885,(R Z6022 u68 68),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6690 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),Z7678,(R u71 Z330 71)⟩,⟨Z1125,(R Z5395 u90 90),Z1125,Z1125⟩,⟨(R u100 Z2069 100),Z6208,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6851 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4530,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1461,Z5625,Z1461,Z1461⟩,⟨Z2454,(R Z6390 u47 47),Z2454,Z2454⟩,⟨Z3451,Z6976,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),Z4929,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,(R Z5805 u107 107),Z1656,Z1656⟩,⟨Z2649,(R Z6536 u28 28),Z2649,Z2649⟩,⟨Z3696,(R Z7262 u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,Z7557,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R Z5288 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1925,Z6060,Z1925,Z1925⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6751 u68 68),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4299 u90 90) u117 117),Z7725,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5515,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),(R Z6256 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z6884,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R (R Z4576 u106 106) u117 117),Z623,Z623⟩,⟨Z1499,(R (R Z5713 u106 106) u117 117),Z1499,Z1499⟩,⟨Z2502,Z6428,Z2502,Z2502⟩,⟨Z3524,Z7038,Z3524,Z3524⟩⟩,⟨⟨(R Z784 u12 12),Z4986,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1701 65),Z5845,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2675 20),Z6576,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7418,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z5049,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),(R Z5970 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2772,Z6633,Z2772,Z2772⟩⟩,⟨⟨Z288,Z4114,(R (R Z7594 u28 28) u47 47),Z288⟩,⟨(R Z1073 u117 117),(R Z5345 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R Z6806 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4406 u117 117),(R Z7762 u28 28),Z440⟩,⟨(R (R Z1231 u84 84) u120 120),Z5566,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6320,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3341,Z6919,Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4635 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5756 u106 106) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2576,Z6476,Z2576,Z2576⟩,⟨Z3596,Z7126,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z878 20),Z5236,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u100 Z1861 100),(R Z6000 u68 68),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u56 Z2826 56),(R Z6664 u47 47),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4229,Z7628,(R u7 Z317 7)⟩,⟨Z1105,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6164,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,(R Z6835 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u27 Z512 27),Z4451,(R Z7824 u47 47),(R u27 Z512 27)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5609 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z6360,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z6941,Z3412,Z3412⟩⟩,⟨⟨Z704,Z4687,Z704,Z704⟩,⟨Z1641,(R Z5781 u106 106),Z1641,Z1641⟩,⟨Z2625,Z6512,Z2625,Z2625⟩,⟨Z3647,Z7222,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7524 u28 28),(R u65 Z67 65)⟩,⟨Z956,(R Z5270 u106 106),Z956,Z956⟩,⟨Z1895,Z6030,Z1895,Z1895⟩,⟨(R u56 Z2884 56),(R Z6704 u47 47),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z334,(R (R Z4276 u90 90) u106 106),(R Z7692 u28 28),Z334⟩,⟨Z1129,(R Z5401 u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z6222 u47 47),Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z6856 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4540 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5630,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6400,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3458,(R Z6993 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4942 u90 90) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z6548 u28 28),Z2660,Z2660⟩,⟨Z3712,Z7286,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4068,Z7572,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z5296,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1937,Z6076,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z6756 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4307 u90 90),(R Z7734 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z5534,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6273,Z2204,Z2204⟩,⟨(R u126 Z3302 126),Z6888,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z631,(R Z4590 u107 107),Z631,Z631⟩,⟨(R u126 Z1541 126),(R Z5720 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2506,(R Z6438 u47 47),Z2506,Z2506⟩,⟨Z3534,Z7059,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z790 76),(R Z5016 u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1712,(R Z5858 u117 117),Z1712,Z1712⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6584,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3759,Z7326,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z7439,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5199 u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R Z5977 u68 68),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2781 62),(R Z6641 u47 47),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,(R Z4192 u90 90),(R Z7602 u47 47),Z292⟩,⟨Z1077,(R Z5350 u90 90),Z1077,Z1077⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6811 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z459,Z4415,(R (R Z7767 u28 28) u47 47),Z459⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5573 u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6330,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩,⟨⟨Z683,Z4644,Z683,Z683⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5762 u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2586,Z6488,Z2586,Z2586⟩,⟨Z3616,(R Z7149 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7501,(R u65 Z34 65)⟩,⟨Z897,Z5241,Z897,Z897⟩,⟨(R u100 (R Z1868 u68 68) 100),(R Z6006 u68 68),(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6677 u47 47),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),Z7632,(R u71 Z321 71)⟩,⟨Z1113,(R (R Z5384 u90 90) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,(R (R Z6841 u28 28) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z573 76),Z4463,Z7845,(R u76 Z573 76)⟩,⟨(R u27 Z1355 27),(R (R Z5613 u106 106) u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2429,Z6370,Z2429,Z2429⟩,⟨Z3420,Z6957,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z713 7),Z4703,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R (R Z5792 u107 107) u117 117),Z1646,Z1646⟩,⟨Z2640,(R Z6521 u47 47),Z2640,Z2640⟩,⟨Z3665,(R Z7235 u47 47),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R (R Z7528 u28 28) u47 47),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5278 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1902,Z6040,Z1902,Z1902⟩,⟨(R u56 Z2891 56),Z6710,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4286 u90 90),(R Z7696 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z6236,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),(R Z6867 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R (R Z4554 u106 106) u107 107),Z599,Z599⟩,⟨Z1484,Z5638,Z1484,Z1484⟩,⟨Z2487,(R Z6409 u28 28),Z2487,Z2487⟩,⟨Z3472,Z7003,Z3472,Z3472⟩⟩,⟨⟨Z762,Z4966,Z762,Z762⟩,⟨(R u1 Z1672 1),Z5826,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R (R Z6558 u28 28) u47 47),Z2664,Z2664⟩,⟨Z3718,Z7295,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4083 u106 106),Z7581,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z5303 u117 117),Z1032,Z1032⟩,⟨(R Z1950 u46 46),Z6084,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2950 121),(R Z6770 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4379,(R Z7740 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5544 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z6289,Z2243,Z2243⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨Z646,(R Z4603 u107 107),Z646,Z646⟩,⟨Z1553,(R Z5728 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6446,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7073,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z797 76),(R Z5024 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u36 36),Z5902,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2706 100),Z6593,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3764,Z7337,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7459,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5203 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),(R Z5984 u68 68),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2789 62),Z6648,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,Z4212,Z7611,Z296⟩,⟨Z1088,(R Z5368 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6142,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6816 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4431 u106 106),(R Z7788 u47 47),(R Z463 u12 12)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5582 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2339,(R Z6338 u47 47),Z2339,Z2339⟩,⟨Z3375,(R Z6929 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4660 u117 117),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5768 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2608,(R Z6494 u28 28),Z2608,Z2608⟩,⟨Z3620,Z7174,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7512 u28 28),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R Z5258 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,(R Z6014 u68 68),Z1873,Z1873⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6684,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R Z7650 u28 28),(R u71 Z326 71)⟩,⟨Z1119,(R Z5390 u90 90),Z1119,Z1119⟩,⟨(R u100 Z2057 100),Z6190,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3121,(R (R Z6846 u28 28) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z579 76),Z4523,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z5619 u107 107),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6380,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3441,Z6964,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R Z4716 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R (R Z5798 u107 107) u117 117),Z1652,Z1652⟩,⟨Z2645,Z6528,Z2645,Z2645⟩,⟨Z3677,(R Z7252 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,Z7537,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z974 20),(R Z5283 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1921 u117 117),Z6050,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6735 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4294 u90 90),(R Z7715 u47 47),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5511 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6245,Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R (R Z6875 u47 47) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R Z4570 u106 106),Z609,Z609⟩,⟨Z1495,(R Z5648 u117 117),Z1495,Z1495⟩,⟨Z2495,Z6418,Z2495,Z2495⟩,⟨Z3517,(R Z7024 u47 47),Z3517,Z3517⟩⟩,⟨⟨(R Z780 u12 12),(R Z4982 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z5838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z6568 u28 28),Z2668,Z2668⟩,⟨Z3733,Z7307,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z261,Z4091,Z7586,Z261⟩,⟨Z1046,(R Z5332 u90 90),Z1046,Z1046⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z6788 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4390,(R (R Z7751 u28 28) u47 47),(R u65 Z421 65)⟩,⟨(R u20 Z1193 20),(R Z5552 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6300,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4614 u107 107),Z651,Z651⟩,⟨(R u27 Z1558 27),(R Z5739 u117 117),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2535 121),(R Z6456 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7096,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z802 76),Z5031,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1744,(R Z5954 u68 68),Z1744,Z1744⟩,⟨Z2726,Z6600,Z2726,Z2726⟩,⟨Z3778,(R Z7389 u47 47),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R Z7413 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),(R Z5964 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2741 u61 61),Z6626,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z270,Z4103,(R Z7591 u28 28),Z270⟩,⟨Z1060,(R (R Z5342 u90 90) u106 106),Z1060,Z1060⟩,⟨Z1969,Z6108,Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z6797 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4403,(R Z7759 u28 28),(R u65 Z430 65)⟩,⟨Z1222,Z5561,Z1222,Z1222⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6312 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3335,Z6902,Z3335,Z3335⟩⟩,⟨⟨Z663,Z4627,Z663,Z663⟩,⟨Z1581,(R (R Z5753 u106 106) u107 107),Z1581,Z1581⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,⟨Z3593,(R Z7104 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7488,(R u65 Z27 65)⟩,⟨(R u20 Z875 20),Z5227,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1855 100),(R Z5994 u68 68),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2818 126),Z6656,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4224,(R Z7624 u47 47),(R u7 Z306 7)⟩,⟨(R Z1101 u30 30),(R (R Z5375 u90 90) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R Z6158 u47 47),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3092 u59 59) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z493,Z4446,Z7793,Z493⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5604 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2347,Z6352,Z2347,Z2347⟩,⟨Z3386,Z6937,Z3386,Z3386⟩⟩,⟨⟨Z701,Z4676,Z701,Z701⟩,⟨Z1638,(R (R Z5775 u106 106) u117 117),Z1638,Z1638⟩,⟨Z2619,Z6506,Z2619,Z2619⟩,⟨Z3642,Z7204,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7518,(R u1 Z44 1)⟩,⟨(R u27 (R u20 Z919 20) 27),Z5266,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1888,(R Z6024 u68 68),Z1888,Z1888⟩,⟨(R u56 Z2879 56),Z6694,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u90 90),(R Z7679 u47 47),(R u71 Z331 71)⟩,⟨Z1126,(R Z5397 u90 90),Z1126,Z1126⟩,⟨Z2071,Z6212,Z2071,Z2071⟩,⟨(R u126 Z3195 126),(R (R Z6853 u47 47) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4535,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1464,Z5626,Z1464,Z1464⟩,⟨Z2472,(R Z6392 u47 47),Z2472,Z2472⟩,⟨Z3452,(R Z6979 u47 47),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),Z4930,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,(R (R Z5807 u107 107) u117 117),Z1657,Z1657⟩,⟨Z2651,(R Z6538 u28 28),Z2651,Z2651⟩,⟨Z3707,(R Z7275 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4055,(R Z7561 u47 47),(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z983 20),Z5290,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1928,(R Z6062 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2935 57),(R Z6752 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4300 u90 90) u117 117),(R Z7727 u47 47),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5516,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u46 46),Z6260,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6885,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R Z4582 u106 106),Z625,Z625⟩,⟨(R u126 Z1530 126),(R Z5715 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2503,Z6430,Z2503,Z2503⟩,⟨Z3527,Z7055,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z785 76),(R Z4987 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1703 65),(R Z5848 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2677 56),Z6580,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7420 u47 47),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5052 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u36 36),(R Z5972 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6634,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z289,Z4115,(R Z7595 u28 28),Z289⟩,⟨(R Z1074 u117 117),(R Z5346 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1974,Z6120,Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z6807 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z446,(R Z4407 u117 117),(R (R Z7763 u28 28) u47 47),Z446⟩,⟨(R (R Z1233 u84 84) u120 120),Z5567,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6322,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4636 u117 117),Z679,Z679⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2581,(R Z6482 u47 47),Z2581,Z2581⟩,⟨Z3613,(R Z7132 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7494,(R u65 Z31 65)⟩,⟨(R u20 Z879 20),(R Z5238 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1865 100),(R Z6001 u68 68),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6666,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,Z7629,(R u71 Z318 71)⟩,⟨Z1106,(R (R Z5380 u90 90) u106 106),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z6168,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,(R (R Z6836 u47 47) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R Z515 u12 12),Z4452,Z7829,(R Z515 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5610 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),(R Z6362 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z6944,Z3413,Z3413⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1642,(R (R Z5784 u106 106) u117 117),Z1642,Z1642⟩,⟨Z2632,Z6514,Z2632,Z2632⟩,⟨Z3651,(R Z7224 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R Z7525 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5271 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨(R u56 Z2885 56),(R Z6705 u47 47),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4278 u90 90) u107 107),(R Z7693 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5403 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z6224 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),(R Z6857 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4546,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5632,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6404,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4943 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5819 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z6550 u28 28),Z2661,Z2661⟩,⟨Z3713,(R Z7287 u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4071,(R Z7575 u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),Z5298,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨(R u57 Z2947 57),(R Z6757 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4308 u90 90),(R Z7736 u28 28),(R Z386 u68 68)⟩,⟨(R u71 Z1171 71),Z5537,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2210 u47 47) u59 59),Z6276,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R u126 Z3303 126),Z6889,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,(R Z4594 u107 107),Z632,Z632⟩,⟨(R u126 Z1542 126),(R (R Z5721 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z6440 u47 47),Z2507,Z2507⟩,⟨Z3563,Z7063,Z3563,Z3563⟩⟩,⟨⟨Z794,(R (R Z5017 u106 106) u117 117),Z794,Z794⟩,⟨Z1720,(R Z5864 u117 117),Z1720,Z1720⟩,⟨Z2694,Z6586,Z2694,Z2694⟩,⟨Z3760,Z7327,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,Z7442,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5200 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1797 100),(R Z5978 u68 68),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6642 u47 47),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z293,Z4199,Z7603,Z293⟩,⟨Z1079,(R (R Z5363 u90 90) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6812 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z460,Z4416,(R Z7768 u28 28),Z460⟩,⟨(R u57 Z1242 57),Z5575,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2325,Z6332,Z2325,Z2325⟩,⟨Z3359,Z6925,Z3359,Z3359⟩⟩,⟨⟨Z684,Z4655,Z684,Z684⟩,⟨Z1606,(R Z5763 u106 106),Z1606,Z1606⟩,⟨Z2590,Z6490,Z2590,Z2590⟩,⟨Z3617,Z7158,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7502 u28 28),Z35⟩,⟨Z909,Z5242,Z909,Z909⟩,⟨(R u100 (R Z1869 u68 68) 100),(R Z6008 u68 68),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨(R u63 Z2836 63),(R Z6678 u47 47),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R Z7643 u28 28),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5385 u90 90) u107 107),Z1114,Z1114⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨Z3118,(R (R Z6843 u28 28) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z575 76),Z4464,(R Z7847 u47 47),(R u76 Z575 76)⟩,⟨(R u27 Z1358 27),(R Z5615 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2431,Z6374,Z2431,Z2431⟩,⟨Z3422,Z6959,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5794 u107 107),Z1649,Z1649⟩,⟨Z2642,(R Z6522 u47 47),Z2642,Z2642⟩,⟨Z3670,(R Z7238 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7529 u28 28),Z88⟩,⟨(R Z969 u91 91),(R Z5279 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1908,Z6044,Z1908,Z1908⟩,⟨(R u56 Z2894 56),Z6712,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4288 u90 90),Z7700,(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5410 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6238,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z6868 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z602,(R Z4559 u106 106),Z602,Z602⟩,⟨Z1485,(R Z5639 u117 117),Z1485,Z1485⟩,⟨Z2488,(R Z6410 u28 28),Z2488,Z2488⟩,⟨Z3475,Z7009,Z3475,Z3475⟩⟩,⟨⟨Z773,Z4971,Z773,Z773⟩,⟨(R u1 Z1675 1),(R Z5828 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,(R (R Z6560 u28 28) u47 47),Z2665,Z2665⟩,⟨Z3719,Z7298,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4084 u106 106),Z7582,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5305,Z1038,Z1038⟩,⟨Z1951,Z6086,Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z6771 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R Z7742 u28 28),(R u1 Z398 1)⟩,⟨Z1177,(R Z5546 u106 106),Z1177,Z1177⟩,⟨Z2245,Z6292,Z2245,Z2245⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨Z647,(R (R Z4606 u107 107) u117 117),Z647,Z647⟩,⟨(R u27 Z1554 27),Z5730,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2521 57),Z6448,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,Z7076,Z3569,Z3569⟩⟩,⟨⟨Z798,(R (R Z5025 u107 107) u117 117),Z798,Z798⟩,⟨(R Z1735 u36 36),Z5910,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6594,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3773,(R Z7357 u28 28),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7466,(R u65 Z23 65)⟩,⟨Z864,(R (R Z5204 u90 90) u117 117),Z864,Z864⟩,⟨(R u100 Z1847 100),(R Z5986 u68 68),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u62 Z2790 62),Z6650,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z297,(R Z4215 u106 106),Z7613,Z297⟩,⟨Z1095,(R (R Z5369 u90 90) u117 117),Z1095,Z1095⟩,⟨(R u7 Z1993 7),Z6144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6817 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4434 u107 107),Z7789,(R Z464 u12 12)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5598 u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2342,(R Z6340 u47 47),Z2342,Z2342⟩,⟨Z3376,Z6930,Z3376,Z3376⟩⟩,⟨⟨Z693,Z4666,Z693,Z693⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5769 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2610,(R Z6496 u28 28),Z2610,Z2610⟩,⟨Z3632,(R Z7185 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7513,(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5260,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1874,(R (R Z6017 u47 47) u68 68),Z1874,Z1874⟩,⟨(R (R Z2874 u117 117) u120 120),Z6685,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4260 u90 90),(R Z7651 u28 28),(R u71 Z327 71)⟩,⟨Z1121,(R Z5391 u90 90),Z1121,Z1121⟩,⟨Z2058,Z6192,Z2058,Z2058⟩,⟨Z3123,(R (R Z6847 u28 28) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z582 76),Z4524,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z5620 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2451 u127 127),Z6382,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3443,Z6965,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),Z4923,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,(R Z5800 u107 107),Z1653,Z1653⟩,⟨Z2646,Z6530,Z2646,Z2646⟩,⟨Z3689,(R Z7253 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3911 u90 90),Z7539,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),Z5285,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1922 u117 117),Z6052,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2901 56),(R Z6737 u68 68),(R u56 Z2901 56),(R u56 Z2901 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4295 u90 90),Z7717,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5512 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6248,Z2151,Z2151⟩,⟨(R u126 Z3208 126),(R (R Z6878 u47 47) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z615,(R Z4571 u106 106),Z615,Z615⟩,⟨Z1496,(R Z5710 u106 106),Z1496,Z1496⟩,⟨Z2498,Z6422,Z2498,Z2498⟩,⟨Z3519,Z7027,Z3519,Z3519⟩⟩,⟨⟨(R Z781 u12 12),Z4983,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5839 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2670 20),Z6570,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3735,Z7308,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z265,Z4092,Z7587,Z265⟩,⟨Z1047,(R Z5333 u90 90),Z1047,Z1047⟩,⟨Z1959,Z6098,Z1959,Z1959⟩,⟨(R u121 Z2955 121),(R Z6791 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4391,(R Z7752 u28 28),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5553 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6304,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3323,(R Z6898 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z652,(R Z4615 u107 107),Z652,Z652⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5741,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z803 76),(R Z5032 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1750 100),(R Z5956 u68 68),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2731,Z6604,Z2731,Z2731⟩,⟨Z3780,Z7400,Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38754 ok38754)
