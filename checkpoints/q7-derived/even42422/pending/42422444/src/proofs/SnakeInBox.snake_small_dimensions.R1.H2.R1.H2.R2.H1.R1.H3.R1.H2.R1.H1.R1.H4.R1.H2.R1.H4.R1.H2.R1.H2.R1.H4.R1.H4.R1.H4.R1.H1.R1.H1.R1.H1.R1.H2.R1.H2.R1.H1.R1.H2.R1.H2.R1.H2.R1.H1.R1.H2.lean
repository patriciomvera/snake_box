import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35486 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235524636) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 918828887084318764) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 138004682506272) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407076245678) (lf 7010438369321756573716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 109960827576454) (lf 9329000500) (lf 109960827576454) (lf 109960827576454)) (node (lf 59926403964965) (lf 900819985864540214) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 1130525565414785092) (lf 16040714443) (lf 16040714443)) (node (lf 7986733119) (lf 7010483406417541988374) (lf 7986733119) (lf 7986733119))) (node (node (lf 11879456909) (lf 954848888546983964) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1008916274808094792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 828747002958528520) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 882793493800976416) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 3892740136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 1130512367516958732) (lf 14161584323) (lf 14161584323)) (node (lf 129757540286628) (lf 130851011231752) (lf 129757540286628) (lf 129757540286628)) (node (lf 3539285) (lf 1071984266072358954) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138823) (lf 9060122664) (lf 1138823) (lf 1138823)) (node (lf 29139809902597) (lf 8043735273822407524396) (lf 29139809902597) (lf 29139809902597)) (node (lf 50032947060803) (lf 1130512369261789222) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 8560009907512451268628) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 100062672109579) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 918834386655871030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322191048) (lf 138004279394392) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 981870486713958428) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 981901274113589332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 7674584199774221926408) (lf 6510338139) (lf 6510338139)) (node (lf 3424565) (lf 8560081973902582349860) (lf 3424565) (lf 3424565))) (node (node (lf 1279038238836817932) (lf 1116992771199516712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 1130514567077117972) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408231) (lf 1044939579503476798) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 94567060111404) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 100062672109620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 138004682588202) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7674593213570546450452) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 918844284206678088) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1117002666804314170) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 5682263782215928414216) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 828750302701420570) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 85769020981276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341791) (lf 138001460928574) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315872) (lf 765686709349597192) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 8560081975002093977638) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 981896874993221672) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 137998776336406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274537) (lf 720652912099065868) (lf 7047274537) (lf 7047274537)) (node (lf 3391859) (lf 127555697705048) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 94567328989228) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1117004865827602484) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 138003608961118) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1693419988264583256) (lf 855765298966937620) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 1117012562409111559) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 123152416636986) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 5682272789415183171592) (lf 14161600663) (lf 14161600663)) (node (lf 3277083) (lf 828753601639006240) (lf 3277083) (lf 3277083))) (node (node (lf 5972877321) (lf 8486511165991677591580) (lf 5972877321) (lf 5972877321)) (node (lf 12416589985) (lf 1130512367248523272) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 1044936277747367944) (lf 1859779) (lf 1859779)) (node (lf 3162443) (lf 1071964474594328614) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 94561892728876) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 137999044771866) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630362445917470762) (lf 1044936278015803404) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3473789) (lf 936857580050448454) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 155659) (lf 900805696441352220) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 1116987273641410604) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 138001058660388) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317388120112) (lf 6051225691885624573972) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 221195) (lf 100064886734902) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 1008906378532044854) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 138001997561926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25636356158) (lf 738672808166719510) (lf 25636356158) (lf 25636356158))) (node (node (lf 14026940553) (lf 1116978477548240924) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 8265096220299510841420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 6493974564656153624584) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 6494001601647080685604) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 119852807651368) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 1130525561656688652) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 5903624713299868942348) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 130854233178160) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 109960223064104) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 981879283881033772) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1130525563401519142) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 6493992585651732906004) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 109960223064122) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 954863183674900534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 5460866824533992112136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3547567) (lf 855766398478565398) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 819740897981153308) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 9150593983432754987092) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 6272640657369000624136) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 130854233079844) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 119852807700520) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963909) (lf 138004682407956) (lf 13758963909) (lf 13758963909)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 936856486981271620) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 94561892663303) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 7114014772) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531337228) (lf 1130514568956166192) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974951) (lf 6494019607249497178132) (lf 974951) (lf 974951))) (node (node (lf 1187979) (lf 1008916277022687304) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 112157300195386) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623812) (lf 6272559592575707807752) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260687) (lf 828753601236353050) (lf 3260687) (lf 3260687))) (node (node (lf 116558702747780) (lf 8265042150715703230492) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015575691422) (lf 1130480481410842632) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490641) (lf 7305703361494888349704) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 891813892429758502) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 1008922871206674472) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 1130491477735243802) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 8560027917512914272268) (lf 8121032777) (lf 8121032777)) (node (lf 3408249) (lf 8191291221909447508030) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 100064886702132) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 116555346772020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1130511271360757822) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315186360) (lf 882786896731209748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 136347495776314) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104774) (lf 6272568599774962565128) (lf 135254830104774) (lf 135254830104774)) (node (lf 3440925) (lf 7305703374689027883040) (lf 3440925) (lf 3440925))) (node (node (lf 5972959241) (lf 94561490010152) (lf 5972959241) (lf 5972959241)) (node (lf 855787295642878112) (lf 1130525561388253192) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15906709731) (lf 7305793433487435923464) (lf 15906709731) (lf 15906709731)) (node (lf 3440973) (lf 936839987864404006) (lf 3440973) (lf 3440973))) (node (node (lf 6509830175) (lf 981879282806980652) (lf 6509830175) (lf 6509830175)) (node (lf 48933703852101) (lf 1130493677161185312) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742797) (lf 7674728317161321299980) (lf 7315742797) (lf 7315742797)) (node (lf 3383707) (lf 999907975236354118) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 900814490588217388) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 1130517866685792292) (lf 128107132035209) (lf 128107132035209)) (node (lf 974965) (lf 693635712381304852) (lf 974965) (lf 974965))) (node (node (lf 1269899) (lf 954863185889493046) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 7822320307239519846454) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448841) (lf 138002265997386) (lf 5436448841) (lf 5436448841)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252833928) (lf 7379472334386467536924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505339063) (lf 8486484170782192386124) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558295504352788506) (lf 7305631303900850290696) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 136347495333928) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 6493920523659648335884) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 1044931877553242160) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 116557561364520) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 9150620983040286703660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 1130507971483648042) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 738671708655091732) (lf 2056371) (lf 2056371))) (node (node (lf 112711552966797) (lf 119855827861562) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 9150566945342316298294) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 6051162634893771505672) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 7674737329858134196246) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 8043600157037493141532) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 1008926170412744794) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 891802892078989348) (lf 3522871) (lf 3522871))) (node (node (lf 720662262378037388) (lf 918844280247222312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 1130494776001740822) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266394278) (lf 6125012663782550487052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539307) (lf 108863999901766) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 918828891312324652) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1008916274136809524) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 1130531061630828592) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040055) (lf 7010555462912068419604) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 981896878281670732) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1035944469373550650) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 7231790284410349322248) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227927) (lf 101165405241370) (lf 3227927) (lf 3227927))) (node (node (lf 12282159251) (lf 8486421093999130017820) (lf 12282159251) (lf 12282159251)) (node (lf 12819308721) (lf 1130491476527284232) (lf 12819308721) (lf 12819308721)) (node (lf 140752589668560) (lf 1071953477464621064) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 119853881704488) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 1130496975293464602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 765688908372852748) (lf 16712016103) (lf 16712016103)) (node (lf 3506553) (lf 891820484265033796) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2751537157) (lf 116557292929076) (lf 2751537157) (lf 2751537157)) (node (lf 783720904639398026) (lf 119853881704500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 138001460691006) (lf 6375989323) (lf 6375989323)) (node (lf 25502318700) (lf 936830092259754004) (lf 25502318700) (lf 25502318700))) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 2214731785) (lf 2214731785)) (node (lf 29140480991253) (lf 9150503904843137646664) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254830006422) (lf 7231799291609604079624) (lf 135254830006422) (lf 135254830006422)) (node (lf 3293473) (lf 936849888300892192) (lf 3293473) (lf 3293473))) (node (node (lf 32437673631771) (lf 918828887084204072) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153025970560958624) (lf 1130485979237498892) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 15235326117) (lf 891787498916200456) (lf 15235326117) (lf 15235326117)) (node (lf 3211601) (lf 1071984265803923494) (lf 3211601) (lf 3211601))) (node (node (lf 10805829789) (lf 819749694074175532) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 138001058627616) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1071984264059093004) (lf 7315497005) (lf 7315497005)) (node (lf 3506559) (lf 1071984268219842634) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 94560953106439) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044945627757707400) (lf 1130500274633703462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 24740152582149) (lf 1035927978913873974) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 9150485880549023481910) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 138002668650576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619))) (node (node (lf 3422773267) (lf 774704904928591900) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 1008918473831350348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 6272631650169745866760) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244337) (lf 8560054952304818077732) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 954863182198259752) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868501719538221060) (lf 1130500273425743892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777095) (lf 7305577262904345001996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473761) (lf 891817192172601406) (lf 3473761) (lf 3473761)))) (node (node (node (lf 872488965) (lf 9060565032) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 954863182198259764) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 1130517867088445482) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1126035161941164210) (lf 7010510426915794632724) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7527046286980976582794) (lf 9060565050) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 954873077803057210) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 7305541231908302716936) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 1044917583902081046) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 900805692213379100) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 1117015860944126048) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 1071947979906400264) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 1071984265669705764) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413179532) (lf 1035937872303685672) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7822338331541218279556) (lf 1130507970141470742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 6051252709085342334988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441009) (lf 1044946176573243466) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221666949) (lf 1008900883591462956) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 981896874993221684) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 138001998348358) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023607) (lf 909828289731313684) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 1008922874092453972) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 1035947767908483130) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112082825364) (lf 666607517547266056) (lf 117112082825364) (lf 117112082825364)) (node (lf 3490073) (lf 6125057710773940551712) (lf 3490073) (lf 3490073))) (node (node (lf 1543675913) (lf 954848890023739420) (lf 1543675913) (lf 1543675913)) (node (lf 17248542897) (lf 1130500272620437512) (lf 17248542897) (lf 17248542897)) (node (lf 140752589553824) (lf 909828288926007304) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342663) (lf 8560145025396877279270) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 1117015860944044072) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 1130511268944838682) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 855785093665898508) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375485) (lf 999906875724726340) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79174032212100) (lf 123154631229492) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 1117015860944044084) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1130512371275055172) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 1071984264595963924) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 819740897712603164) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461588500) (lf 9150539933640156676168) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510288981) (lf 8559964864919107715080) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 7674701306558673305632) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 1035922479140667432) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1130494775330652172) (lf 5033730115) (lf 5033730115)) (node (lf 15906414757) (lf 936823495189987336) (lf 15906414757) (lf 15906414757)) (node (lf 3391829) (lf 8560081977201117233194) (lf 3391829) (lf 3391829))) (node (node (lf 123705863938193) (lf 8043600165833586163756) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745161) (lf 1130517866417356832) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040902862) (lf 6124994653782087483412) (lf 16040902862) (lf 16040902862)) (node (lf 85771235426332) (lf 1071984268622495824) (lf 85771235426332) (lf 85771235426332)))))) (node (node (node (node (node (lf 155653) (lf 819740903148535836) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 981879282807029804) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407076245678) (lf 7305586274501646270484) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 109960827576452) (lf 136348502523956) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926403964941) (lf 918834384642457654) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 138004682801220) (lf 14966972615) (lf 14966972615)) (node (lf 25636552798) (lf 720658409657204758) (lf 25636552798) (lf 25636552798))) (node (node (lf 14026940557) (lf 1008892084880736284) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 9150593976835685220424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 693629115311538184) (lf 6510288969) (lf 6510288969)) (node (lf 3326247) (lf 891800693055733792) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 109955995041832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 129757942939812) (lf 1071984263790657544) (lf 129757942939812) (lf 129757942939812)) (node (lf 3359067) (lf 909828291610361904) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 9328558120) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 8265096202707324796972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 1130514568285077542) (lf 58829979623499) (lf 58829979623499)) (node (lf 13651122103079349665842) (lf 1071944682176774164) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 86321394720901) (lf 100064887128118) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 9150503894947532996662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8265082710607389065360) (lf 16846274648) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 101165136805910) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1035913683047710748) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 9150566961834990714964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 738665111585325064) (lf 6376087631) (lf 6376087631)) (node (lf 3473717) (lf 1071953479343669284) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305586188) (lf 109955995090984) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13758931139) (lf 1130517865612050452) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526567) (lf 8559955859918876213260) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424615) (lf 130854635896894) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630618117) (lf 94567328546860) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1116992771199516724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 1130507971886301232) (lf 44535388872717) (lf 44535388872717)) (node (lf 991351) (lf 747678907909849108) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 918844284475113544) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 981896874993221690) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747794) (lf 1116978477548388380) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732412989545260630046) (lf 138001997799494) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457250336) (lf 8560054936911655288840) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 1071953479477887014) (lf 3309887) (lf 3309887))) (node (node (lf 6375612447) (lf 1008918473160097832) (lf 6375612447) (lf 6375612447)) (node (lf 12027736542807803314182) (lf 1130525562327777302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755017) (lf 8191075021639542636556) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473779) (lf 1044957171689521246) (lf 3473779) (lf 3473779)))) (node (node (node (lf 319495) (lf 1116987274648551468) (lf 319495) (lf 319495)) (node (lf 32438747488291) (lf 981901273039798324) (lf 32438747488291) (lf 32438747488291)) (node (lf 1062962225558880396) (lf 138004280049768) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988130267224) (lf 8560145015501272629268) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1117015860944044090) (lf 3691421747) (lf 3691421747)) (node (lf 16577716423) (lf 5903633718300100444168) (lf 16577716423) (lf 16577716423)) (node (lf 3293467) (lf 1071947981517013024) (lf 3293467) (lf 3293467))) (node (node (lf 2214764553) (lf 1008892085552283676) (lf 2214764553) (lf 2214764553)) (node (lf 17248493745) (lf 1130514566271811592) (lf 17248493745) (lf 17248493745)) (node (lf 1859747) (lf 130854232850440) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 900814488306352172) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 1130525562596212762) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630362445917274154) (lf 130854232883212) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3506557) (lf 8191291226307494019142) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 900805696709787676) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 1130507971080994852) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317387923504) (lf 6125012668180596998164) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 352267) (lf 900819990092513334) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 1035927976698921014) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 1130525565549002822) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 828753600967917590) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879587985) (lf 774704901304713244) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 8486457149184428113996) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 828750301493461000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 123151745187880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 138004682342412) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 6051198665889813790732) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 855780692129726512) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 109960491499560) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 138004682555430) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 828752501322055700) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 109960491499578) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 8265123229802647207990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229187940496) (lf 5534653800828964536328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 8560145016600784257046) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 7379517370382741323804) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 1035944469642133588) (lf 16644513974) (lf 16644513974)) (node (lf 15101321423) (lf 6494001586253917896712) (lf 15101321423) (lf 15101321423)) (node (lf 3408183) (lf 855774095059959844) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186389) (lf 123151745237032) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295834821) (lf 1130488178931875862) (lf 14295834821) (lf 14295834821)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 107764488273988) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 94567328596012) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 136347495383092) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1130517867491098672) (lf 114912724082885) (lf 114912724082885)) (node (lf 974903) (lf 828755799856988180) (lf 974903) (lf 974903))) (node (node (lf 1187975) (lf 1035937874518523976) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1117004865827602490) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623764) (lf 6493920521460625080328) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293455) (lf 828755800259641370) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 900805694495195164) (lf 1237015) (lf 1237015)) (node (lf 12819341497) (lf 1130484879457419272) (lf 12819341497) (lf 12819341497)) (node (lf 123710025113761) (lf 7453277314084833198088) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195205) (lf 909828290939273254) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 1035944469373550632) (lf 4228112407) (lf 4228112407)) (node (lf 15503794375) (lf 1130493676758532122) (lf 15503794375) (lf 15503794375)) (node (lf 8121032745) (lf 6272640659568023879692) (lf 8121032745) (lf 8121032745)) (node (lf 3424633) (lf 999903577189843006) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 9328607284) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 1117009263874179124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1130512370872401982) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477880) (lf 891794095985967124) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 7822338331533634011208) (lf 12282388643) (lf 12282388643)) (node (lf 122059885166742) (lf 6493929528659879837704) (lf 122059885166742) (lf 122059885166742)) (node (lf 3490077) (lf 7674638256163890004000) (lf 3490077) (lf 3490077))) (node (node (lf 1261025489326342152) (lf 819749693805658152) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1153025970829459632) (lf 1130531058946473992) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 15638225093) (lf 7674728314962298044424) (lf 15638225093) (lf 15638225093)) (node (lf 3457357) (lf 1071971071664193574) (lf 3457357) (lf 3457357))) (node (node (lf 2214830097) (lf 1008900880973856812) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874309) (lf 1130494776672829472) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 882782498684698636) (lf 7315742765) (lf 7315742765)) (node (lf 3408255) (lf 1044943972181147718) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 981870490002604060) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 9150485875051465343020) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747652) (lf 1130525563267301412) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 958563) (lf 1071941383641841684) (lf 958563) (lf 958563))) (node (node (lf 1400971) (lf 981884783653765174) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 8265042165009354391606) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223437) (lf 1130525565817438282) (lf 6510223437) (lf 6510223437)) (node (lf 3187075) (lf 765694405930991638) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 981896876067078220) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 7674566185375712411656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522861) (lf 1071947981785448484) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 100059450884136) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1130493676355878932) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 828743704692031500) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 130853695586352) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 123154362794024) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1116987273641803820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 1130511270018580522) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 8191093040436098662420) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 119856096297018) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 8486511180285328752694) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 6124949611188743929864) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 891795195497594902) (lf 3260681) (lf 3260681))) (node (node (lf 3557007381) (lf 8264961085922410414108) (lf 3557007381) (lf 3557007381)) (node (lf 1414162721943142426) (lf 9150593986731289870426) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 7674593206973476683784) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 936838888352776228) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228692) (lf 954873077803057192) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 117111747289221) (lf 1130496975025029142) (lf 117111747289221) (lf 117111747289221)) (node (lf 8781695141208057757862) (lf 828747003226963980) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3285391) (lf 1044943977549987910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 954857688062918700) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1035937872303685684) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 130853695823920) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 792714904183635988) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 112159515033676) (lf 1302667) (lf 1302667)) (node (lf 3288719401) (lf 116555346772026) (lf 3288719401) (lf 3288719401)) (node (lf 14295908548) (lf 7305577260705321746440) (lf 14295908548) (lf 14295908548)) (node (lf 3277079) (lf 1044936278955327514) (lf 3277079) (lf 3277079))) (node (node (lf 12282224791) (lf 918820093004709916) (lf 12282224791) (lf 12282224791)) (node (lf 12819308705) (lf 1130493675550572552) (lf 12819308705) (lf 12819308705)) (node (lf 123709957996704) (lf 855785093397463048) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227975) (lf 1044936279760633894) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 1117012562409111592) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1130500273828397082) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8560054939110678544396) (lf 15638257865) (lf 15638257865)) (node (lf 3539321) (lf 8191246189211708604484) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2751602697) (lf 116557561364532) (lf 2751602697) (lf 2751602697)) (node (lf 95669055742090) (lf 1117012562409111604) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 1130525565012131902) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 999880487445659668) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 136348770959466) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703204) (lf 8265096218100487585864) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568218308758) (lf 7305586267904576503816) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178789) (lf 101165807894560) (lf 3178789) (lf 3178789))) (node (node (lf 50029725442067) (lf 954857684640038952) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153024871049330848) (lf 1130488178260787212) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 15906709701) (lf 8560181037701221892104) (lf 15906709701) (lf 15906709701)) (node (lf 3244369) (lf 7674638261661448142890) (lf 3244369) (lf 3244369))) (node (node (lf 123705863954589) (lf 7379517379178834346028) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333810761) (lf 1130507970812559392) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941709) (lf 5682272796012252938260) (lf 1941709) (lf 1941709)) (node (lf 9060024331) (lf 999913472794493008) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1204357) (lf 94567060045864) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8486421102795223040044) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747592) (lf 138001058676774) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974899) (lf 7010483405318030360596) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 1035927979182309430) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 7822338321638029361206) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 1130525566220091472) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260675) (lf 792716003695263766) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 9150359765465805717532) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 9150593979034708475980) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 6493992579054663139336) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309873) (lf 828759099465662500) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 1008906378532012072) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918762827780) (lf 138001058529300) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131407277777063) (lf 7453151215494289850380) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 909831590682116158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 9329000488) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 981884780365135924) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 138000118513706) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 7231871355800711905300) (lf 991349) (lf 991349))) (node (node (lf 7527046286980775231620) (lf 9329000506) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 981894675969933370) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 7453115184498247565320) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 130851950755862) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 918820090991296540) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1117019159479009382) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 6494019600652427411464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 828755801064947750) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 109958276907048) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6125039685380314759180) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 114361558040656) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221798021) (lf 1008900883859898412) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929636) (lf 1008918473160097844) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323533) (lf 138002266783818) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 101165002588180) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 116557561544788) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 119853881704506) (lf 11879702701) (lf 11879702701)) (node (lf 14295793812) (lf 8191020976244990836744) (lf 14295793812) (lf 14295793812)) (node (lf 3162395) (lf 6493992592248802672672) (lf 3162395) (lf 3162395))) (node (node (lf 5972877333) (lf 9150539909450900865052) (lf 5972877333) (lf 5972877333)) (node (lf 12685090993) (lf 138001058430984) (lf 12685090993) (lf 12685090993)) (node (lf 1859683) (lf 936849886690279432) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 7305793449980110340134) (lf 3408201) (lf 3408201))) (node (node (lf 12819095707) (lf 126450951569448) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1130512368456482842) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 882806691430170636) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391869) (lf 1044942872669519940) (lf 3391869) (lf 3391869)))) (node (node (node (lf 900799099506311300) (lf 126452897726516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 126450951569460) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1130514570298343492) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 828747003898052630) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 85765799608348) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 8486484168583169130568) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1071939183813246984) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 855771896036704288) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 94565113888808) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1130496974353940492) (lf 5033746499) (lf 5033746499)) (node (lf 129757943185604) (lf 8560226073697495678984) (lf 129757943185604) (lf 129757943185604)) (node (lf 3424597) (lf 909828291207708714) (lf 3424597) (lf 3424597))) (node (node (lf 15100813469) (lf 8264961094718503436332) (lf 15100813469) (lf 15100813469)) (node (lf 99135754527527676485877828) (lf 137999447425056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040902830) (lf 6272568606372032331796) (lf 16040902830) (lf 16040902830)) (node (lf 774704906874748956) (lf 130857453813848) (lf 774704906874748956) (lf 774704906874748956)))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1008900880973905964) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 1130496975964553252) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 675621313871790100) (lf 7047094321) (lf 7047094321))) (node (node (lf 1138699) (lf 136348770959412) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 954863182198292534) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (node (lf 25636552766) (lf 6272631657866327261206) (lf 25636552766) (lf 25636552766))) (node (node (lf 10805715081) (lf 1035913683047612444) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503480342) (lf 1117002666804592712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 6051252706886319079432) (lf 8120967257) (lf 8120967257)) (node (lf 3408169) (lf 1044923081460219936) (lf 3408169) (lf 3408169))) (node (node (lf 120407194837147) (lf 112155286732840) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 1130517865075179532) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 101166881636400) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 100064886702120) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 954857686116761644) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979639883) (lf 1130517866820010022) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 6125057704176870785044) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 1116992772206690358) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 8265096208204882935862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 941365585509941392) (lf 138004683014238) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3482023) (lf 1044936278686892054) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 85769020932124) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8486511196778003169364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 8560027915313891016712) (lf 6376087583) (lf 6376087583)) (node (lf 3506485) (lf 101166076330020) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397525) (lf 112155286781992) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 137998642118676) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1071938084570038284) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 891820490707484740) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 819749699241558060) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 116553870164020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386436) (lf 1130511270421233712) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147495) (lf 8191102047635353419796) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 954873081225707592) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1008918473160097850) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 6051198663690790535176) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 720660608680460314) (lf 3211535) (lf 3211535))) (node (node (lf 116558232961156) (lf 7822320292945868685340) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292335) (lf 138002668888144) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738332016672) (lf 828759097586614280) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 112157300195368) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 1130531059885998102) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500754985) (lf 7674584201973245181964) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 130857454469224) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 1008922871206674484) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027648652) (lf 15973417077) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303956185273) (lf 7453367392674450538516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 126450951569466) (lf 3959857203) (lf 3959857203)) (node (lf 14966907031) (lf 6051207670890045292552) (lf 14966907031) (lf 14966907031)) (node (lf 3375389) (lf 7010555469509138186272) (lf 3375389) (lf 3375389))) (node (node (lf 5972959253) (lf 1035913683316555804) (lf 5972959253) (lf 5972959253)) (node (lf 17248493729) (lf 1130517864806744072) (lf 17248493729) (lf 17248493729)) (node (lf 15504007363) (lf 855758701897170952) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 891803991590617126) (lf 3342667) (lf 3342667))) (node (node (lf 8191210140627843104918) (lf 918828887084269612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964745) (lf 1130531060154433562) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 855760900920426508) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 8560226107782356140102) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 918820095219302428) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 1130512369127571492) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317119488048) (lf 828747003763834900) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 614411) (lf 900819990360948790) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 100062672142390) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 138004682817606) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105593) (lf 747680007421476886) (lf 2105593) (lf 2105593))) (node (node (lf 14027071633) (lf 6715389547731715719196) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 954875278302806092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 7010483398720960593928) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 7674593222366639472676) (lf 3260715) (lf 3260715))) (node (node (lf 981871590655615114) (lf 126450682724392) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235375299) (lf 1130485979774369812) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238713586335814) (lf 6124985642184786214924) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3277151) (lf 8560145030894435418160) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 112159514787880) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1008900881645305900) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1130500274902138922) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 7010501419716539875348) (lf 2056419) (lf 2056419))) (node (node (lf 112710479093893) (lf 112159514787898) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 8486484158687564480566) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 7527091322972686172188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 9150621005030519259220) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 828753600028393480) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 8560145024297365651492) (lf 3424567) (lf 3424567))) (node (node (lf 88521223348365) (lf 7114014760) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853765) (lf 1130491477466808342) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 675616915825278988) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 1044942878038360132) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 900814492534374444) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 918844280247222324) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 138000521166896) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 1071950179734994964) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1117002667811340360) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 981901273039798330) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 828743704423596040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326223) (lf 909828290133966874) (lf 3326223) (lf 3326223))) (node (node (lf 3691241495) (lf 9150485866255372320796) (lf 3691241495) (lf 3691241495)) (node (lf 12819341489) (lf 1130485978969063432) (lf 12819341489) (lf 12819341489)) (node (lf 141302345490593) (lf 792708307113869320) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227973) (lf 936849888703545382) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 116555346772008) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 1130494776270176282) (lf 15503777987) (lf 15503777987)) (node (lf 7047028777) (lf 828753600296828940) (lf 7047028777) (lf 7047028777)) (node (lf 3449251) (lf 1044939574134636606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 109960223064116) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 1008926169741606964) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 1130514569895690302) (lf 6376005711) (lf 6376005711)) (node (lf 136905708339384) (lf 7674755343157132083220) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 8486421118188385828936) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104726) (lf 828744803935240200) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211553) (lf 792721501253402656) (lf 3211553) (lf 3211553))) (node (node (lf 1261056276323008520) (lf 94561892663336) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1153025970829459616) (lf 138004682309640) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 15638225061) (lf 882780299661443080) (lf 15638225061) (lf 15638225061)) (node (lf 3490125) (lf 1044926379995103270) (lf 3490125) (lf 3490125))) (node (node (lf 6509830173) (lf 94565113954348) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 1130496975696117792) (lf 44535120437257) (lf 44535120437257)) (node (lf 893005) (lf 1044912086343942156) (lf 893005) (lf 893005)) (node (lf 3441023) (lf 1071984267951407174) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 138004682539044) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 958515) (lf 6051252713483388846100) (lf 958515) (lf 958515))) (node (node (lf 1663115) (lf 1008906381149601846) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8486403093894271664182) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 1130531063375659082) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 7231916392896497319958) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 9150566957436944203852) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 720650713075810312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 7674611236765148987428) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 900819985864507432) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 1130494775867523092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7010429357724455305228) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 1071984266475012144) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 123154631229480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 900819985864507444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300426) (lf 1130512369530224682) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 7526974222789667537028) (lf 123154631229498) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1008906379203444790) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 936831191771381782) (lf 3326217) (lf 3326217))) (node (node (lf 5704491029) (lf 8486322014807327686684) (lf 5704491029) (lf 5704491029)) (node (lf 1548461) (lf 1117012562409242714) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 747672310840082440) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 1044925280483475492) (lf 3391803) (lf 3391803))) (node (node (lf 846764701413228684) (lf 981894675969933352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13758931077) (lf 1130500273559961622) (lf 13758931077) (lf 13758931077)) (node (lf 9076843046387410583718) (lf 7010456379322219577356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375473) (lf 130855172767814) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221601413) (lf 954857688331354156) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 109958276907060) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 138004682637360) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 1071953478269927444) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 26941055115281) (lf 1117009263874179130) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295908500) (lf 7453151213295266594824) (lf 14295908500) (lf 14295908500)) (node (lf 3293463) (lf 855768597501820954) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 8265096193911231774748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248542905) (lf 1130494775062216712) (lf 17248542905) (lf 17248542905)) (node (lf 140752589668512) (lf 882806691161735176) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260743) (lf 130854233096230) (lf 3260743) (lf 3260743))) (node (node (lf 12819112095) (lf 1035951066443415592) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 138001058578458) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 792710506137124876) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 909834882774548548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899282953) (lf 119856096297012) (lf 4899282953) (lf 4899282953)) (node (lf 94569476931722) (lf 1035951066443415604) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 1130531062570352702) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 1044916484390453268) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 774704900767809564) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703188) (lf 8486457146985404858440) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 7674521149379438624776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 1044936279357980704) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 981879282806915112) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1130491476795719692) (lf 1597507) (lf 1597507)) (node (lf 15906709669) (lf 1071965572092706824) (lf 15906709669) (lf 15906709669)) (node (lf 3342673) (lf 792726998811541546) (lf 3342673) (lf 3342673))) (node (node (lf 15100813471) (lf 7527091331768779194412) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852041) (lf 1130512368859136032) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941677) (lf 5903633724897170210836) (lf 1941677) (lf 1941677)) (node (lf 94567060045835) (lf 1044949469739286608) (lf 94567060045835) (lf 94567060045835))))) (node (node (node (node (lf 1335429) (lf 94560953106443) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 918828889097732140) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 1130507971215212582) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 720657310145576980) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 100062672109575) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 8043699250522946633782) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 1044949470611832912) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293443) (lf 855785094336987158) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 819740897712701468) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117004865827848268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 828752500516749320) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375413) (lf 7674638258362913259556) (lf 3375413) (lf 3375413))) (node (node (lf 10477894764999764770828) (lf 1035927976698888232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 117111478853827) (lf 1130507970007253012) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288199) (lf 7674512144379207122956) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 936853188446388286) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1008906378532012084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1130525563669954602) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 7305658332095684329492) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 136348502523962) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 1008916274136809530) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 630578720528236552) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 6051252716781923729434) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670533) (lf 981870486714007580) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 137997837049864) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 828755799051681800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211583) (lf 828759099599880230) (lf 3211583) (lf 3211583))) (node (node (lf 2214846491) (lf 1117002666804314152) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 1130514567211335702) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032807) (lf 6493974566855176880140) (lf 8121032807) (lf 8121032807)) (node (lf 3482023) (lf 999913478834339920) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 1035922481355735084) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 1035940071326974004) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062963875027697860) (lf 114361558278224) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13872496543863466164312) (lf 1044936278552674324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 1117012562409111610) (lf 11879686289) (lf 11879686289)) (node (lf 14967005383) (lf 8559955857719852957704) (lf 14967005383) (lf 14967005383)) (node (lf 3195163) (lf 738678305724858400) (lf 3195163) (lf 3195163))) (node (node (lf 2214780937) (lf 981870487788011548) (lf 2214780937) (lf 2214780937)) (node (lf 12685090977) (lf 1130507969201946632) (lf 12685090977) (lf 12685090977)) (node (lf 7181492323) (lf 101164197281800) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 7674728331454972461094) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 136347495776296) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 1130514567479771162) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 909828289194442764) (lf 58830516477995) (lf 58830516477995)) (node (lf 3416479) (lf 1071984267817189444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900799099506311300) (lf 126453166161972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1117019159478976564) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1130517868833275972) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 693636811892932630) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 900805692213231644) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 9150566955237920948296) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 5903651732698609958920) (lf 5973385289) (lf 5973385289)) (node (lf 3227943) (lf 8191210140623480274976) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 1130500272888872972) (lf 13356277955) (lf 13356277955)) (node (lf 129757943185572) (lf 1071971069650927624) (lf 129757943185572) (lf 129757943185572)) (node (lf 3473749) (lf 882798991359115306) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837821505680) (lf 819749697295401004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99135754527527676485861384) (lf 1130525562998865952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407076245678) (lf 6493929535256949604372) (lf 131407076245678) (lf 131407076245678)) (lf 774704907143184412))))) (node (node (node (node (node (lf 548869) (lf 85771235573788) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 94565114003500) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 1130500274499485732) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317388120144) (lf 1071939184618553364) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 106507) (lf 100059450884103) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 981884780365168694) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 1130517868967493702) (lf 16040845519) (lf 16040845519)) (node (lf 210014640521278) (lf 6493992586751244533782) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11879456905) (lf 85769020833820) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 8043735291414593568844) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 6125039683181291503624) (lf 8120901705) (lf 8120901705)) (node (lf 3457321) (lf 1071984265401270304) (lf 3457321) (lf 3457321))) (node (node (lf 120407060603027) (lf 116553870114856) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 137998105247756) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 1044936280431722544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 9328607272) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 9150539918246993887276) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 137999850078246) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 6272631656766815633428) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 1116992772475125814) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 8486457137089800208438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322190992) (lf 138004683096168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 130854232965142) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 1116978477548339228) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1008922871877861460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 1071946880394756104) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 1044936279626416164) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397517) (lf 116553870164008) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747322053) (lf 1130525562193559572) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941383) (lf 6051207673089068548108) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539303) (lf 909834889216999492) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630814725) (lf 819749699509993516) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 123151745237044) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386380) (lf 1130512369932877872) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147447) (lf 1071947980711706644) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 1008916276754251848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1035940071326974010) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 6124985639985762959368) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 8191075029336124031002) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 8043681221830785957916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292319) (lf 16846274677) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401054597152) (lf 7010555456314998652936) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1117004865827602472) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 138004682424342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273269289) (lf 738667310608580620) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375481) (lf 936853182003937342) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122439) (lf 100064618266676) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1035944469373550644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 16846274744) (lf 1695823) (lf 1695823)) (node (lf 140754200477928) (lf 7674728321559367811092) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1187857) (lf 123154362876000) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 1117019159478976570) (lf 3557187603) (lf 3557187603)) (node (lf 16577716375) (lf 6124994647185017716744) (lf 16577716375) (lf 16577716375)) (node (lf 3391773) (lf 7231916398394055458848) (lf 3391773) (lf 3391773))) (node (node (lf 5972860937) (lf 1116978477548781596) (lf 5972860937) (lf 5972860937)) (node (lf 17248428193) (lf 137997836812296) (lf 17248428193) (lf 17248428193)) (node (lf 15504007331) (lf 8560145008904202862600) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 1071967773129261094) (lf 3391821) (lf 3391821))) (node (node (lf 1318945) (lf 954857684640104492) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 138004682457114) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 8560145011103226118156) (lf 893035) (lf 893035)) (node (lf 3359103) (lf 1071971073811677254) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 954848891969896476) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 1130514568150859812) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657384043480219696) (lf 7010456383720266088468) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1155211) (lf 918834388870463542) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7527172402059630149686) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1130517869235929162) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105569) (lf 1071947980845924374) (lf 2105569) (lf 2105569))) (node (node (lf 14027202705) (lf 774704901707366428) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 9150539935839179931724) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 7231844327605877866504) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 747687704002871332) (lf 3309867) (lf 3309867))) (node (node (lf 981870491076804746) (lf 7113965608) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 1130488178797658132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335782) (lf 6272559594774731063308) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3318163) (lf 882802289893998640) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 116557292929064) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 9150593961442522431532) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 138001058709546) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 7674584206371291693076) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 116557561364538) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 981884781439172662) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 5903588682303826657288) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 882787996242837526) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 7822239228152575868956) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 1117009263874359380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070927) (lf 7231871349203642138632) (lf 14967070927) (lf 14967070927)) (node (lf 3473719) (lf 7674737337554715590692) (lf 3473719) (lf 3473719))) (node (node (lf 103914654638229) (lf 136347495383080) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490495621) (lf 1130493676490096662) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394310) (lf 6051225687487578062860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457387) (lf 936857586492899398) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 900814492802809900) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 954873077803057204) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 1130525564072607792) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 828759098391920660) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1117002668079775816) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1008922871206674490) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486509076) (lf 7010429355525432049672) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 8265060165114212745244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341473) (lf 1130488177992351752) (lf 12819341473) (lf 12819341473)) (node (lf 141302345375905) (lf 8560081958509419560968) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162439) (lf 101166210547750) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 1117009263874179112) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 765696606900404250) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 828755799320117260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473785) (lf 7674737355146901635140) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 112159514787892) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 1035947767908483124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130517868430622782) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 1071967771921301524) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 100067571941522) (lf 918844282260521032) (lf 100067571941522) (lf 100067571941522)) (node (lf 135254024700054) (lf 7010438362724686807048) (lf 135254024700054) (lf 135254024700054)) (node (lf 3277089) (lf 909828290536620064) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 900814488306286632) (lf 1269787) (lf 1269787)) (node (lf 1153025970829394080) (lf 1130484879725854732) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 15906660549) (lf 7674737322161552801800) (lf 15906660549) (lf 15906660549)) (node (lf 3178833) (lf 130853024497702) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652048) (lf 1116987273641361452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 1130500274231050272) (lf 48933166948361) (lf 48933166948361)) (node (lf 892973) (lf 130851279667212) (lf 892973) (lf 892973)) (node (lf 3473791) (lf 1044946171204403274) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 8560226109437932765320) (lf 1130496976098770982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974947) (lf 6125039689778361270292) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 1008906381418037302) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 900819988146356278) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223377) (lf 138004682850378) (lf 6510223377) (lf 6510223377)) (node (lf 3227907) (lf 7305703369191469744150) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 8486511192379956658252) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 6125057697579801018376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 765702102512386084) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 918834384642424872) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953832472922519257092) (lf 1130496974890811412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805726957799) (lf 7231790286609372577804) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440993) (lf 882809992917844030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 126453166161960) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 918834384642424884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 1130514568553513002) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 126453166161978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1116992771199942710) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 999881586957287446) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 819740901202378780) (lf 5704687637) (lf 5704687637)) (node (lf 1548445) (lf 9150621011627589025888) (lf 1548445) (lf 1548445)) (node (lf 53332690018385) (lf 8560036922513145774088) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 130852890279972) (lf 3440955) (lf 3440955))) (node (node (lf 846763051944411276) (lf 1008916274136809512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295801989) (lf 138001058545686) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 693631314334793740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408241) (lf 936859785516154954) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074183301) (lf 981879286095626284) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 1117002666804314164) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 138001461477438) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 855785094202769428) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 3288703017) (lf 1008926169741606970) (lf 3288703017) (lf 3288703017)) (node (lf 117112082825364) (lf 7674512142180183867400) (lf 117112082825364) (lf 117112082825364)) (node (lf 3424537) (lf 1044919782925336602) (lf 3424537) (lf 3424537))) (node (node (lf 2214780949) (lf 8486457122796149047324) (lf 2214780949) (lf 2214780949)) (node (lf 12819243169) (lf 1130496974085505032) (lf 12819243169) (lf 12819243169)) (node (lf 1153045214564843680) (lf 891813890416492552) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293511) (lf 855775194571587622) (lf 3293511) (lf 3293511))) (node (node (lf 14966595743) (lf 123152416636968) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 1130507970409906202) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016073) (lf 8560081960708442816524) (lf 16712016073) (lf 16712016073)) (node (lf 3219847) (lf 936856480538820676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668988559498) (lf 123152416636980) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 138004682752062) (lf 14027448519) (lf 14027448519)) (node (lf 2056381) (lf 130851816538132) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 85765396955164) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 954873079279550536) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 675614716802023432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 130854233047072) (lf 3227941) (lf 3227941))) (node (node (lf 50029859659795) (lf 1008900880973791272) (lf 50029859659795) (lf 50029859659795)) (node (lf 4765294659) (lf 1130493675819008012) (lf 4765294659) (lf 4765294659)) (node (lf 15637979301) (lf 909801897425715208) (lf 15637979301) (lf 15637979301)) (node (lf 3375445) (lf 8191147095726255112234) (lf 3375445) (lf 3375445))) (node (node (lf 10805813393) (lf 7822239236948668891180) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 1130514567882424352) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 6051207677487115059220) (lf 15906480301) (lf 15906480301)) (node (lf 9328607239) (lf 130855843070032) (lf 9328607239) (lf 9328607239))))) (node (node (node (node (lf 1597573) (lf 94567328481320) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829174317131) (lf 1130511269750145062) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 8191075026037589147668) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 100064618692662) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 8265060179407863906358) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 138004682899536) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 900805692213329948) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8486484175180238897236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 792723700276658212) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305635348) (lf 100062672109608) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13490495683) (lf 1130512368053829652) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 666609716570521612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359079) (lf 104465953390654) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 136348770959400) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1035927976698888244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1130531061228175402) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 7453232284685629177876) (lf 958517) (lf 958517))) (node (node (lf 253959) (lf 136348770959418) (lf 253959) (lf 253959)) (node (lf 12819243183) (lf 1035937872303685690) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 5534689829625983565832) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 6125039693076896153626) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 1008892084880883740) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341807) (lf 138000521404464) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 7305676339897124077576) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244351) (lf 792724799788285990) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 954875276826345512) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 1130517865746268182) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274569) (lf 7010483400919983849484) (lf 7047274569) (lf 7047274569)) (node (lf 3359091) (lf 1044949475108126800) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 94567060553772) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 112157300195380) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 16845832280) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1693419988264583272) (lf 130854232948756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 1117009265149542484) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 1035951066443415610) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005335) (lf 1071938084301602824) (lf 14967005335) (lf 14967005335)) (node (lf 3244315) (lf 6494001599448057430048) (lf 3244315) (lf 3244315))) (node (node (lf 5972959255) (lf 9150566931048665137180) (lf 5972959255) (lf 5972959255)) (node (lf 12685025441) (lf 1130511267736879112) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 999900281473581064) (lf 1892579) (lf 1892579)) (node (lf 3490121) (lf 882796792335859750) (lf 3490121) (lf 3490121))) (node (node (lf 12819095703) (lf 819749693805723692) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 1130517866014703642) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630362445917470794) (lf 936849886958714892) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3441021) (lf 1071967775276744774) (lf 3441021) (lf 3441021)))) (node (node (node (lf 109960357789828) (lf 9060565044) (lf 109960357789828) (lf 109960357789828)) (node (lf 24741897609229) (lf 136347495776308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 138001863344196) (lf 14966972619) (lf 14966972619)) (node (lf 140754267504828) (lf 828750302432985110) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10805715085) (lf 918820090991149084) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 8486511190180933402696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901717) (lf 6493947543058389352456) (lf 8120901717) (lf 8120901717)) (node (lf 3260711) (lf 7305793446681575456800) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 100059182432296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 127558517031076) (lf 1044909887320686600) (lf 127558517031076) (lf 127558517031076)) (node (lf 3490133) (lf 1044928579018358826) (lf 3490133) (lf 3490133))) (node (node (lf 1335331) (lf 900814488306401324) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 1130531060557086752) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040706222) (lf 828744804740546580) (lf 16040706222) (lf 16040706222)) (lf 85770967089180))))))
set_option maxRecDepth 524288 in
private def p35486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc33a80c9019e0b7486582a722170aac884c20904ed432e03f82dd18aa206c06880c904f219dc339866f0152040c07f80fd086a327c600837316da325c869830d00be023461582b1049a432a820c43b0cde41d4229844f191a320c64f806508d60ddc1ea9105194a11fc29985352081441e3ea874ea20b11ac03281c92207031c363869922031d4c1df50ff818e43f636e87d70d8901fe03f8c66a17b19dc33990bca1ef19bc875c091031943268648197011e2e2a4bcc6310c4a01a4035832312f101fe03f806701b62db41a990fb180101fe1a9807f06a2315203fd0d5188201fc13d8c1504fa2e2c8758c0121ee2db487dd0fb03be43e287dc349061e43e60ae8bc6a1ef014c87ac0fd00f143ce0ed90aca1d701fc86a8c41019e037c15f8c5504f609f460a8b8b00a643ac1a98c0121da43c60b1815d17522f1c877c11d02a943ae06780d521aa310403f82bf18aa09ec60a827d1716014c05980df061e2f1c029822b005e42b487581ad18020574876c07916d943ae33b8ba9036641340ac8b6ca1d310ec21450e798020d4c63350e586a2319a86ac09321a9438e2278434a0b7025482d50e18d3e1c0286fc04900f143763f590db8fba1eaa86cc30f02a9435e38080c70d3e1b2a867c66f219d43561628272a1a706ec33781bd037e2f9c5e390d18122433a05fc0c1017e429610282308d1342945e3407f8d1225e403f50cf824a0642866c2d9018e1c543ea86c2a19719bc07d82d90e2a1a4c36180c708d211ac86150c9832606540cb8ba91716431e02880b2a18b19bc23984712187323483a8c9692f3036406d834880ff01fc344881b168e18b4312833b21860b2415f8c2b18aa43144be90110b7616c42de8978a18b09348608b6ca1871a2440d834903be07545e38c01218205745b650c1a07201e240dc0cd019e0d223ddc2c9040e08f203fc07f20722db46338353194605a4600407f8f76175c8608c6706a20d4c651822b18aa30040128207103601fc615824d16d9430660a8c6706a20d4c6518c551802206c1298b6d217f019c03f481b903601fc0b48b6c8f7719d4339862d0c4a15f42bd8ca70cd2016c1a8822b18aa081c61585b1049e25e42c38605191a40b464f46a58d4a1eea85ec10706e540e633a862d009a013c2c0500d8c861a14518d00d0cb91a2633a86730c5a189419d8ca3207228c4344857d0af6199c653805b14260fcc1fc8c9f204e2db2344d039212e1a2451950bb803e00cc11550b5809e409a344c66f207228ac2dd833b146218bc31285e7216a181c3da86ab0f521f9c34486850a3e185c2ef84ed0a16077c0a890ad17cd42d64318a13194619d4337848b07ba0fa41fa8491191a320c5b68a1f20ea013c23080fd00f928c65a390b50bae174c5198a310bce192485cc685216f1f9c35587d98fb219c285ac6750ce619bc31686250af6199c1d4839f146628ac4328a1f086e108c64b5039a14a40e2859c62f215d42c60828078a15f0eac26950ad8cde42ae0488190a073429c33a866f0c6218bc316862506760c8c855857b0b6213b427781e3090640b42998353207142ae5a385bb2023190c80850a98c5e18941e8848309d9429e1868c66a14b0c3c63350a38c5e1894277507f8a0212542e4907e8e630e9c26946a98d521cc2108c211042618e2850c5d50ccd427e0f68540814f029c232509d82ea067a84dc6430d0d42663e4908f8fba1c7a2a1c6710a86423c3ed50978ca61a34194866aa12b083401a50938c961a1a394c7e90e51424629f8779211f1f743ca505d85ea1c86338905d0e411dee31d86608db31f343bd46a78d4e1b623c1c7e90f0542360fd85588d471a8c39683028dd31ba4845c7cd0e41422610b82c704e1421e19b867ea10b0b0c13850838be60ec422e50818d06181c3f387e90f6941fe32e907d8a7e12ae3e587cd0f2d128625080d109550a4e00d8031077109be104829304dd41ee0339079820e01e283bc121027d40f61c2903ca0eb025423e8385087141ce08e813ea0d741ac6bc83df1ae141ae8358d7b07c635ba838c6f90faa1c52837c0cd01a214ca336c6510cd941b619a867ea0d70fcc1ee8d72a0d301b432a83d0a0cf019c082807aa0cb1d54831c7b30da54186036847d0b3b0f442cac5950b3a18e282fc0d701ba00d282ec7cd0fbd0836105820d0c7113ae32a84eb00da11f41e8505b88fe10e282cc6510ccd415e24380e4a0ab189c31984eca0a7193c3365051820a413e0e981fca09b0414825c06700f14126033841100f9411e2a5847909514116033810700f9410e033840f00f941061df84990e9e1f543b7503f8582180281ec09508fa10c281dc62509d913c6278862909d540e63398558a06f153c33f50358a9219fa819cb630a162da2818c1d703fa1a3c33f502f89da13ac32a902ca04b02541bf9024a05b11dc03683ff06fa0f42815c1d70a9611e4299502980ce11dc20383d0a04f019c084840d00f5409622584750861408e32385050cc1408619c867ea03f1fa43ec501d858e09ca80dc5e90846178a80cc289202f19c438887bd0fc140562fb867ea027108c28850118cbe403e342900d8f8e402e3f487e6a01304ac0c550078c76173c2808662a00b18ec3238660a00712d425b8034a003083c16182449fff17b42224ffd845e096a32ec63b0cb92c6e24884951635) (ReplayFast.packedGroup 6 0x19dc33791b7217a2f2486790a703b643cc0c68bad1722006c0dc91c3907243d40ac8b50a31315544eb50bda17a46dc41c883b0cee19bc8e091c3025e058c8e2830f17562d340ed90f3031a006c8c451c5935a267c174864b06061cac3ee87350661470e8e181df219e0c3c0aa811d171d470e5d590a7171947065db91bfa19e2f523bcc7dd0ef146f60ab8bd5214e2e6a8ddc63f02ae0bd285ec9ad217a1ccc3f4871d131e055c8dcc63f05ca0bd28dbcbd717e6433c5dc91b1107205740ab8b5d173a46d60839128a3670ca44ee864302be19828d8c6770ce60dba85ed0bd135946be1a88bd4a35b09ac38587c50dfa46ae89e91a98b0a17e28d3c2e505e5468e04891a2a34b076c1a451a384ea09cc01780df2159433e0ec90cea3430ba419e8330a22303fc888513b82ba05645c890f116dd42f619882e5131d426e166903388f617fa3f3c7e90fce426a292c52500fd302608290bc8a4b207416691a10a4a306c123824d18122d6c0269166903340cc5a74525a1aa44ec3128631059a0d2440e91a10646433c88d91990cde25b44ba88190bfe119c240847b090e149486680fb1936323c2858bde8a4b05e42928be2a3430b3489d8349063217ec312862f0b56467e279919d890e17fa89dc81d05a2075489d519b88f603928ccc2af0562305a8cac4870a65463e1bd8014903b207403f82cd231a0d4c8c79195061a2ec45f5919702ba2d528cbc04b22cd465603f9193859a462c1a4519188e611c48b6518f859a46341a986250c5e463c035830d0692090c0f185ab09e5463e5d88beb02ae2e528c6c1df061e0d22863c2cd0bfd429e08f90f2980b081c1154b93819a034c86348f591ea2e4c5b7819516e52e4e0cd8197171d23d65c88bc903322dd240ec81d180a01fc166835321aa0b448b3801b0096013447a90f321b203dc5c9911b048e429a5c9cb9302ae2eba8b3c06700f203442ff481d980a01fc1a990d522ce207400d90f322364364853824d22e62d445a6805702ae2d2a40ec81d231a436603481df21b1463686a881d21e6446c03f835322ce3014853824d16a22d340af8b66a2ff45fc5f650a7859a41c4853518b81c217fa40ec02f00fe0b341a99167180a0ac4031822b22e62074866907188ce17fa602c07f059a0d4c15890d50cee19bc0dd80bd180a0d2417d830f22ca0244856818d005e008c00d811f037208ac87a917320e202fa8c4d0f50371461e033830f103601e28b2d165175606f45d64c0583762fb40de81bf17a2433c5d94b77980a2ddc5bd518582ba2eaa8c1c15d177546063378c3720ea30d28bfc15d176545f604982c504e609e4853517b8cde10d4227843b0072027a8bcc0c72247448c85251778f8a1bf28bac0f301da2d228b9c247049a2d4a602c28504fa301247ac67700360124026804b21e6443c5ba81b517d22e445e48199050a091c47a46b18f8a1ac28b8c163169d45be3378b6320ea2d828b6cc2320ea3082890c061224145ae07d80c6a2d31fa4399444f8cde025483a84351702113c643516781ee03cc5a85165837e07145e451318cde2f548988c6096ef09ec5bb50678096419a898d13121ed458e318862503aa0d4c1918348a2c31f5c35c515f85f6429280fd11d20a11efe3118671203e1efa355c6ab0fce1a1a8aecc8709ca326a8adcb8109ca2e228acc10322af014c05951558fae1c22891d1230df9454e0fd8372a2a3018c89e514f837a065c063809f229b1b0c3ea86b6a297023c02480b2a23b01a403d90e38cee012402581b68d4311d4871469f8eb2031c35086cc8d271be438086930d3e1ab43ab911c8d331a648a4c6c7018d451e06386c30d8e1a4c34c86ad0ea6447688e8076a28b031c1e086c722871f143a9514180c60194610513f83fe09da89ec2050465438e047866f21c544ee33b867306e544e61bd83c6a26f00bc13b513580c608c485281ff185a0b1413b5133a1e22fba898c1fb0a6544be6249075188d433e04890cea25b41d4645512b97b641d45ee5049809a412238bc09d05b21ae43eb8716a253012c03c5127812a11d407251258f8a1b42891c7c50d8d448606386c70d321b440a7471b8d3e1c6a88fc1c503922f0a88ec0070781446e044808b17a1446607d80f316c9444604781ad218d43b60358078a1cf0b24035830d047943963d986e08d1319dc33980ff06e501fe33b867500fe4444047868921960b2487282a321a7083c13b50cb8d12305488890cb1856434c12490eca1a71a2460a8c2b0402018c03f82790cee19d487380bd018206ec8698c0106ae315415182c5069243ee17d9116a0e341c416c50e7a1ce439462a50ed96da012482550e78d1230ac888808f00fe09e433b867505a20a8c1628277005e43cc5f3808921da429c07b90e6a1db0b14888808f04ee00948658467218a03940f18ca4a14f0ac403190cc8d134444865807f04f20a5414c80531882315404582af0d1203640dd81e303be07546528bc71802431403080f7214e30ac866824d21d9429e03582c9040e429c11e50f1834e43da344d0e721f6036c344911916d91a2687d80db21e205743445119a222014c8658078a22f0b648388230a22b1f5437c50fb83ce444403f829900a6432c33b867306e643ec8258b6ca2271f5c36e511180fe4394887c6770cea443615382ab01260b1488450cb80fe)) (q (ReplayFast.packedGroup 6 0x1c3c395c78f0d7d1c7e04781010532455a330c35717a510863308b4f17aa08740fa842117961c7c5e98247179a0c4c5d5815b17c11c7e033872a884319845a78bd5025e1c7c210472ba07241e234ec20f058609da210c6770ce61084826907b06dd198610e8bd503ea05640b18bab17920c4c1b08bcd049a2f4a210c12f0cee18bc02d805309b206dc1a0c22114d204d44924221826604dc4ac421d8cc21cac19e86730cee198419d834103ce0dbc10e88b9036624dc47a8101171e1cac8e49170843b19cc33b866106760d040f3836f11721cac0fa866f0122087411081dd031a06e404b81010842472489d8b4a884307d4330872b11720d040ab821c844307d4330872b11720d0410e833d0442055c5d342218cde2abc0f3833b0a422ad486981571751087619e833f0cde2abc86781e70676087411081dd178614848e28bc6844319cc33b833b03ce46cc1b7421d8cde2abc450889d219e0244339867706760dbc5d78a41043a088410f89fd05b626b40c690ad037202c40188113051e2a8421b8bb3177a09a4210870f002a1e3c34e49ada19e26b28e6c29905bd472e15e823ca36f197c5c8c6710f921f743ed47078f7a1c1a1a0c6610e560cf45c88341114619bc55788b90cc21cac8db81f523962e3c0e890ad031a00bc0fd8b9b156a0d842908b99174e09342998b9501c608f28e5c6610e560d048db81f502b2059c8e0836117c2228c3378aaf219e07448568bb5031a00bc12681fb17622ad411e852101c614cc5e14341a39619843958341067e228c3378aaf11422d3c86781d1215a43c45a6818d02262d240fd8ab50a422d6c5b483610a662d6423380ed2241472e3958661020a47268db90c09723228c45c86610e5646dc19d86770cde19cc1b78bc91722433c5d6815916a2041c03c91c7803601240dc818e917319bc45c8091219e047c0c790ad034a25045fd51c5a1a62ad25fdcbfb237b46f45d68169169946f60b0815f16a12fee5e08bfb02ba2d9a8dbc33d113d22e6330833b0cee19cc45c8bab22622d3c033804b00f2041c082836ea26305845f04941819a036489448b980d204740aa881d81be03842ff8be68e57198419d866f15b622e4395881d1756250408e815503a607845f1852117ce434c5704941903a18bc5c7894115c213545f084f915a525064a0913115a5250633b91b7036625028dbc1fb128304d44a051318c5e1352869c6770ce60dbc2ab903b858240ca40ed0cf0e56207408f90ad1683037c4d6c0e10bfe2f1a40ec62f09aa2b4c867872b171a04dc52447bb89561502395ca8d0cc20bf445c81f50e561eec5ea8b8f179a20741b08be717a60b2c8cb823d169e081c1298bca903b2f240af8be08f77052c317881d0e562e543dd8b9102be2e923ddc8b9117619bc56d81d10322063401781fb047a2b8407185210a662e9a395ca490c5e04bc09b84d515a519860fa86610e5642f45eb8c57029626b45ce81570f760d845f949ad8c5e207608f90ad03ba40ea3ddca490cee19cc33a8c4306de46dc0e890f118160aac10f8a068e57198452481f5117622e439589ad0cee2f545c78353036604cc4a0472b8cee19d48538bd506a22f4c3958bcb043e091c40e8bcd05460b24869472ba14e0d445e9881b0f76015c5e6824d00f22d3a330c72b0cc220e4312862f231a0d240f184ec8cc31cac8e08bd5029646f40ed866117e20d2407191308e67086c2be472b8e5629045a090bd05ca0cc439987e90e3a0bd40ad8c70a387190c32f51bb83aa0d5c87990f1005e006c887822aa36702443378191031a19dc017801b023e46cc11551b7812219dc33786730cea0b441b781d103220634878802f0046006c0fb822b00f20a9c5ae8277049a0b0c60e51b3853206e23c2c7dd0f09461e312862f09d942ce2e8857c8e57461c859872aa30f0ba432583030296198484987eb21671f7439a91a093a3101425249ad83b60d2441cc2cd00fd1c7e5c783531792055c0b18bab169e01348c346618c4a18bc28f84ec83eb42cc33081f517ae0d4c5ea41f58cc207d485981e70cde274441c883b03a206440c6801b023e07ec0fb89d700f2148438f854102c2056c5a5471f8a421e543cd87dd0f3a1e143f8850f0c321a1a330c1f5029642cc0f389ad0cde274441d86310c4a0cec19e899f06420ca41b089dd131e18ec321871f03a206340fd89d70a4214142a084ab0cc11f2e3e687ca8e3f26b417286430c7619dc33a8bd3236619843e487dd0e3e1cd41798333043609ec12f82a312f546ce0fa90b3107218bc27f850702c227344dd8b4f09a60eb485851898d96031a0fac1f5131d42f65eb90cf177107d64d682e50c7e07d417a812f0c5e04dc26a89cc83eb47044d6871d0fd21ccc8d0899f0e4e1d1c3e9863f216620ec337862f06522774321866109fe141428389cd13ae26ec26a84d303ea07ec1d6818d20e62eaa859c9ad0cee19cc85e833b067a267c1b7836d065227744c7863b0c860b948c491b3236e0bd439387470fa6198427f8507139a42cc4dd51b7907219dc317812f026e04cc0b189cd120e13640d981b900aa433c0808079169946ce19489dd0c76263c8d9909923754626339898f0cde27445e490cf175a46dc5c8811f215a07745fe8521231146de33b862f025e04dc0998159139a241c5a884d90372013c8e150bd9076) (q (ReplayFast.packedGroup 6 0x11cc2858089068619bc33a91f9012a120421a843900660dd41bf8465012e484490f86f3058e09da90fc089220b03d41f09104a4230ab415980e504ee040461651f980be2fdc61b8c8f01e2024c34e82c723c309dc1f08c2304120ae460791dd818e092401d91d58d8e1ac403b43438686075c0e99186a1f32e2c3508c9e935b31cc6378b7f0a164772379cc3d16f630e428586a1186d0d0e1a180f123a90d0e37989ad01c2037c1a190f917b6477c90850f9868626b43799185223606ec07080df00be43e48fc81d303aa075c90f91e1018e1b143eb86dd244a477c6209223978e488c63b5225977630d46359223822e481e1968182a3f347a490386f323f247a406f80e1068601fc90f51f9a3d21bcc8fc834323c243e44d69185223606ec02f80c724460d440ef8bb6a4471b143eb87090dba446c0dd9223030231041968c76a44706ec0668c41243b300463b90c9065a09e40c1800f04cd486e36680c6a1f30d0c87c81d72435460e5e1850b177943e637980e101be48740f0918323be43e28c1c1e1230548868c28c3523be310290fd21f056e31ac8ef8c76a43f46146188c3523be483a8fdd20f18ed460e1a1918317e9478607080df0cde17fc8628c8b23c247ea90ec343243747a490ccca50a16430e33790c2a40319bc6358c7320ea142c63651f7a302142c61e43438776189431792010686077c8fc8351176f2fc40ae8bb686870d0c8fb5209887610d21a1c6f3230a47a462091e9242226b43799185223648240dd805f241e031c36287d70e120cb41a1826704f248621a1d1e924220cb44d686f3230a446c90481bb00be483c06386c90f661d0406f80d903fe46149078343047948668fc9217819a037c16f521580be031c36487b30e821b1c3e2875307b60ddc1e092138b0a090c1a1c2fb068548464d68be6a41f0adc620520d8a3e0eec905c6250c5e13ca904d1e908e632940eb920783c243e687c8c00a40b10e461b51f9a3f2038406f85ff18a924e60cb8938a4070adc19680110026060c213826aa403074c0eb84f2a3f3038406f85ff23f147fe12c83e7228f017c8a351f98de6461403f913f23f226b488d81bb01c2034c02f866f18ee2f9c60091cf03a6075c5e38ca5022e431406386c50d8e1f5c3e286dd0ea6060c2858c9720ea10e4646837506fe47f61df83db190547ee83a8c92a3f3038406f85ff00fe19cc33b81e706dd47d6646846f192d47be36180c6a3bb1a84636513fa3c60acc61846f381c2037c2ff86f2a25719bc2388473225531466288599188d435e1968ad68e7f19bc238847318da41d463546f38e7e077c3798b4198560ae463b46f3a1ae1cfc0e981df168226b40dd80df01a6017c6158be7180231dc65290c50112031c36187d50de644fc620827704e607fc1048279182a092401d8224a27f26b45f380890376017c86280c70d8a1f5c38486dd01c20334069866f065a08141338279219205f40c080110006142c64b9075086a10e4646843b06fe453c6418b8b07b61a848828c9ea25b44b464950d78e7e074c0788c0097d3435c1194b4183c21cfe5a0815d23ba47d48fd814b0e7e47bc8fc473f83760bf415c873f17d2045c02f81d7227d47e619d89ad23f207928fdd1f505a247a48f78ca5067619dc33981d706dd2fa64d6881c8e7f26b4126873f17922f541b08bd28e7f092412682fd057206ec07080df00be47ec5f78be9040a0cb41a1873f0f8a1bf411b91e7180147ee12681d723de47e66308361189d47d68fa91f6a3ab038406f91d48f831f743e08622a3ef038406f85ff18ed47d60ae814b01c2037c8b191d4a27f44fc380878f0daa053a8f9c20905551cae04e872b0e0147c6102832d04f2099a8f7c51f0296461a8eec0df01c247728f6c057027d47ae1968342a3d3038406f85fea3cf161430151e5988245c460a51e3856e0abc62151e181c2037c2378c8b194a477e2d58602a3bb17fc61551918cde46428edc15d180147662c2823ea3af166c30149ada3ae26b289fc0df01a64294118913f17d92fa65f6917117d1475e0e880e101be05748eac5ff180126b606f89aca3a70afc8d25125a24a1b7a8e8c6cb04ce1c3e3c7870e98bf05a462f5109980e30b40499108a39f473c5f35171841245c28e7c32d18811d0e0e380890e851d363e2874ca39b047486c51c98e8a1d628e2c08f051e09ca8e1c2c10bfd46d60d690728e870d0c0be87430f1e1b8a8a6d14d018d46ce36280c6a1fb0cb406390fd02f9465e616832d18854616049869ca2e3024c1468274a1cf081c8734b9b82b22e6a8abc6b10d7544ee1968266a1a7022c1334b8f8c76470a5c6c16702c22e324acc6770cea0aac1548735857609da210c7eb043b1f7439a418d8cee0244337818d215a047c0dc8097219e44ec5c68163175907d610e81f512b22f4c8698bc908422d3c1268bd5179a0c4c8c2442188422e3c033804b00f2033c8cb8be6a1a710845c790d3169e44c6033804b2161434e4ac8bd3043a07d41268bd5179a0c4c5d7d131175525662108b8f12b22abe03391b492b32d3c8d7821d0c6218944ac8bab06420d840ae8bc892b30874318862512b20af418f8361179205a45f0495988422e3c08e821d03ea19dc318862512b20c7c5e6836104922f2c02b813f036a04048e64959843a0c4c5ea48b98eea22863a286c0913b) (ReplayFast.packedGroup 6 0x2241a1866f188209cc13b82790066082421b8c150876410401d80a1171532062858177192d316e1b08c5a983f11dc0bdc6250c5e13a20bcc05f214a093462d8351189105de044805f0cde05e40bd8177012a41d4240922f0872322c61e837f190200f41ed8c1f19361a845c480e9246a0ab416082cb189e30a413e8205049a099c03b86b10e15307e044805f01ea11ac2ff82ad05820b2c1668c4f185231cc12681c7228d05de0bd81790112017c649817708f6307c15682c105960b341638c4f185231cc61e80f3040a09340e39179084a46b28bcc47b00be26b260fd03302ef05ec649808900be326c07a846902ee038c15682c105960b341638c4f185231cc61e824d040a071c4d6417782ee17fa131c46900be0dec131469780be098e1f083c082ef05ec6498c9b01ae1214645837b07c2098c6398177187a1a5c8bc911e9827429434c86928d2f0d0c1a483e102f6324c1bd846900be307c649846901ea022402f87530f8a1b1c06382af056a313c614835706322ff40ae918282ef0d0c1a482fb193603d4044805f0d3a09dc61481ff0412304c124803b00ee1ab43ea8691002a05dc0b9869684c705ec2428c8b07c20dec06b846901ea022402f81c704c630f415b8c95818e1b1c3e28753183f0f0434cc5850bf5098e02f869d04ee30a410482b923ba304a0bdc263091605ec16382cb05820ab407180d50a160724044866f23b241d421a86a1089610e41ba91d523f2017c2fc85850d32308464a8c468d33017c2398699183d47e607980e916f9307e02f87530dfa0f041ed8c1f188a08141268232a3ab142c0e4808900be1bcc6169181182e30cc074803908e609348ea51d9858e0b2c16082ad01c6017c61b8c49184603cc64ac24d1929441607984730b0e47fa64ac2050bf216142918be884c705ec16682ad01c60354285866f04c648046368c6f08720dd490f426382f60b2c16082ad01c6035428581c9011219bc1318c9520ea10e41ba837f235244128eac3db228f47540635105839202248828c251896321c63e824d01e611cc1ed9146a20b0724044805f01ea11b490f8c21188e08141268be8992b017c6478c49184603d42368205049a26b68d48be884c705ec16380db0a160724131417b8bfe05ec28586250c5e1214240923309e505ee819817a8d13024c13b802523b105ee91a817b056e325428581c902f2022402f9183191e045c07a846d018e1b0c36286c70faa1f5c3e2876f0dba1c243a986fd02fa1a24301858523f232148ef8c2305fa081411b4689991e11b407a80d701ba03442428c8507c244144d6826682f7142c0e480890cde05ec34480950902009c21c4c95a06632528ecc6770cea024c139827701ca08249184c9580d205e434482b7246a142c0e4808900be323c07a846d018e1b1c3e287530dfa4764301858523f232148ef859918463254128913ca3f311b402f83e107894766044850b191e03d40e4805f08da031c36387c50ea61b143eb87090dba1b0c3ea876f00d2035c0688485190a0f848828267135a05f48c7c011077d441602f81ff002608141e091d9184526b60c9867504f226b405980b900aa11724d6cc8f08da2e0c04d852109311a2628581c9011205ec9178263a30248448fc417b991e30dc23680930d3a09dc8f081ff041248b20bcc17902f6098c4d68bc30d1231cc0ae8bfd06a631824d6c17502f2022402f918f220a122c91b82ad05820b3416389ad18621cfc62180e9007209f48a6809ca40b009c0725105a31e02243378675240a0254240843508720dd41bf8465012e48dc15682cd135a44149005237a46a4812915c27b0a4948168c7850b04c6460c636815d17ee0d4c62d518f8a1619bc196922b004a008401380db01ba09dc902426382f605e4131868918e60b348bcd18d18c11a5e64d808908d21a5c61e82b522f11a5e64d8469083a02240b786770cea45f462791c506ae2e2423081b5087e23fa344c089065a30f4049869d058e48bc13b8c29192607fc10482b91826092401d86892066326a344c05f01ea11a45f480c70b0a1b1430187d7090a1a548c78c8a84c701a4915826324020b3491b426380d248ac285817b02ea05e4044805f0cde11cc3449239091611ec84d89ad18da03a401c8095086a10e421d8375013e1aec35c87c50fae1a5c362801504c6031a91cc50b00d248ac337867524660254240843508720dd41bf8465012e48dc15682cd243e26b291bc50b246648d624085fea46731b416692328d131a2423d9227218e30c2344c069068619bc33a9235012a120421a922f087230c41bf82cd231a119407281010d1148d661b8c6d058a48ce8c68c5aa457142c0bc8089065a48ac8fb80930d3a0b1c13b81ff041248bc642922d08ee17fa918c103055548be04982c704ee00cc3378481087148b602f8c85191e308c607848501ea11b415c82490c0616145f4522b865a142c0ba817901120d0c02f866f08e647e4908848b021a11ec9138c370de6025421a80e90072039421d809f055a4532908c4730a1602241a1866f0cea478404a8481086a10e4019837506fe119490880ff243e03941638c38a3c3017c61b8c8f01261a7416380f523c147e6239850b0112017c33791f9091611ec9138c3717da1bcc04a843501e200e421d914f24530ab42ff522788f6489616385fea3f3)))) (q (q (ReplayFast.packedGroup 6 0x5cc0bb82cf08fe476419682b708d624e49198691812a19bc23f843906fe0dd40188027067619dc33991c319220adc044834300be30946258c7d040a093401e83db00ee1ab43ea86910df20054852811705f605545df4939812a19bc0bb847f08720dfc1a18533086a02240b786771906410487c8c9f07b640ac24e8c01036a24e20b9c66f02ee0d0c167847f0a6614d404a843906fe0dd421a843b20ea476415b81c70112017c06386c30d8e1f543e286b70ede1d4c9238c79007a05cc6138c89188e45ec227827d014145ee1f6849899130254337843906fe009c21a8675057a4814072810108c905ce16780950cde05dc23f843906fe41d41a18533086a10ec1ba91d9056e02240e3805f018e1b0c3ea876f0d8e1f143a9924718f200f436287d70d2a1adc29a8205002a05cc8bd8c8907ea1262923c05f077e31fe1f283db18fd0b3e0bb82cf17ee492492351df8596477a924c17723b20b3c5fb8467065a11a4212924924664942929c4e520562fea924c467067618c43129253238647d49248c2b09ca0bf41938a8ca4a70cec28f86770cde19cc1b7902b2496058464c4c91a0560dba5fbc66f08de11ac647902b17ee05a46485247990a13945de816119210b3e1678177248a49449199246a4a349240b08ca2a49f0af42ff524782ee49148ec82b70112071c1968c27040a45e49249247249b31442fc524ba2ba2efa628c05f0b0a2fa4126825118a1491e1609246a49332342728bc6a2f3071c0449178a48f491419d83430c6218942ff8c8d00da139491d8327178e0bf444452458906121c646458b81a2038c16f42cf82ee0b3c2c58c972483121c919458ba3b20adc04481c700be031c36387c50ea61b143eb87090dba480c92482cb24890b3e92391d9056e02240e3805f018e1b1c3e286fd0d8a1f5c384832d02ee147c1678c2318920814126826b04ce44f42f5855d0bbe162c3d5c7ab0fba1fac34142cfa3b20adc04481c700be031c36387c50ea61b143eb87090dba097c19d81772406476c91f9241059e46a41e35249a3b20adc04481c700be031c36387c50ea61b143eb87090dba05dc90191db2481491e0bb9247238a325a923d1d9056e02240e3805f018e1b1c3e287530d8a1f5c38486dd02ee480c8ed92410582491691c83bea483017c91f83bf078e0f942c28603194548fe23c8487193d476e02f923ea3b3071c0bb80890cde476c20e809508fe10d421c843b00660dfc8ec920f0d3a48bc13b8275057609e4861866f20ea11ac64190f923aa00f48ab80a0a41f19bc20e833b0cee19cc8c0846b188230e491a902b05820dba8ecc66f08fe025421c837f006641d419d805f241e1a74917827716820aec8ec520f8cde11fc04a843906ea107402f918124821d4c3e286c7018e0ab491a920ea48746141bd924180be0efc1f28c3aa47f0f841df4c27984213945d88161184d48f66268161176948ee3378673090614cc072810f021615628edc17723fa19bc64b923b23ea11a42728c9f178e40ac8ed523b9882024c34e8c2b06762d040e3808900be031c36387c50ea648dc64684e522f22f1a91bc37b246e48e61f28ca2a46f017c1df51e58d8e1f1437e8c4101261a74615833b16820d0c02f91e50576092410082770462009401782fb05fa05545e351fd890e47f4919c2cb0bfd47f624391c5243e47f491884e5244a30ec0b08bb2a46348b46428c3508d2489c643522d88de11ac61b9227191d487e15982b9183147f68e28487038e022402f80c70d8e1f143a986fd23fa484461a9209058e479a908c487038e02242729225182e45e45d9520980be308461a8c4701260b1c13b824d03fe08ca8fec48700be47841bd83c7077e16141f28603058e30ea8f0cc37244e47828e2c487238545e608b86f385fa44820bbc1770de63292640c2bb23891bce3798177190247f43a481c90112482415e921124120af48bc5209a45a0adc90f9179a18a0adc02f80c70d8e1f143a986c30faa1dbc35b866f20ea323462a9179012a19bc87c8c9f04fa11d490491aca43f0d0c90290c500be031c36387c50ea61b0c3ea876f0cde41d46469179193d47f60bb8c81243e025433780e308720dfc1ba82ad20ea43140e4808900be47f491680c6a3fb1b1c3e28753218a017c8fe8c8ca43f05dc90f8748a40b02543379204a43f05dc64086f303920224196921f245b03a407a90f8a43f30ac10282b70cde41d404a90c500be031c36186c50d8e1f543eb87c50d5a1dbc384875304ce487c62a91d504fa0dfc5c58453086d487e3379075191a0254862834322f2327c902c475021e47769028438a2f3017c1f080950cde14841df849906ea10ec21b4c7786920c6427946f382ee1bcc3a4c07f18ed1bce640809502ee43140e4808900be19bc37980e3055a10d421c843b06ea0dfc8bc9185057a47dc6198c2d007a0f6c07980c70d861f543a48396a2f3320437980e3055a45e415d91dd242303cc07a91f90d42312a8eec1770cde320483a809508720dfc86281c90112017c8ecc0c70d861f5435691d580be30ac6468c551906093401e83db00ed45e60bb8c408de732040bb86f322f2461462046f3812a0d0c07380f301d203d43798277004a039423a8c4b238a2e128bcc17706762d0464090c50392022402f80c70d861f5435b9178a35b00e40505179812a) (ReplayFast.packedGroup 6 0x46140b9808900be19bc2438481090a2fc45c08c6b168630d46458c850bbb0cb415b85db95b6031c2ed85dd0d021b143eb86dd248e060a5f8c1c7039231ca5c0c08900be2fc40638b8118be0adc62b4c5f823246145c08c2e84cb122c33981e70a76155c1324bf1970212041f08c7d18ad2e06240848702324614044805f17e22e04063836117e60adc5f64bf1891604648c281730112017c33981e70aae2e0406382650a7631cc15b8c3c84cb19bc56b8b3104ca0cfc6184b8182320af45a3c6990f7f1b1c3e287530d8a1f5c36e82630d2e05dc636475986a20d5c5f8411982320d441ab8c5f17e116260e481bd17f90dd615a90a48233046492e8759023231bc23d874882331d6408c846706ea470c928866f08ce0d0c299817302de0eec8fa8c9f012a10d49029025093a0aec63f91cf15750dd61ba90c519490dd623391c28233071c3ac808900be046491f91c31682031c36387c50ea6046e02f925124720dd208ccb81238630ac0e3808900be1d645c091c31682031c08c83bb038e022402f80c70d8a1f5c3b187090dba05cc3378c9f23ca430c087832d040a480c21488b30302099c21d809b032609e405c8b8a82332d0431686250b72323436287d70e121b740e38173011219bc6528b4723ca0cb41028adb0306099c56c8681023604642f585890f7d2e063ac8b81183d49d66468477193d307e60f8c9ea4e72b6c938c1830bb617743409247823604643df4b8181c6071c3ac808900be120423d8485191e3094643837b0572031c36387c50ea61a641e3475997021d64923925ca4db1d44922c7d70ec52e065c0846708d611a48e190c29703071c3ac808900be2e048e18b41018e1b1c3e28753181a49428edc0930576039263cc0950869303602f83e106e92e060e387590112017c241848708fe2d0406386c70f8a1d4c5c08c2123b6308a5c0cb8107c249125c0c089038e017c06386c50fae1d8c38486dd0d861f543568487090611fc0b98b81190a31e46068428970302240e3805f018e1b1c3e287530d8a1f5c36e817317020cb48c7d18f03052e0604481c700be479406347598eb22e04896926d24b944b6337846d08d244b2936cb8123862d0404481c700be49b4063526f87ea328a936c8a118cf0d84633526782020392924c05f018e1b0c3ea86ad00ee00145f451f1821607f25c0c759170231ac242874897031d6402f81731702119c04481c71682031c86bc6c50fae1c2436e81c70112430c8f292030d8a1f5c3b186dd038e119c06880d702e6022486191e508520cb421d843d087e06046418b8b0326015405a4b81838e119c07180d7011212042428c8518420ae406386c30d8a1f543eb86b70dba1c243b18c790852001c9018c35190209cc5c08279014131e615c80d101ae022421d843d087e31e45c08c8100aa30d48f880b6981b071c044805f000e480c03b8c35049245c460647598112017c23583e10eb2470c5a0924918e6072486b52498eb2470c5a083e108d6022402f81c721af031c36387c50ea60dd2450c48b0ce6155c0b9866f194a30048f2853b21ad0dd61df837506f6496464b47598eb231cc60e81c90e92038c23581730112017c2408c6d06f6228487cc69904c522863a887530fae1f143b186c70852031c21f82b516fe3204618475988d6022402f81c70eb22d0406386c70f8a1d4c36287d70dba071c1f0846b02e6022402f83bf0022060c19691e48eb312040e380e301ae0f84235808900be31f406382b70572478460b837b190209cc1df8b7904f21d6421f88a1235931f602f86c50d8e1f5c3e286dd0ea60efc0bbc1c702e60224008837b03060cb48f04173868605dc0b9924901ce03c407980e901ea49a463e90f9057e0d5c0478bf906a211e492a525fa18e1d22924c1730e924924863925f02ee05cc63584e517720584638525f82ee49240b9926724be48cc03f8c7102d249a2935c007077d497e0b9925f0e9149a63379268a4bf49240b9926d2492497c933922924d611bc0bb866f068614cc0b9816f0cee19d42ff80d5059a0b1c6378c4318da30c4350902b086a2dfc15381b517e612740cb827d122149ae924817324d649b61f290c718e149ae933925f2492022402f926b018e1b0c36387d50f8a1ab43a983bf06ea001c1bd925900ee31241268c22a4d705cc0bb866f037a17fc166926998de40ac5f95267a49205cc93392330e91499e92f924902e61d24932c3e108d6017c2ff82ad059a0b1c6188c1d188608141269263077e0dd41bd925918d9498e3ab878f0e0246a4119516582de06f48b28bf324c30c641a4525fa49205cc92ed1c30e91496e337902b06ae31ba92cc66f24af025421c525592f20392924c17302ee491e2438748a3b70f8402f9040a3b3031c36387c50ea60f84820c37b077d0b3e01c837b087e027c35d87c50ea6476a0b9c17702e603c407a80f318fa0b3c82050f98cde2e148158b74a08319bc8e18c9f2056300263ec66f17de40ac6254c27970a320461c444f988232045c542cf82e603d491f817682e705dc8ec832d059e107423f8173089e24e691990c2889f0254337817708fe10e41bf907518f20dd421a843b04be05bc33b8675184224e48e18c47184e113c643809704fa40ac1538bf5036a065c4874c27849a00f402f83ed00ee1abc3eb874b072d24e620e90c282e7)) (q (ReplayFast.packedGroup 6 0x22402f824d21992d0e044805f018e1b143eb87630e121b7436187d50d5a00440bc81730e9f05bc8618c41239e480c3a7849108512aee08c801118a9176e272923c802305e41a18011059a0d242ed9233061a2aea2edc1190bb6431c1a182cd06920bec044805f090e12146108c8b049a0ac40e4917d018e448c61a45db988e1214863401182f204640b9808900be19bc6068011230a48cc89f8487090212145f88b43190a322c63585db186900460bc8011038e07145f88c6b182713945dc401182f2303460981190112004460e922505620b3c61840118112017c0bc8c0d0566031c36287d70ec61c2436e86c30faa1ab4609811902e619bc2fc8c1f065a1d3c0c18011001e1244628842922d9307e0bc8c0d182617e42c285ff058e022402f80c70d8e1f1437e8119241217742cc83f7187d304e08c808900be038c243848517e2308463582b9049a031c36387c50dfa1a64610805f227a4822606c1190112310c62381c7090a48948ef8c2d1832487c167c205249905e6167807f059e1d041678179230a04646094179859e05e4044805f168230343a080c6981b1b1c3e2875318190b3e0bc90c7023205e491982cf038e4992167c3e10232022402f82cf23c6031c36186c50d8e1f543eb87c50d5a1b7438487530f7e1d3c1968c1d049a49ac03b47bf8112017c08c91e3018e1b1c3e287530d8a1f5c36e825f02e6465c8c742cf82320b3c3df921f056230723dfc2cf02f20f84044805f018e177491782c723ce1efa2eec089182e09348d49248859f04646218c2d245e0b3a0bcc5dd0e8204640bc91850bba01fc609cc5523f60f84044805f018e1b0c36287d50fae1ab436e870918821d3c5dbc32d0e911d3e0b9808900be060c001800f00ee0b5c13345dd82f2038c1a184870bba2fc4930911e8bbb121c0bc80e307760d0c312862f18ee120408c808900be17748f180c70d8e1f143a983e100be31f48208c6c8bbb12040bc918507c217720bcc1790e8204640bc8bb70e9e097c1f08c551856022402f80c70d8a1f5c36e86c30faa1ab40b9816f049a01dc0018749239e060a5dbd0cb16811d3e33a86770232038c06b8179188209cc13b8209055600cc044805f018e1b0c36387d50f8a1ab43a9874f246e325a3a7c3bb0cde10dc22991d482f3038c1f081190686017c2438179018207245f88c29189e0d2412682fb0e9e304c61e474f81c6035c13b827303fe09e488b417982321d3c12f81791143466415a8c1882f31d3c1a180e311420d2417d84810112017c06386c70f8a1bf45db817918452ede044805f23b11d3e07188a10902035c1f081190112017c5db82770412307c62b82b11846300c01d825300ee1ab43ea874f21f1315e071811900be3064624910906f600ec12480770d5a1f543a783be983f038c06b83e1176e09cc13c848100be031c36387c50ea61bf460f85fb219a161412682631845307e1a180e306920bec06b8c192212092489a4bb7985a305c158824d0d3249225a3c32d1351228624080e301ae0f8408c808900be2d1c450827704120b3c60e8c4318160ac4126803b228d0b3e1f081190112017c90f82ce968f120407181190112017c8f18b47018d228624085dd8232022402f8c2d18620acc167cc7d018d04661a1811900d60af416784670bba48842ff8749218a05cc1a1866f194a0cb464688b3247517762ee8467057a0eec23788a1240a470c8fa48a19912323a2eec46708d611a486191df19123212167c119057a0d0c16785dd038e45941ab925b17e117762ee82cf02320af48c2806b02e60d0c5c085ff0e92310433788a0970349d434bc47b090a321a2eec5dd0d2e470c03f46978bba04641a182bd06920c6434b807e968b031c92286c48d2f0eec312862f0d2d177608c82bd0bba17fc3a4808900be04648c282bd059e17742ff91fb018e01ac0b983430cde4794450c32d116603940878c9e8bbb17741678681247e3292340c48708f6326a2eec2cf023246140b9805f0bba147c1678c1e8bbb0224337848108f6323c6378b450bba30e22edc32d0bb50b3e08c82bd00d605cc04483430cde1a0445081c7038a45941ab810b17e22ee407284e5011e02544598c6b16fe31b40b882ce9143228408c8343057a2eda450c68102322e04450923324a232925c0c68102324614044805f07c2315c8fd80c70e921b1c3e287530d8a1f5c36e811902e602241a1805f19120efc5c08011240d228608c91850112017c62c91fb018e1d243408119057a4614035817302de0d0c33788a1021603948e788b29143147c4504c598d02315e927811891a310fc468468182320af41a18681176f0d5c1a4835106322eda55dc48518b11a5e24384f28d031a5c34081c717e2120c63546818d021d2408c91850d0247ec044805f018e435c34bc6810d2e1d060e387488d2f1a043a48119230a1a048fd808900be031c36487b30e821b1c3e287530d8a1f5c36e8abb057a01ac0b98c57065a060c00892130d2d315e8c28c3d08fe2e0636387c50ea646149218c3695770f8434081190112017c06386c70f8a1d4c55d920d1702315a55dc08900be031c36287d70dba122c1dd851f09120f8406b8119057a01ac0b9866f23ca0cb490a8abb0302060c6418193022604541bf8ba9086e01641d3814097030af40358313048616141e246818232) (q (ReplayFast.packedGroup 6 0x43c45ef444f82b22e8a21ad0cf03222ef408986f282f305645cb4177a20e1ab20b9c011068619bc5ee8c37226e064208dc1cb039e2f0c8678be282331a64039c05f011a1a7c13140118686004407380f101e603d4039811923f22fbc625808f00fe0b3423d835324a90466039801101e21d62039c1190e9219bc0b98073002203cc08c8c55002203a42278119823211ec8e1801101e60d0c337817301ea05dc0398c428233004407a80e901e605cc3378c4b18de309c039c32d135201cc008c01100fe004408d8467218d004608d81190cee19bc3398011218a1a24340401182360044165907080231a5c08d806f0cde00440bc873f18e6494c63541798d2e046433b866f0ce6324421a866f02e6176c1968179185209344d44435823605e48c8824d0bb60cb40b9866f1351004634b81790bb6046c233801102e605bc1a186770cde11bc239869118e631b42999269205602543509025086a12740da8b7f18fe065c4a34691823611cc2378011023205cc19686cb0d222fda365c25f0cee19bc33a8c930d420a9c5c4869d84fa280a34bc5db0236119c00881730cde18c43128c6f24660cb46128697190e41d464784712496457417e8327150d1a5e08d8467246600442378473191e1a4464d41798236119c91981191886004462585db023619dc33786730d2e05e42388c91189d1a5e08d8011023211bc2398c490d22313a2edc11b0232176c86286810cee19bc339868999223292340c011193d176e08d82cf1862176c8c0841d08e247f461e45db88e648b49078c3c859f119c9124177989630b416386888237046c03f811b059a00441a183490bb605dc15782cf20660bec0448c2506322efc08b81c522410b3e2ed8177055e0d0c08d82cd06920bec008808900be093485287010f1e1b2c06381c90d0217fa0bbc5db0022046c166909b06860d2417d805f1872024c34e90d504ee309413c81ff049a0ac488b411b82ee1d2434b817700221d3c044805f0bb6046408d9185227e031c36287d70e121b740b9866f065a22cc0c18181001e04540c9826704f209f413d8c9f17522e2c60a8057059d1a5e08d9185188205de008874f0112017c2ed81190236461489f80c70d8a1f5c38486dd059605dc34b8c6f08f6180c8ef85850b3631ac8ff8c748d2f0b2c0088173011219bc19688b30306060400781150326099c13c827d04f640cc5d18b85182248cc02b80d1016505de1659185187211ec30191df0b0a166c61a91ff187d046e008874f0bb6022402f81771682031c36286c70fae1f1436e86fd02361d245a08c2b00221d3c0448173065a060c089866f11620d0c02f824d214a0bec0aa9222823705dc615811b00221d3c044805f02ee2d042ed824d193e1a5c04985dd0b0a176c126808900be031c36187d50d5a430c6468c1f205a01dc64183ef19451a5e0bb8c408bbb024c06386c30faa1c545f481ff04ea09e416c411b80221d3c044805f02ee2d0406386c50fae1c2436e86c30faa1ab42ed83bb193e046c5db811902e6022433788b30306060400781150326099c5d491d504f209f402c8b8b059f040c059411b82ee30ac08c801102ee327c3a78b4106860b3c6208689019e05cc08c8011193e0eec044805f018e1b1c3e287530d8a1f5c3b186c30faa1ab42ed866f023647546529025220a325c653837b08162cfa167c01102ee1d3c5a085db01ae038c62087bf04e505de008874f023202240bb86970bba478c49c8b43059e30725a1c08900be031c36287d70e121b7400886970bb604640b9866f065a22cc0c18181001e064c133827904fa09ec9268b46927300443a78089023217748f181770d2e0b3c61245dd80221d3c0bb86970bba489461845dd927200443a781770d2e176c15992252302305c2ee83d30112017c06386c50fae1d8c0088697023205cc2ff85f9019e3144252801321d11d3e0e381bd24d22fc20bbc1770e9e04648f185db02e6022402f866f018e1b143eb86dd0e122d0c60e832d1166060c0c0800f0326099c13c827d04f62d1e5bc915918052d0e36387c50dfa11ec02f824d23551d3e2ed801102e619bc612874f18dd05de2ed81730112017c337893908f6489c9148c31038e031c2ee86c507a60f6c3eb8c330dba1d8c81281770bfe47840678b3f885210ec25249398bb600446128c3918de0ae404982c704e6071c3dfc2791819176e08c8c550bb60cec0088119189611ec92f45db8232315408c8011189611ec91980110232312c23d8c43038e2cfc0b9808900be19bc90f80c70d8a1f5c36e87bf188e05e491285db185a465c9398c4e8f7f046462181c70022312c9138c2d0f7e0f946264011823205cc33786310c4a0044233846b08d244b48618939218e05e45a3907509ca31b46118b4323f92d1e2358469218644b40b9866f184231ac642824d245e2d1c9074b43864e2ef455dc32d05fa2a1a3a7c24d168d05e6337912e8023004403f8011168646148fd808900be05cc0bc8abb0e92071c06386c50fae1d8c38486dd0d861f54356874e968700440bc8c8d1686071c0e28c1317e12d0e00887491686024c0088b410112017c06386c30faa1ab40bc8abb218630ac1268c1f24de01da60fc08900be031c36287d70ec61b740b98037000e000c01c842902fe30345c5843b032609e405d4b4380222d045a18aba981b) (ReplayFast.packedGroup 6 0x471427940bf82f6113c21c80bf02f62f9c0c08489089e1d245f3832d09ca0eec083866f180248641e48407223a05cc49e8689832e2e2a1e4cca50ce60f22244c44f091210e603486310c4a10e2244c44f0e92325c196810700d219bc33984350a66156434086250c5a16e43378c2b191a328c65383e30b0e2b645728abf0846127456344358c4a18b42dc81070ce63234652850b0d121a041e4c5570d22327a0c0c0d102f602fc339844f030210d424184770792154480f4435889e01a4244852b086906060bd8c9702f6446c03480bf089e1b2c2728479017a1d248a0846701a20cb464f86f3180203e406386c50fae1b74384921d03011bce196914108ce03440348c2b1802081407c80c70d8a1f5c36e870904ce09ac13c8423219205f40018115229e2ea45c5805121e91b2e24483bb08ee325c3398557194a142c5c087490d2319bc1968ad70a763002244c0d10912122c3408c97194a189431685b90a162e043a486898cde0cb456c8c2b0b0e329a340c411207201f2227c01116d905ee0bd91c288730d8418f8343868605520bdc485090e05ea21ad05121c642c21a1c01b2161098e38486dd0a1600445aa8b5d167a0814196927104d5063663780f917e505e60088b5101f22d9205fc0bf188105ce024810700d201f2041c04f010502fe03491c3186e40ec61c8469182e018c0088b57017a446c2438485017e031c0778b7b01e3012487a40bf986e30d41bd8bd1187a142c234801116ae446c36287d70ec610a421e843f18662dec02790f4817b02f415b82b5183902f63488c3080e7142c630401180e600441a182c906920c348c286770ce602f405f837321e2443c078852523762dda078c01100e602fc03f8343017a0244164806b21ee19cc33b8349061a0dcc0fb80e5090e0c640788bb5039a313a05fc18d017b01cc0bc8011802201cc03f8073059a48d2008c0110d1201ca008c17301e202f4060807300220d0c02f8bcd17a6093405f809321aa0b1413b8279069207fc87d40bf849a00445ee80f100e60d0c21a8bd1059a0d2417d80bf0e0217fc2fd878f08f612142c2875717be098c5ed40f180e603c421c85db00fd10e60788095068619bc2278191006210e40718680889f03c40b9807300222f345e982b1089e01fa078c07301e21b2c853807306860b241a4830d173601cc1a182c906920c3400891c0831b0d0c039835703191b2e03980f102f30d0c1648349061a00445ea40f180e618c4312817901e2433c38a8661a3a60d4419140f181e603c403980110cc22f220bcc073068619bc318862502f20ab41a486cb0122433c0c89163064600bc1a88277114245fa365c07300222f3415891af17a505e603981790d1320e4340c343219e01cc8b1818c82f305cc039833b00222f4c5e6817908ce497a0bcc24d00222f7404680730686017c063917d0d8e10d45e887c5059a1bf48af834882e701cc00883430c62189415f834906a246fc1914073802205cc0bc80730bb619bc83a80950686189431786890d0210d2344c011219e2f9a2edc481246501ce03981790cde41d404a83430c4a18bc2ed90cf0d030644018843908fe13ca2edd21f086a113e337907500220d0c02f8481245e4964018837f215a2f645e98bdb179a2f4401e83db01e6093403b86ad0faa1be48d541798d12176c91986cb0bb601cc1a1866f0e7e02448678191023e05e40e58b8d178105e603985db0d961cfc04890cf068619bc0c8811f0de6176c2fc85db0cde0d0c34080730d961cfc04890cf0e2a064408f85ff058e044c90f805f0b0a1d3c1268179227a022c102870118a21e3c36a844f177a0bf40a7444f80e619dc337867308d23244227474f80e62ed40ac8b988d0301cc2ed86cb0e7e024486783430cde064408f86f300e6176c365873f0122433c1a187150cde064408f85ff058e487c0bc85f90d0208140458c5108e22f0c0ac8ba68e7f487c0088bdd17b62f3439f84e5175d1cfe008922517a208140468bd301e6046c5f1912b24991b2e1dd86cb219e428a38ac34301e203cc89991f88de72ec40ac8b948d97176c0088bdd24660dec237807300222f4c1598bcd049a17fc1638bd1040a2f8402f83e50d2f498c1df444f889e2efa2edc073090e176c86786250c5e121427945db8022121c08d847b0bb61214233805f17a62f745ef8bdb056602348ec407380e61a2621a866f01220d0c0c8811f219e2f1c0ac8ba88d032ef40ac8ba0886b00445f3407380e600440b9d0bd17ae19bc04883430322047c0ac8b9c80e70b0403985fe823319bc33a8091011e02545b9846111a22f72039d03b002218943178487090a05cc039811917bd05ce008848501ae0d0c3378bdb219e06445dd811f02b22e7a039c011090e121424086250c5e01cc5ee8119a19e13ca039c173230a0044243811b08ce037406b903b0bb60b041a1866f0232433c0c8802f023e08fc2c28073056e05e60bc8bb2823305cc8c28011090e046c233903b0bb60b045e882b7023105ce00884870236120423380d72076176c16083430cde1a04611817317ba0ae404584348d030044243811b08ce035c16083430cde1a040c8802f04ee1a2415b86918572305a344c37b011a0f8481d85db00be440a340c011090e046c233903b0bb60b045e682b90231176e008834301e203a407a8bf9170a))))) (q (q (q (ReplayFast.packedGroup 6 0x464163918a84c719d433b80990232024c163827304ee0824155817301fe009400e921f038e022416780e508f612148a0826321ea0b1c0498277041200445aa911922e61a642ee4263802243d45ac4119a3d2026490f81c70112004408c8b63184630dc0318205065a46c43448c37189200445b186770cde19d41538b8304fa03b450182670e121f5c36280c70a46324c8158c8f08c211ac5008c85091a110c4ff840318f5046604c866f023205cc81586d100f60f24344866f2056026490f81c7011200445aa843910322da4031820508e2098c3eb86c50e7a031c034832d038e022433791eb05f6055408981830dc21ecc386826705aa26a21e4c32d0132487c0e380890cee19bc33a82a70d3a0f2413e80ed14062124503850b084a30a4063820523a11a76008866f10321a745a4407b865a0434337902b002219dc33a862f16b2313c033850b116607941518c07140609fc5be8049016e444403d90270e622e646228c4d098e2b32368c66f2056487c0e3801116ae30b460b8c3d00c611c4285868900222d5c337902b187a04340448b7b01da031c36487b30f1a1b440fe85350a4d1b46871904c8d371b2406341198132046434d8c17065a05cc3448c19182e309433b8675054e11845bc843f04fa280234dc099023205cc21a86890d351b2e234916a8d37121c33785330a6a147c031921f0cee19d415384610d960cb434d8c4b170a09f45038a030d87108c500469b80c6071c04484690d862df45c380fb018e45e43638b710f8a1a6c8ad46c388d20cb4082806300ce071c04480ef087e031c50086c304fa09fc3ea8c070ede013424c83d300f51b2e90f81c7011230b45bd8c39187603b423480c724221b1c61a87c50d370dec1ee9100886b10d4344c04920991a0608a817c8913012403390f4886b19dc3378675054e118421a832d079212246258c9b04fa142c50143c98cee19d4153866f16fa2e2428583c914051226337843f14022b0c13e850b189d10d633b8675054e19bc6168b7b187a30e4285843f142e0f265bb81e5809a41320b9c0992361046690f81c7011200445aa8b6516ae2d6403180fb08d20cb410280c70d8a1f5c36e870904ce09e413e827b16922d4c04780530232444407f8b4b016604540c9817c82330cb433786730d22121c2ac85328133026440e81190da61d2208cc6d3192e026406f80d3023209dc8b886d3086a18b433a844f091215f208cc09903ca075c318862502320c9c3698b41086a033406c844f0792101c0b986310c4a0c9c33b81b518820cb46158c0117162f1c17e819712510f2622781d7019a036434d8049084e1b44196862d0c4a16c433a8c2b178e329c17e8a8b0d0211742df84031501079608c86d30132319c0f241198da610d41dd8099019a037c06981d303c204642278407223a1a2400e804904ee0f22344c0cd01b201f21e4c66f18820cb490c893d0d12300208cc09903c2074c36984350776037c069844f02a604643658ca50a160f22369d1e901311b460eb8c3917da305c5d9846901f245e234dc6770cea11840da86d1065a1a0436982fd184a2fac34d8b788da72eb45df869b16e11b4661c8bed182e2dec5d9843f032e0bf449646cb8ce6155c3378c3917da47dc61e853b15560cf456b469b832e10fc49d46918ce6155c008866f10322da45b28b510a762b5a340c66f151a2a1c2118a82886b026407091c30e92026407091c3192e1a6c04c80e12386189406680d90c6210d4193869103ae189431685b9002219dc3378b6d18562f1c646868105fa329c2c38a8b155a473c0ba8c81036a24d234dc09901c2470c64b809901c2470c5a081bb086a1a440eb91f5011230ac5e38c9f18020bf408b80f922411a469058435813203848e180df01b2034c0e981e1089e10d46208119823209da244c107004a0074213c40900f9060608780bd88f2039204cc0bd0132024c15d8277089e04660838180817b026404982bb04ee004408c80d1017a06045a740bd8132046424280d101260aec13b8011017a06045ae4119857617fa05ec089017a40ec04c8093057609cc13c8277190245c412f9141238648c40688181002204645b14181804a05ee00e8078823300445aa8b6516a62d2415c8041087e03bc05fd14d0141026604c80bd0e822f9a05ec0bd17ae471408d40bda38a2fc204cd11b017e04645f3817b0e92325c3188625064e02f42278107013230ac17e8bc681330cb4337888711122a1c5468425178e109c08b8c2b040a45e40a786d30da21ecc3e2869b0e1a1b7c00a826702fa00dc04c8279032602cc5c5417b823231020b9c04900f904663188625017e0c9c0088675058240ec0c081f517ae2f745a78bcd17562f7c033810705fa05cc24280e5011e05ec08c4181a0760b0405f866f0ce619d40c0817300da0eec24286030b32122491d8533011e0f2c230855903ce1a44636926918ea2dfc638843f07e6230a348c66f065a22cc45d88ad0846316a244d03b058218c431283270cde19d421c810701ca023c230848918da480463788d116fd1226337832d111222cc45d88ad2306108c17e8c22887318c43128327002219bc5aa8b4d16ba206455d4181a0760b043188625064e0044337867516ae30c461b8c171766019c08382fd02e61214072808f1146224c0bdc4610846223a0b9c6250c5e) (ReplayFast.packedGroup 6 0x433c330407380e601ec15f834903be078c8c3407380f6148c4bc85dd020e01cc049817b0e6901ce2ee807b0a4603c403c80c706ae07d433b81b5020e25e4337912911ea01cc4ae40f180f625e4078407980f601e4063d1c500fd01e633b807b06ae06d42ee81070a4625e4339867500f22f245f18be716e640ec2308bdf0aae14ec21f82cf129d01e603d83570bba0afc291897900f219dc0da81070cde031c28582cf1025031e06b85ff194901e603d83570b12177408386250c62148c19181df12f20afc04680e508ce01e45f58bfd17da2dd403182b50a16432c81d848504ca2fe45fa80c7087e0dec36684290e8a1d9203cc07b0bba189431885230646077c4bc807900f6148c4bc85dd020e19dc1ab81b50cde19d4617912911ea24f4130891702360aa203cc2bf020e0394233808d0a16108c6148c3d1712018c15a80eb229e00dc03c45dd8872148e1a8807a83231f5436d418d856203b4852827d0e5505ce04380ed050a010404e40998f8a1bdc112407b813201ec04880110cde05cc0e881910046006c8588b6316ba02340e890f7034a064c87890cf002219bc5ac8b4d22ea2d245a582b300c2072c01f818d013a1ae43eb86c50d96031c5b2847120562da20c6c01104f209f48d18b5682e719cc33b836f01330264035807b219e024433786310c4a05cc0e88191005e472c1b0832082e7026403d818d00222d740b9806b20f1063604c818d020e01ec0b990ec831b026403d801116c606345b64435812207740c0418d80222d440e0808d057a461403580910cde10d481d83c9031a1614301823f01c200bc0c8409980f60264337809103a2064400d802302160d8403c843980222d6a04cc07b0132004421c8b5c813301ec04c8439a0f605ce02580910cee19bc8e34099a19e02440088b5516c62d445a682b903820bf45b6808d00c60044160903b16ca05e423480c70d8e1f1437e8099046e07fc102827716ad0266160869880f701ec04c8bdd17ce10d45ed806508de05cc8d88bd317ae2f540088b4f020a46145e882b7223601ac0f280791796006c01b8049009e09ec3448b7317b22eac0768441039602fa0b9c09917ba01ec8c28be7086a2f6c1bd846f05962f5c5e882b700222d3c88d806b020e40ec1e48bdf17ca0f7c0b98439179105ce03281c101f2325204cc52300f602640b98c4300222d740829185186231b403586770cea079403c8c0b0546012c02490e3009e09ec5ce8b7f0bba31a20b9c01116ba04148c2806b0cee19d40b9468980d6074c18981548a47148c03d806b0132041486045238d120cb42918099089e01ec33b867306d61a5c00e91850d2203fc047801116b201ac33b866f0cea0b2c34b820716a60a8c13d80b3140607c482b88188d2f10d4165806b0c4a18bc11e8313233d1a460088b5916c619dc3378675054e2d2434e827d2056281c50184610d851a2604c807b230a148c035801116ae041461b8c2d0cee19d40f280790546012c02490e3009e2e5c5bd8b771866177623181990882244a291c09900f6461403586770cea042c29181738bba05cc08582bd05bd10e686f810b057a461433b86750bba10e2340c1d301c91776035804d2161148e008836116b50f2615e859b0bf50266339867706de01ec1e4809900f60af48ce426584ca2fe40778b7484cb03e40758b84831b00445ab817916ca2d845b582b708d201941bd83df2289026603d918522362fc404c8c6d18e6142c3a48c7308e22fcc8c2903b086a31bc0c68c6b04ca14ec032848d818e1b243d9878d0a4d026603d809907930f24227443985520b7a04cc07b230a40ec1e48098886b12148ef43c98cee046c08382bd230a01ac33a82df02e7437c154411b809a41ea04cc01116ae0cb4348407b813201ec5ee817302362f9c5e68bd7243e19bc0eb84870a662f845e9902b17be03ec2348011169e0414031808d17ae07ec0f28bcb0402091c1e481cb1756139421c8bda879300445a790cd079209e48a58b72823705cc03d8bdd011a02645eb8bcd243e2f5c08d8bd300c62f8c8958011169e019c0f28bcb048e0f240788b7285ab024c80e407b813201ec63681730e92079c60e8c4300222d7416a926918e210d40f28c0a886b121c23482b100c602241008247086a07145dc84e518d610e61bd83dd0d2d10d6123820101f611a4158806313590b5660e8c730a16310c0088b5d03ca302c12382d51886302c33b866f0cea30c4151827b12e9099e16386028233019c026807c80f7046464b8099023205cc337807b2056487c0e3808918aa30ac64f806308d203ec06386c50fae1b74384826700220b545b6426780222db408281c7011231048e7820504ce09e413e8b8b229644440c9868117510b5608280670126079421a807880f705cc08c8099243e071c044801100f62d8c6118c491926019c0f28063218a303c12383c901e22e0a03dc09902e6046416a807a87930a1407690cc85ab0f2490f81c7011200445b68ca500ce079486282d501e22e2a16acc1501da0a1416a43c9812600445ac810503ca0f2421ac01d0092256413a43c98022412c5ac407b813204640b9807b002219dc337867516da31048e78ca503ca142c1518c1504f6280a03dc01116b230b403d843485ab30ac60a8063048e4332167d12911e9098e04986770cea442c139411984c6)) (q (ReplayFast.packedGroup 6 0x80c13f90d297df16042f985f501752fb607180d1047e007403e4bc988fa2f223c4c78b0fe21e243d285df0c2e1a0a5f5c101016d069e15182a703ca069c14e86c50db60cb43614be9816206e25f2c2bf06912f6e5ed837297c7121c81f4be1a0161a0a5edca8b0ab12f66346867e8293047c0c441438292006c0a14bd78bae41625eac4d30c6615ea5e9c4b30e612f3625984d2979718f43ac4bc9870a0f425e3c5f50cfd2f0e5de84ce97831d64352860e977f040c05b4bbd8efe1d925ddc4b309a92ee625984d8976f17b434a4bb5876213622f1c5eb0fb21e442f14bb38cb213ca5d8c65906412ebe25884d6975b0eac26d4bab8d1e15421c0c6330afa15ec02d838107712ea625884d4974f0ec42c04ba38e6e422c8dc4ba183f60db2255c4ab0ef52e7e2b18034973b12bc5cdc78717331b642654b978c861dea5cac7cb099618643bd4447892617b42234b8d827a13625adc56316b52e2e245853e83f312e428d41f383f207cc0724b898f4a1d625c3d16906652e16104827097071f2c3d64b8197221dea5bfc2c523492df60318757228643848a4800b04652dee00d822a8c47163c3cf862296f3015405a4b7798f2495c1bf846496eb45843a84b73878205de0bb8076817b075c08680bc8f8701843e19065029d2dc601e80f304b20fc403b4b6d87b60f947c74b6b824a1622297c52f16d312e428c4b6783b204940c44b658bee118a395c5130e552d8e06880cf0bfd2d860838b5f809e410a5aec1d902a92d6e2b0803496b312e4294851896af047c0e88b55834a06225a9c0ef0086110c0504b5185be038c2524b4f819a0b7a2d3c10f05bd16862d085a70c710e1e1c483870c712d368e483be9697022c15b90fc80f301e47cd4b4987060ee25a3c36706be19fa5a1c47707a12d0625884d291430a6c4504b3f86ae3bba59ec40107a12b9639082f695b31ebc56bc02f027d2b1e1ad867e957f07840aa468180d21a0255dc40700f92ab608784a495571bd41124a8d865a071c0be4a8b857e078c0c049ad83c626b2543c4b10e612a0e29e849894070ddc1df4a01890e230a4d6c2cd20ad26a62b8863892f3110c04f429f881e42fa14ec29f053a19fa4acc56d0c710d561aa867e927745a43ec493986fa0ee2494c76124361ab48e48077000e0efa489c23311eb1c0c8e483c291a3064c09f48c3859a1802458c37d07a11f86026904a8e171f8438548a188b602da152c1df0d310a86152867d0541223e0818459016d0e0e1c183810c71221e85b86829093012c82548398eca20763cd853e90330ac4123871781da010414287168fd3175c85f476d8eda1d923f2c57109a51f8e37f9063029d1f868bb8374864b196418f431d863a18ac19247df822e053a38bc0870e2d0636043818c817f021c05f47dd80c62fa23edc0eb229d1676036859c8d27019434944eb89d613b23ebc38520c11f56045913a8f9b03d48bd47c5857245e23e1c47122711efe03690a88f7b16ec835442780da109a3d9c08723591ebe02b822a80ef017c03b417d811205f2118c0630461028604380a084d3022c134417f811205fa0c1c08903050f0e03283c2878301941e0409d810e02721dfc065077d0f1e03283c6878b01941e2423780c608da119c063046508d60318234829f01840a74429811a10a204fc087013d1ea62498ffe85ef18fc17b42f58c7e0bd217cc63f05f1133e31e84ce899b18f426644cb8c7a132a179c63f05e509ae045826a8cbf18ec32f46638c76198a264c63d09911e8e03491288f3b1f343d1472d8f9a1cb236bc7cd0dad1d8e3ee87628ecf1f743b346e78fba1b9a3b0c7d523dd1d1e3ea87608e771d1c39d47278e8e1c9a389c7470e251e6e3ce879a8f171e743c5477f8f3a1dfa3b6c79d0ed91d7e3ce875e8dd71e7437547a58f7a1eba3cfc7bd0f491dae3de876a8ebb1ef43ae47918fd21ea23c7c7e90f3d1d163a287908eeb1d143ba478d8f661e32377c7b30ddd00563eb80148e971f5c3a546f58fae1bd2338c7e50ce11d963f186708ec71f6c33847598fc219c234ac7df0ce1188e3e18622802b1a5400a437580c60dd23a9c63f234d1d3e328866a8e83024c844473f8126421239ec05720ed09be049826e8e6b04348234431812a10c205dc08f017502de04780b6847b01ac11e4433812a10ca21bc095086d09160358244848301ac120423f80d608fa121c06b048509de049827684e3024c1384273812609ca13ac09304e9146e337851a8a3b19bc28e45198cde14621e8c06d07a1055603481548103019c04040b5811e02d2059c08f016502e604780b880fb019c03e472b812240220c5c091031506260488188831f02440c74073883a01ca38ac0930e691c46008916e8e1b0424824470980d64002380c01116d11bf60088b668df300445b246f780222d8a379c01116c11b860088b5e8dbb00445ac46db80222d5a369c01116a91b460088b528d9b00445a846cb80222d32364c01116951b1e0088b488d8b00445a746c380222d7235cc01116d51a760e9869980d243ba34bc7230d231ef438846618be619fa2c4c06903a60552291c5f705450dc615980f705b10d0e03481d306850da6347833520290b3e067860084cb008c01883d082f714cc25c851c81e33e0c1268d58818f0dc433d836880f33d2c17e8e9e80e701ec318862500e6) (q (ReplayFast.packedGroup 6 0xac048817505d23b2c6d98e7b050619c439d833105fa08f476443a7900e204c1d3816b012a024c2f9880d102220521d3c801074e0ba4323863b0ce21d8c39387c90ea60bd432f821b025e16ec26a86330af9211e39881a702d60a04643884704c217ac174808f0052006404983331b9e06640a08e4a908f236c323863b187a1d8c3e484ff0ef5210e805868485032e541408896902309842118f7a85030ba45ca8337011e02440db812f10f246e438e916911d2098419e832e834f1cc44238851034e0a021d3c5eb1029069e29a863b10de035c0648095011e17942f881a708c60e9c230428190a20a0429a8287108613dc408484391a617ac46d481183ce18ec04a808f10861e6c2a3848b200a1f243b185e50be211840d34287866e31a2140c16b10a2191c31d808f0126204427b88010ef61f2484787630ea60a1c1408dce90ab17c40d34851900a0cdc633484782d6211c4288891100e224c0ba81930a6a034c064809110b52146398863b0bde21ba423c7310c7613dc42386470ef61f24427c5ef0ec5211e627813511b1210e31d87d10eca40146274731908e2154423816b188a201c42b8095011e024442187fd02ea36cc7668e7b0962134c768850702c2213c6808731081a214421f8ece90b707f40f68ec0908718ec0478091066e2e540db885b025e408c42187c9211e46e242ac84305d218ec42a84ff026e0bd439287270efe1f4c2659023095e31421d3c3a7095136fe17a8db58e4e1f4c3bd48618bd22182651c08f0126327e2fa82a6993731bc4134c9785c604cc17a4c9585c60bd25cac337011e02445ca4c938bd622ea642c21f05c632141794c678c76313c4348c67189932461818807026621d2647ce15032e362a44dc6470c8a226a645c7210ea532263e4908f0ea5321e3fc88010c8e087c3a98c858e4e1f4c637416b82d60caa641c64718fb18ec63e4c818f9631ba63fc0d501a602541a4807a98fb2e44637c5cb0cbd2e560fd81b491b318ec27b87650d2a1dfc5ca48d38c76224446c886f9722408a0d3c5eb11a505ae04a868d02d60cdc634836106a607ec03d8c6f18fa21ac41181a710862204130867f10f2035c06480930be621bc253849305ae3dca0d3c35306c20cdc04985f5034d31f604a833718d20d4c03d868d011e024433f81b7025e0b8c17a908b0bca18fc34a4c71811e00a400c809118e131ee09b82f50f0231de27c8c73895e132a637c88910d218fc1728c6705ea1c9c6374c71828a06da637c09500f619fc2f2867098cf023c048812f036d05ae0b580290032316609f8ba8900f02540488c6682d700a400c813f0192412c622808f01260244181816b11122014434889105ca0bd439286eb0efe201c62c8c81012a12bc4498b5918de225a62cc80501a6032404a81e703fa067c0ba887396b2224a403cc7118f60d4c7004303860604d409988728607200409b881082d705ac0148019027e0354015823d188a034c0648095115e204418181fd16b23162181c83101920064825808f012231ec639815f02ba33620b5c029003204fc06a802b047a03248258c4501a6024c0488c7d100e20043fc82e905ea1c7439287290efe05ac6398303198e32fc17e8349199d0c0e174815d02d231c41818619099531ce70b8cc31bea0bf41268e1b06a238620b5c2e910020bd439286a70052006409f80c92096024c04881e706a605ac63b8c7298fb00a400c813f01aa00ac11e80c92096311463e886b104e0b8c17a87250d4e1dfc63f8c8303ce0d841a9816b18ee37e41268dfc98ef31dc0b082fd1c8505ae0b58ccf05fa331a641c095011e024463d8b59116612bc640c4cb02be05846614c7f81a6032445a81fd18dd31f60148019027e312462c4c7b9be636140cb8df498b30354015823d019200648258c4501aa034c049809106923164639cc711c0131660488c7705fa31cc62c4c77999e05847304c7382ea382a638cdfb065a37ca637c4f903da3872636c4cb18d70bd43c0c7270f0131a604780910369319e259851c8b27164c31c4c618c7e221262dc68d18b52f3e3ac86a50c0d0cce049809106662f3c49d4c5f8bd6098419985e10e731e9439c4c5b867a229a62cc33d1125315e2af863897132e242f04c558bce17b44694c51812a215c5ac885a987b179c2f78860987730f461d8e1b033236fa351c6a30fd930f661e8ec2987f1c9c61f4c4f8bd6228a626c2e520b9312e290850e989302540488c4789721472622c02901a60552621c0d501920b7a620c6a50eb12e665cc8694977b2ef42644c3f8fa6197a61ece0f033636d261dc195032e365261cc1991b8130de2f582610fb245a41974c35842a085c31c4c3381160abc8c44c31840e08fa59ec37d167930be0fc9256985b03b407b8cae985719243424c298216309e0ea80e4984b042c0eb80e498470aec16f47e78fce1f1a610c4af0a1d30460348c10983f10fc21e8d96983b18ec5c8900497072e0c2f04c198c12305e35287ce982b30540ac81671d75305673b81611c0d304e6cf81611b09304603684f0860b043407f8d9c82ef11ac1f0817707890bfe17f861b0609303e01c8c0d887e027a605c50b0851300613e8c00980f0abc1588dca9807015c0a24c01813a22748694bfd838a045c0be4bf98f361d925fbc093058a03925fac2c904792fce02d803497e3) (ReplayFast.packedGroup 6 0x3d8a717cf3107ea3cba701ce0307ea0fdc7f54e039fc20fe47f24cc18f921de426747db8fb6019c0368cd300d2380c0b08e6a8fb71f6c1f383e51cea1f6c5f083d31982226c1ed83e11cce3bbc2bb8e2e9ddf01ac7208dcf849220ca660c7db07ca0f847398e7100d2152c702815d1c391f6e0338ccd19b6330459f86510d16336433383dd07ae3d0c66b87db19a133060338cdb17c2019c6668f7307ba0f8c1eb8cd719ba33447a187db0a0e23aa3edc06707a6017401380170a522ea477790250aee0ee46618cd5198a10ec22c8dcf011a11bc65487db19813dce0338cd89e87019c0358cc705720ac4667835119953bbe2a58cd907ba335a5f0c53517c13b4619b813e9d9712a46bc4be197c20f4c06e80cb09523b2a766c55f0af91f6e02087da9a6f18cc31384ee91ab235469b475f8ebe1f42765c495167e037406d80671af23b2c3008d7c9d7717642af85809d3f036c06585f505bd386e28a853297c33a7c2dd849517c20f9470d8be107ca0f6c74f849507a62cfc06e80cb00d612a47b48fd70aee3ccc124883c97c32cfc75d850109ea237462d88830c8219644528c9517c21c7275dc49507a63aea765c50109ea2374761c65518b53aee06e80cb00da3b0274fc49507a60374065806d1d3e3aec1fc8ec189523f8275dc3d301ba032c03684a91fc93a7e1f283e7092a0f4c06e80cb1cf712a47fa45b7a11e0be22d9c5b70c4e16ca70dd07d0cc538661ed8fa89c1f15cc33f4bb589622ed2703c6430d0537ee2fb80b108c937ce1bd84289b9f036401190aa99fb1f2484782f2995b32b46618ca9032e3302656ccad195e066467e4cad833606546564dcb96ea355a5b9c013000a2dca5bac3e107da3e92329cb75013d03c6329832901e136ce09b84ce993701b4035806707ba0fd46984c93848e09246a64c4f81ba03640368069189d32467448d2302ba3b72643c24d02ce38a2636cceb02b6332a633c65118b53186035806900ce318467381671bf13186035806702c2056c6634c5b80da01a4628c4b109dd313e27784b90a65300644a88e5045e20ca5f4c5ff0b6d2cfe60880dd01b201b403485330ca212e427748e991d201a403388f19aba057c67648e980ce342a3f1c7e3046d236619b81fc903b2f843c946878d0e20743f848d5848e353a469c33917d122de84587968f031e048dc48af849a092478d48ab9052222c11788ca914f17d42c148a38abe16d244dc0dd019612a244bc2b10fb91a4e349823291270ddc1eb83be9123134c0a2486b809221aa444d05f07a121f624283d090eb0b2493042cf81a20b3a371c37f0861144e28990aa80070cb413e86e302fa000c00788748dc71b8c872870f0d7a1f54002809c90f3142c0c14875855e30023efc1c50fbd21ce15a823690df10b4297486b81fa01f2434c1ab0291216e19c81b50372047c855485783e6155a407c8570ffe04dc4074857826a04cc438485180d608fc01580e49097191432e4847896220de32c8638904b1a3c8364815809642fa409c6190c3631b23d5c4b90a322f2427947898bce14843c4861d0c321eac2ef481180fe0b342fd47898a42179c3c4850c901b06d40d98051016d20062af88128fef1d643b584488f531964274450d8a4214323b6c76d0f511cc62ae85de8cd30ce42fb80b1054d0cce1cf83af00690bde02a80ba845b18fc645407982d601e4346866b0ca201e611680d500f2069c19a816b01ae023c04985f50bfa0a9c15482d104360354015823d05ee23c4453883f045e3d5217bc89b0cbe1f243e7908f0e0e1d4c434887d1ffa208a116c16b0b7608b417b80f10666109647885c1107d0bde11682f70667172c2de883685ef08b417b8651107d0bde2dd85c111e20a0e3469058845b01e40b580d701aa034c116864f06920bdc14188a685ef035c06a85cb104a0a0e19e85ff1f45096e2af83cb0b6908b603c81a7066a023c049822d0c76172c2fa883b0552208c2f3821b191508b60b585bb01e201e40d38335011e024c45382e90bea23cc15488850bce086c31f828280f305ac03c85bb104e17042e588b720a622fa078c68d0cd101e6199821b1112069c19a827902d631fc62280d50192025404780290032024c015823d104e412c03c82ef10d60b8c2fa88bb054e0b44078822d045e22dc2af825b19da3a9403a85d31155096e43587f7011e00a400c814d0caa18e425884b9115e051445981371b26108c2128ccd01d200e405f40f19d16096c69681590e0a423c17b40799d3e3d2c6ac807901e2057459f4333834e0cd404780930bea0aa2141c69521160bca0d3c1a7050622fc4448647193618ec4258c9317210a0e0d3888902d61a3439886510cd2174445b884b01ae0354064882705be0b5c11785fd1e85069e14182e9034e05ac63f809501262004432880d100e238c19988d5102223ca199c8f310ca31842f58261100e238c61b833318b605d440b83370cc120360d3880110ca0a0c46f880d11e5204e2e9857a901b18f41748805867a30da400c16b0501188e11786228e771244303473181aa0e9e015823c8507069c0b588a705031a343a741a7812a1cc40d382810506201444b8873189e18ec3ec879102ea313c45182610666187c2f04283988a05ac39881a70502211c1d382830bde201c43a863b0ce21c9c64891b8850718ec06a808f0126)))) (q (q (ReplayFast.packedGroup 6 0x1d3e345874e90c317c4430472b83ba1caa6bdc207047935de80b828a9ae71ea434e4d4f857a090a6a5c207048135263078c170cc5351e31b832296e70ddc1e1437184f60dc2133c48104cd1a4e5b986929a53078c2994873840a21ca61cc5ef14492cfe59f8c391d89344e32b855f0b5d26e62de85cb1371144e09585129a2312cc28d4d0f83ba052267fc639070633d62b380349463190c518868288530de421e842899e7166443e473f841e1cfa023c04707d60e5a678c47f1c35300609290d89137007c1bf88908bf719542d745f98bf2038c2fd472d8d0a1fb4396879d0602187c2c74895857a08fa3edc05501650e561f48443008603bc235837711261d448a1874b0ee60e5427c84988d3f022403281c90d3e224a2a4c37708d62d4c35d9143077d009e03483d30a92300444a802707ca0f8475a889b00d222546008549004e0f941f08eb50fb63adc2a58ce382c63a0a013c06900ce04bc67b83dd07ae33d46788027182201a40338cf70a9632ee0b28ce28133026435d4cb981ba036c2ff4cb3895e1322434c20110d130ce0978ba897f32fe42a34b6d8a2a062a387d0d30e1e30ca59fc19b032a36da44ac89502b21522013c3d301ba03640368069004e005c2788b3f07722eec29948958a92056c44a4b3f976a2cfc5b684f509f623aa44ac067180215241e981571a2a22546b683d51af204bc44d84db195d22561e98549025e32cc03381571a2a1bf41b2835d0cfe2ea444a4cb38a92019c659815902b63572659cc0100d2019c67683e51d4530062a48c0102b201b403481671d6532be0fd880e99572d640c54c0198021522603c08b040a0052600c06d00ce35c4033806d00d2056c6794b6d91ae140446e4ac78af623a631984d881430a1405048978abe15ea1b1c363158d1d7e3af83fa8feb1c9c17c45498a921f6e28f8c108d7f197c84c82f48b871a3c33f835d0aa915361f08e708a931f6c2e185490d1e15341f083e50d7e1fd47dd83610ab11fd61e983db07ca1a3c0088023002e1fd444b8ed10cfd1fd606e80db01963eac47484a48f7b08143ee46bf8b8615242a686bf180e1f6a35fc68f0d7e0f941ed801107a6037406d80cb00d601a402e80250cfe225c7ec8eaf1ebe2db42a58c0101e60ac478084a51faa06fc21d85f708b611bc1388deb0f7a3df235fc3e507ce0f6c1f080111fea383c7eb454d8fb6170c2a4868f00da01a42a686bf07ea058475846bf80da380c0088fe107da1fd47e8454d8fb6170c2a4854d00da01a42a586bf1d6605747814c9b856a454244bc0dd0196373a35fc54907de170c3ed854d0a9601b435f88971dfd23a61ad901505bd225e036806902ba3ab23dec0391b691afe06583d301ba12942e187db0a921a3c22b8011180e19fa2a6c68f00220f4c06e80cb00da3fa41f783f51fa63f8c2aa86bf1c5d15262e187db00da019c61685490f7a15346b88d6f1ae60fa444b8d688a9b01b403387bd185a15346bc8d7f07aa35b444bc68f0fe9153603680670f7a3044616806907ba0f5c67a8d7b1ad61fd42a6815f1a251f9e3f38b8e8feb156470786bf8046005c0d7813e8a93170c608854b11d20f4c06e80cb094a170c3ed8c110d7e1fd421d854b0a9230b41e980db019601b4034806700ba009444b8d7119ee34546918d6d037e011c603867f180217dc22d8d7705be09c465e846f1a9a32ac0758e7b017d301e01180171da1225e2a5806d00d2019c44b8cf302be344244bc06900ce0f5c678815f1a1d21a612388968feb30b40118017004a17cc3d7903506722d040a346bf8fb6170c608843b0896116422b88690a9630b43fa8c070d7d30b603680692145301e01288250f5d1fd603680670fea40d41ad8d4f1a920f8c6a6486988ae1164225843b0b861f6c608854b01b201b4035806900ce15dc35f87f5206a0d2c1ad88691a8e35246958d0919d6352c65b8cff08de03ac3e247f580ce326c36e46bf85a21afc19a82aa8d7f3b2c0338c2d01b601a401282710fea301c65586bf19ca348c0af8d048d7f01ac03480670082028435f871b05b2091c69a8d0702be339a655c06b00ce0ac41578d28980f019c616806d00d601a402e8cb9195e32c465d8cb31956301c0df824708de4332765c0db00ce009413c82711cf632c413d8cb49d8730fc64a4ec18bce1c8273dc27d050a3462717c67f1b9f115c2524db584fa02fa660d22b0db5326e06e806b00ce009c92c807380e61bda600c0dd019611342524be19b6a46e244ac027002e17cc1dc45c398022f8459f88eb1d8623942e18894980330045f08b3f11d60f4c06e80cb00ce235c27d8c9b198235b41ea8eca99832f8459f88eb11ae13ec0338c9b07a601b41c8889b0f7a33043314c9b97c22cfc47588d709f630041e980dd01960f841f38c9b1cf60374065806b0aee12a47b48dcf1e65326e1ed83e107a6037406584a91fad30065f08b3f11d60f4c06e80cb00da019c6008c9b11ae13ec6b88fd107da3b0264dcb4118032f846008e2f0762122c59f88eb00da019c46b84fb1dde326a717cbe101ba032c1e984a91c5d3dce30d82f4912b2f8459f88eb18b621dc32c8b8f112a1f247a1d08f192938be036806b00ce3d8c7178d6e98030f4c06e80cb004e005c25183b91936316c32c865518013bbe6b88e2f9c0615dc6e78e2e993701b40358f651936) (ReplayFast.packedGroup 6 0x17b45e051c7849e096469651c58bda31f25bbc39309ea3f5a3f6c7ed1c0d10ae2308b770856416a8e1c4ff0a0e2bda226c44d0cfd470632a85b0a08313bc55f84e88837106c820904a909b009c42651a78902469a8dfc3cb083146ee32b85b0a363306433151af803205148884b9b9736143a3c3c7870fb11dc69228770a143193c34590a08d57147c35551a585c646928d6c12f22891eee0f387ba8e8704543a151a5a34a135250bca87142d46ae32a863919eb159467a514f8742136286ec6210a1d428e1e584128eef148485187769843453c86e85e0917322e424c47838f0630823a3c7470d6d46a6102870f855e1c3a421c8430f69469e04a91dca34b04bc82e51a382de06ca8cfc5d520b146760ac8e9a903b20742a051998a0614fa8cbc105037146462ae918f8c9a08bc2c74445884611128c5c4ed09de120c2995189892211128c3c1b3036a460e028814498f70b8c63d51818af6016c115500fa01e1dea8bfc50315f1128e07084a28f5b19143d68be6a2fb172c4ca4e0f8c76383a8bdc5d7050545e616b8608a2eb0e4475d5171897618e28b7c5cb05ae35223c3c7830a1d1b663c386d9196545b63278666a2d744dc8b2c055036d458e199857aa2bf0ebc2bf515d8ca21744333515b85c6456609b905ca2a304dc17c514f8c961a0a8a6c47f086526262e58988a27b157c89e4c77826e31da8a5c2cb0479451e1e5841aa28b0b8c82e507789fe41da89fc55f0afd44f61e585faa27710fc305513989921dac3be507da0fa1dea77ecefd0be217a45124efd961a17ac50a49e593ca3bf44f65137836606dc07f80b6a26b007401983b89703137c31c461b8ce21c9c179861b1701312e2578c4aa26744cc2f485eb143144ce58c85f114592e0e5c1865ea25f41d427449d58b7a2752056c5f3003e02b41da9016a25b13e427e8b029873179c61c472d8c961cb2895c2e30c8e0c02817c69d205d44a624984951499448e31d8762a23f15742f0511d8b9216fc53e511b8926181a88bc5c90b96260a7e5c5c914a93f2631d8e029dfb17c452f4ef99df23f2429e8efc9df314e429b8ef89f8f3bec7e3853b1f954446048808f036d442e2b18218a0bb18fc82e5017a02e118a884c2bb04e144162498838a2030ec487ec37f086543ee21187889453179c2f78a28a1bf179c86f50f9a1f217a42f58a1ea1f328cc2f88b1c943b179c50e50f78bde27f287ac1f706dd43c617082f2a1df30645c750ed8b7a181a7d2c5f31f4943ae0978bb4a1d30834115451182de144230bc5df0c2e1a12871c21f20c1411e3239046a1bf17bc51950d78be61602869c3b109a543361bf8436943b17b42f78a1ca19712c47bd50c987622d022dbc5b70cc543160f6819ea187195c2b38638a18301d40b650b18c6618a48584eaf8c763aba85ec63b170142c611c85b8a1531eec3bd50a5825e3252757d0470d2a186c757486981ee21a2851d00b212533fe32b8cfea13312cc02d805709b142262f58762a10b18fc3b150798e4e41e283dd08b20f3186c1795077826e1dfa838c0ff016531ae63584cea0db1e3c3e34b9f8b0615f41da8b9ea0d7190c823500589721ea262bc65918ad2ef631e8bbc99fb33f480250638caa0f2c274506185c60bca3fac7f50ce127962f585e913c9415e27b81390efd414e02980b49f470b44151477f90263e8a266c7650e420bd43bf86210999412608180b49c27384c71181971b49386e09c8e1b0999411e31f8b80a0870e1423e8432a083104c027841a99fb0b8c67e50398abe409e32a863882570e2c095905f24ad35ce6b984f0a04711d4254501f8b6e1dea80ec0952006134c26a837f027600d280bd25708ea11925c6c03124ad0ece1d98b8ca02b0cd45ec501196ae1552466c0271199402675d8582990300c400f81448f5b32043d65001892a17343034fff875237ea7fec68b0cfd3fa625d80349fcb1e443da4fe3871a495a7c7c55d0c8a1f047c74c4d8c7e31327ecd1b91fab42645c74eb189020b1c7584217842e08242be4eb184ee00cc92b47ed9d621fb2425c5bd10953f4e319862709d13eae2e4865c9f4b0ea4400418b83b204940c54fa38ef638be3e4908f0ef238ba7cdc10d09513e3e3e4865e9ee71d8c34a87c921163dcc32f4f038ba2157c78148978ba2225a7c1d0db0f6e181a7bec6490d053dee32884e89e07193c2d74f01a1160be22dbc5b70f911436257850c9dff12f431c4bb3897a05445d9412d82a212f40964eef9672148459a4ed1804a036c13b4ecb85ba0aaa762c3a90b013ade1da8eb384521602758c7cb171d3abe84582f49d5b18ec31e8a6a9d071d8c3e48b8e90db009c4364e7b89ea13dc5824809804e2022462c0271189108621086849ce73874738853b1ce538be2658e1b8c420bd2707c6431701380e5c886629bd72d9c27940038566000a5a5c1c716950636031818c985f1204617469f88e61a7a2c6c6490b19373e082808082ef03d40bb47c3839a1f0a050c0410141301e0318c0690f3072443c497981de25e2614c2bf18511f5615b87d49b6f18ec808442988d210a2678c1dd19e12db60ee8b6c90eb077c43a4be78bce1cc25aec12516b9228608188a0884f041c21347b381d21eca5e8c089011a2f740458bd1245e2f9a0c7c66f031e00c487580e124ae076c03d4db58c76408a289c1dd0a25)) (q (ReplayFast.packedGroup 6 0x6d2371c47f0dc54a5e107859b047d4a5602c813e85b309f415782d8955b0d345564e7da3ba04fa681c35b155932ae0c786c4955b19fc22b8aac96db079c5d481932516340c08f868f0aaa2db40ee8caa9a0701640cb8193027e0474670cd0302d2057c6704d039a06057473e5293819a038425250fd88ea43f2948c2e906614a3e0ee8188a51b016c1d28034a517079c3479289a16a15624a4c04d045617d42bd4947929214844a34fc78d16156277ccef91f8d4a1e4998903045e2582859c55f21654a1610782c30479250608e894102a94a0e6bd9281809a033c825527f8096051255dc10f157549f65be83c1001b003400987dca4f712c42764a8387ba2a0a93ac37f229930161658242943725c450d85cb143d286e2dd865112e249d482c86790b82286c1e5855f112e15f41d78c050b6949e63459058a4ef19bc33f52758b9a282a939c565079a16d21c6c6330a3614741c6914ca4e318dc31584eca4d7289c27c8a2ea4d3141427f8a2290b31a1419d8858a3b3400c26951a5868e031a897c79f0fdd1d7e3af865ca1db12f427750a98c763a0a6dbcdb706de0b448774f839f06177a82dd05b225d429602d8dd49e871a2c33349c58bce17b44e246a38c961a8c84940bd817a11dc2744e8983a2062265cc21104813046049808f0542207a477c59f1679011e21e804691d711cc44948e588d6224a46ec46f06f60efa0a7c1cd029d235e3bc875a918f057474448bd9e9e0bf47cf488381e601da43dc74d072d1db62f6876c90e33d0c3f54867827232523ddd0a509ad1dee172833086030ba418040d9985a0364011867f066e0622320c6410ef6194406e80d90f7623323bdc6290cb21954320877b09a6009c4338659111618a41d891a50bda2302433c0dd01b21eee608853307562f323bdc05d10f6219c6da87c72016304428f8f7c8c831944320805d00d2019c01180171822147c3bd888310e213dc0a28e0503ce13dc854477b80ba22f4608851f0c8201a40338023002e14140a2877b0f76381245ec6550cb2194447788dd026e229445e91b9067a1c748058c2a9067305c32f405d906632e402e48778abe01b403591d890b30b441b5405d80ba23ac013917b118d017693488e50c8a31bc3e3900b0f9e1a943cf87c921b6423c2e58027118e3df461581cf24de216402e887723721d4c09b812f0436235c1d588e78bea23a42c0405d80ba239c32285e717ce15742f090ed21de11c42c7820524d549be2e582d70bde43ba935c0fb0e1d49a6035806d0b66009c2e988c6a4cb0eac4005263858e498661a8276a45f16ac8ff4b6581622d9275bc5f71d6d2e9e2f98ba6814303b40504c8d8bea48ba643c66f191a01fc83a807a91370e2c44d43998492321a022c04507c60ddc2638398978718f45e1525f85ba0b6c072414180b20a4c0a0525d8526477a92dc1392371495602c83b8a4a704348cd46e98dd246e2928c1331b7d493e1608c24a49b179c2f68b1c9cb7396c6ae81591d45492e15582a905b609da765c521212502960528ecaa493013c85f5247811e025423152458122025428e524382a213bc90984eca47f0544191523da406481207ec0fd016d48ee2b083a50af5000e0768002a473160c2be8561077123262828507119148de1ab807a8b5316a431c5233866e07ec0dc452f8a32147429781dd01c948c632b85b4896f12cc25b90aaa45f158c113857c842f085c13b522d83a242aa915c1b9036a047c60144a3894614ca8b8c65922e11b6679a8d7f04923db2286c6d90a190a261308288a44f14a40fc46c7930614044c545258dba14943634f75874a12d426c4f17843e26aa77fc6551dfd375604a92269ba319bc9154dc79b8e3dd46ea827f1e3d371e6e3827b050a37426e3cdc704fa3c5a660c6dd00f63304368522ba40620da8e7c187239d09ce15d8272906f12e441b522984c20cba251c0cd094536de19d8db68a4b4354292827d0db525e60218978a30318d4105918096f700bc5bd50a7985a06d40dc8091243a047c853805900f6489e1bf803495732ae455e84fb159d2ae627b8ab8a44b10dc2b0837f0b0138166718e1d19b205747025223939208bc5924ce39a2a338c67b4d1582ae056468a5221858a09da903d20713dd330686a8cc0a43f1efc277521d806600bc33790ab21e6038490dd25900f53ab631f8eac8e870adc3a14c4f989e304290cc2c9047d48565e4914d09d11d0e1968742a427120c1e8520f8982061c9079211a29a1472907c5190a3610cc0c3905ea41b061428d4829804e22bc41451e1a3c239826a2c657240618e2457cd451a3a22bc7854ab98a022ae2905c21f0ea548260f184f0a40f292c1308a7ea40b196477f520385d6480a447c055111d47ee07083d09f1f18ec7c74d45a3f63512901c2ed006948060138828a3ff0b2c11f51fd89fe1414579500f8c86403a8bfcf7f1f9a0cb476b512da25a45fc59451fb84a6091c69651f9817a13c28fbcd611f0e09347a951f5866647be32c84bd05da18e28f5d003006a04ec26a51e7816211828f2c7a923c7196431b831ea3c33aa40ac8d649a8b3cf44578d44a3bf01640a251dd8242048c31c51d98ba2193c2da51c7a38e3cf41288d44991332245c751d58c72049c2774b77891e2dda8e9c5ed0ce1474605281b483e707cc07280a510b5473e260851aa397) (q (ReplayFast.packedGroup 6 0x172441585f30b650d3e01087f90a8607ec1a78019005204fc0108303175a1724099880a869f0064014854303f604fc064808f012600ac825834f06ba0d84651822b084a39247138d8f19920964142881e869f032400c904b0052150c0fd813f18923334399834f06ae328c72782590d211cce04a8e590126392c0488e0d1cae0cb445988ad084622ea2a1c0d30192150c41181fd066e023c04985f50552086c01085cb18aa1cca411c0210ff3172c41145438a8600843fc85cb10691fe62828e0e8e6718ec64588268d230064014813f011e208c3fc882d103e04cc04d8d928a8721544308a1a884b00842e5883a8043034c0648029004234ec476842511c6201c2a181fd066e46ba2a1c80711be13e404780910d2206c42a181ed102d1a464038029003205122a1c08f012206c470e8135102d109669d8dc3102e0a1c69d88bf110a18fc704854305a2109443285eb0eb21a44144821f107d109631f8d3b0b76109465b8c8b0abe17d439945439a76370c40b8337117e2214172863f011e024c2a1866905424934888821b025e2b922a1ce091a76034c01081e7110a142406b85331a76008445f886504c217ac31f88ed012614842a186051eed382669d88f29b87142469d802111da035c06980c9011e00a400c8091032607b40fe85330a42370c7638199027e387a6ddc4b1215d36e604780930cf219ec1544d3b8b760a0a68cc27f04fa38a2010c5bb24f2109401083cb119e173441f4cb78bce23ca647cc8f1c1132d66dc8ebd03323852658c25104b2095c78445ffa28623722d9c3a9248d00862d985ff004131a619c8c68982306646dd45ff8b7603c421245b3804216ec68980d701aa17fa010c5bb004201e2075ccb501d632c413d8cb681d709f413f8d1a8043032401080d301ae035407585ff0b6520ee41d8c1104c2209a65accb51a320a1469d4b9f8be62e7a8f9c03300620bba8edc5f30af523a61d888e9174d3b462f4876288c33b448ed442d806212fc28e928f0a31061619c80b10bee061c0c28035085a47cc334442d8bee0b6c92f842d0a320604230529f8cde2b6a759c5f5076e3aca94dc2a9020202d2945c563044e2e9a929c5e72179493e0c98652987f191c61f9060a47b1aa43d3510983f61552868c2b1046542e622c8b788ca703bc46e843f0ca542de2828b249fbf256c09b89269f4304dc53e4f678cae0c9a7a0c64b067a42e2797cf531d4a0bf47d04b838aba16f45c1478f8f1e1c7278dc25f1f45343e68785189a4334841f28f2e8177014405d4f118bea42ea749c5f50af9384608281fc9b6348f401a4d43890e493a692c51f21950c06117830091ab350c46a8d249a87350c12682491e41350e78882531e81350633b86750546330269fc67d036903f62908e068093012407e4d3d80a62efa681d21b06fe01ea67cc4b119ef2ea42698ceb80b241ca674cba900b2134a670c33d05d20cba611c64718dd2fd624390c695570a14009800715561bea5b6c5f30b052ab604982c724a523c60cd81951b6123be103831917e9231e07480768c2f0b1c13b46118bce18443d285df0c2e184c85b46118fde1d643088684906720cc7938f87048e3d4a419c83304aa092c79e48339e36093c78548198aa204342aa47fd8c7a1d8a38dcff11ece161c7ef46bd8d7a3632378c01f00f9065e6cf8e11032e387235ece0b032e385a1d3c8330c1d0b662f78bc0813301041428099014103ae1d380e48183079c347853501d64a2c5b690d117f61acc16c83370cfe15e438b86f106a226a40b980c10d7a094c12a86ef03de06fc2b98cf88de34a2c86882d903ce2fec34783370aaa1564359847906de0eac68142d9a51643440f38bfb05b21bb62fa882485b34a2c86882d90e361c5a359cd4311e10b6637690d10d1e079c5d485550ab22db494585350d66102c16c46b380821ff413f81e717f611e402c8d03027e00bc8848d431a790b6629a80eb25162db40f3868f0ab2155486886ed00821ff413f810f05b21acc0ae815f18463502359c6b3184633a2359c1691d723a8c12b835100ee3aa435981c10de11ff607587fb0ffa027454586bd0dde07bc0e081bf19de05a475446ed85b243440f3868f0ab22db4945853513521bb438d8717050a0304488825304aa102c67c471b9752016456c46ed81d64a2c5d490d100b22db429a81bf03de1bb48b0817315b21c5a16cc1e701d64a2c5d490d117f61a3c2ac855508f213445b6853507a61c6c16c837d20d226a440c81bf03de1bb4463916102e61c5a40cc53507a60df48348aad03ce2fec67b8507118e1c5c14288191236339c4779278955b079c5fd80750182231c38b49a9935205a40ae8e9a93533a4c67548c78e7a26a238dc3d303ce2fec23c805901d6340c556813f1a1e00bc0898ce1037a07bc376911302fa350c8848d3d065a354a16cd29b0d1e079c2aa853505b11c5e94f8169118d030607581730e2e1af406086f18dde07ba16cc05901d6343c09f8ce1005e06f40f786ed0de2458438d8173254209d416c8d3ea5374a6c0ae8e9382be353269fcd3f02d2057474952a180ea2dec94fcd2302be339269fcd190aee34fa6a1c16902ba3a8a69fcd411a7e0f8c6a1529d805e09d294dce9b19d60f9474b417f822e05fa868cba90d1e079c2aa8529023a078402c809703ce434409f9299866e) (ReplayFast.packedGroup 6 0x362c6c78d9104120a3413843c581ee366407080cd0de20f42133c08b011a363c1338d9a83b300f46cb40f791ca363407b8d8503be365415c81bb03b2361c04480c51b3a074c6c480f900c61f1465483e108d645248a180e101be0f123e2c7c50469280e1ea8a028f8b03146ce846b01ee36140ec8d87011206ec4728d8d00c6074c6c480f903be365415c91492286038406f83d3078b0f142c2840d8c0236920f5c1eb1b4903de6cf80c51b3a11ac4728d8d02be362400781d103aa32a46c38d9501ea1f12062c8e51b1a1a246548d1d1b4603146c88ae50d1232a40058d891b3e03dc0af8d8481ef03146c88689195203dc68e8da311ca363406681df023636546c5904b0572080400f8e4f046503de38191c91c9634746d18689195223946c683d3080e10346cc8d970b0e2dca062cd1d1b461a24654800b1b1223946c681bb049e0ac407b8e4b07a6101c2068d991b2e161c1bb927d11ea0312727c5850b0e40a46cc4e4b8d1208d46544d1d8d1232a42088235819a0202062c0c511ca36342c38473046a36840f081e31b0a0bf46ca40f381ee03cc664cd89001632a24b6cd8f1b163644150827b12d923964728d85019a037c3448ca920960074645823c92270c4c6bd48e58826224e3448ca88fbb0b7c6c8469f83be48220f5cd9f019a037c3448ca900163624825815f003a36146c981eb1b1a0c4c11e41eb9b3e1a24654800b1b12057c6c281d91b0e02240d880cd209601346c5804f03760ae4100869f1b46092c44987dd03d644fc48248938d1232a40668d9f001636240af8d8503b2361c15c869f1b46020407085850b0e36642038d9d0c0a40fc6c8469f82d232a45af8d97010210242088d991b3a03e434f46899b3e304c0b481d31b11138e2bb8d968827002c6c4823b82be367a005c4e31b32003c0058da30042019c2098d9d1b26413400e801b0d12224c11d91ff1b4908ee11d91f89127413400e800b1b46138c6cc84131b3a42d40f2800f227e09023f1c4070de240a2271cda5001e138c91743438e0647245b94237880e3672007cd8d0016368c0828cc91b22003c6cc8081080e01863028d9c801f002c6d1824f1b3e104c6ce90b51b2e0ddc1f18587056207946c582011225002e0308d990016367c007847308d636846ce84110e69003e0828b5f1b2e34746c68ba3112623943ab8d8521c20d0c17d81e5001e362a030c4091b9d003e1008231048e002e6c983611b2100260e5806105fa00248a4912122ee003c11b40098012002c3f14e1f982632a270ecd8506323652112c59b1b46034406680cf0192089465481091962383668b8d9c844b080c2d58d990b36368c073803b07ce095c03b86af1c1a1bd46c8827b044938360878d9d0076161470681771b3138362d58da496d707340e481c31b0a361c5b58d889c13367418281091b1237d665481691b3d370e6c990e71b15369e20480809adb10242cf8bed07a134ae00c8095019200846cd8da300fa10446ce840903823662658c067020e03925f9c3e51b3d2a0e0c48d8690570e0c5f945ff8c0a368a0e0c82b01f20194234808d00ce2a0c6c88ba30bfe45240e081c3037a36546d08d87012236945b189ac95072d8460f80f908d2367c54185ff0ee52e8e15682af0562363c6c692971b4920ae1ea8d97009e0f4c85f41ff841e081c1508d9d08d6019413c8cc91b1203e419a82a90cf206e40ff83511b2507fe1078d8f011607fc0178d9506da32c415b8189236620ac6c344e3840e362c271801d00fa10241098ba289c7084c107821b01a2041408481071b220a8427184091747100c2bf44e3841e363c13d8d9f1b3a362429e803316de0f44271859f0aa6368c12a897691cb34746c682b1020a2d7c6cf8d971b2607940408d8b082208041238d9d11ca1d5c870823105fa2e8a68ecda50596166c11f801d2099346e20880809a2f18146c84d0b81ea01da664c3611b25104e2dd81050776122c664841301013326027904c996f0f746cf4cb18382072c0e38d891b0a361c1898b6a99170c4c6c947bd81161ef2634c44b21f931566c284e51b4130f66008d928a2b14548554b3f9b262cfc6c48589024a361c0e38ba386a6365259fc1bd16ba361a572c24b0236362a50dcba30ef5165e3ef912517f9164e2cb859293cf174c2fa8eba92af10046794923924635b41f08fd692470f541ed8d78922b44b446fc50723f9138e26e84e30421236e7798d0b02c239fa46ac16102ce05a46fa48bb917609fc13d8daa9177369c13e8e86916749a4935486182a6215632c84ec907720ec48a8137121520ee099813513cd20d660f8e66906320c473684411b3920c6221843d1b3520b600f83d0905745543ea4827904e3c9c7a982491ac1209e413825104963472413cf0b04ae34b2411c957026e248a40fd1c723ed202e12582511a4d1fe646a880b19621fe446a880b1962346a405c8d504aa095c1258d2a8ff3093c68b4733820e020a2d9c1070101150e258902687ff0ffc2bd430382724172010c02106061fe2212c5f30a85065e59f8196869f13fc3bf4303869e00842d98425003200a40a2808f012206c41818eaf0efe179c46d469182663aba2d9c0210b96109427f8830884b00a400c842518b1150e1d89246884b00842e5834f011e02440d88c69025e30f482e82e5104d0d3e1a780210b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3946cd80f508d60f7c243837b1b420f0429d91430ee6126460f8237809e412a0ffc0611b3236940238da30042019c00482cb23fe076c072847b1b3a07fc30287dc83b7011c6d181c1820e04247064061808e368c6d281db1b2207040848060838336940ed8d91090a011c6d1802100163624033800901ca0ab416582c7059a36346c78d95049e08140e08585046645dc38c83711b16181411b8118838336940ed8d91008e368c0e08060853f01f45f6882c838304243f140478016362402381c11b3a07be20880c48383002c6c4800f001207bc0e181bd1b42361c2728d99038214546cd41ef8016362400481ef1b2234ac1e3800b1b12366c0e0829f1b310f1e6d283bd89020b04658429f83de36440838da683df003c0048b6f03de36646c984090102055485f80d109c20c2c00f859c83df07bc6cb8251809e0a7a0f7c37707aa002c6c4846b174603d46cf853d00ca002c6c4800f00120efc3aa91430dde45240f7808903262a0a002cd991b1a0ac403280f508ce369424084871b363684046837b196e440c0078009038607346c48d85001632a446e87572392438435a82510009083e6d284811b36121c6d08cb706f6023403280f508ce083c6c782af22062dac0e681cf1c390e5e2428da484d700ec073816900ee3624129810b1b21099e158800f00121ac48bb81831826094617d8154844b0df43028da312ae36920ddc6b51792099c6d084e5182503de6cf8da3044a042465481bb01ee3642112cd9f1b4606ec6c88d1b195203de0f5847b0012002c0868ca901ee09346c682cb0b36214207bcd9f01e611ec11280f71b1e1ab41288d8d0596475a07bc00b195211ec1358077007a00ec07b426b87de0f946cb8d990b322cf2128c00f222a326c1ba858505f616246c282fd048b230c6ca4225801632a4086847b01260b1c3408c1283b30df44ab41bb9b4606ec0c0cca91b3e364c1b081ea81f3043c07c402d801e00ac00c802d012a00846cd8da308de36642cc8405111100365be800d078d053e6c284131c3d003e0a78d851b3e0604005800e800b001403b4183849a077c002c005046106066548c13029f053c0898031024a361c0448181044a369416082cd058e0b2c6c88d951b1e3634079832d00c6060c6cc84e51b4230bc6cd887908e243fa0c1c1811b4a0b2c6c68245058e363c102814f0036033c1608d9104a208cc2c38da300c604946c382cd1b2a0cb40798127044a0224094811316de25b40ec818321ca1a6c2398da109ce25620ecc01b0302033c6d282cb1b1a0b046c88251058e363c1228205029e08cc8258ca900c603cc11281251b0e0224284826b0d5e46cc237846b077a366c6ce81df204a0762135c5090302369416082cd024a0b1c6c38d951b1e0cb400d80cf1b220b2c6c6825112da0914102814f0466161c6d1904b1952038c01891550e9609ac92b85771b36365c1bd842307b600f41cb4251849a412c6544245830236941658d8d00c604946c382cd1b2a0b1c6c7832d05823644079822501c602240a7811300621bec8bb91130b5a4522112c181019e04946c38023005207240e38da11b2a26b46d24181801206046ca8151069106060928d87022600bc6d2818121ca089424384811b42366c43c832d048908960c090e51b4a138c0928d87044a36340948127005200bc5b7840d0b0a16842c98d991b46094412281c7029e044c018832d0f7a16b60c1846f0a12495c6cd42518012093c1288d91196232a22d4c51b24ad06066d284e3024a361c0e382251b1a018c044814f004600a4004869b08ce03942d48da1030211ac2728d98830336940928d87038e02240a782251b1a018c271869b0052008c004846701ca16a46d086ff005e36740c081091b2232a412686010b0a326c12245a988da3822271c0230052002407380f501ca11ec6ce424584ee363a112cc8b044908d62d285ad0c710896017823c829f369427182ad022600bc112847b090a121c2408d9d1b3236846cd85a9048a0bec65b82351b0a053c83288dc846b00bc27182ad0b5209145b7812906360c646ca9263046916a611285850902366c2438da1090a366427182ad022600bc00482771b1e0adc6ca834910ea0bec3e18d84844b138c1568023005200bc00480e504ee363c15b8d95047e08946e145278b4616a2271cd8d056a363c1568427805e09da1e2cd9f02d2364c1a98d8884cf0f4c29b846d01ea1dd43a28499087640f42848527039a07240e78d851b0e30f46ca423b85d642c48614235856e363a104c529215507ae0b48d8883bf093444141db890a00241608cb1003200842138da283771044087808081f30b048cd40c582120202004c689195200241e982348013367c0628d9d001211b46d081e11b0a075c007c15f1b1100260078d89001236540ef804784763612004c0c51b3a03d402380091b0a07840f58da0801323946c680c51b3a03d415c800881ef138c6c5400f91ca003c44940f581ea03e466440478b0a03dc6cc80c51b3a1a24654800b1b120f1420484031b46365c6cf853d1b4a099c07b8d99018a36744728d8d00c606ec02381db0d361d843c6876f093210ec81e85090a62149c6d041db81ee36641c288e51b1a0ae46ca81db03c630ba023c0c51b3a23946c680630376037c6cd883106f212643b9876f0e9a1d8402382b50562) (ReplayFast.packedGroup 6 0x15962588564899717e473b419d8c7a04d435784cb18e6133c4f684ad14e20e442fb851b08ca05bc04b819c8d5f17bc34a469b8b96263a349c5e50bde20944f641f5924a19bc0c781f5149205d453841c183823f82078c5d101e11a2640c84a50aa117fe2f391b085cf04e40cf42239dee3a9c0ae8d6282e717cc21783a308c504c623d84a8802b091c1008063050a010404386fb1556458437a801502e6028411182e70bda04c482e45ad8caa13ba2cec32502a9163e2ae858e8a6314c490645939086181a1e3c3c7117636a2275c4b30a52489c5ac837f16ce13aa2b2c551205e15521c3d1f3070d14f6277811d208114ee2e091908a2b1a348b6404786420c8c164804689cf04cc8a244e38c7a2e62243c64708e718ec8db443189f2140c50685d70a6a22ca209c15d02be32f2206c59b18090f661d48b6c86631fac10e878521ba0cc21e3c09711763a141428e90878b208c09a813314cd0f0e33d8554878311d421843bf88e2302a1dec1b500a206ca1cbc1231fd10dde23b84f086030c0491e918e865f178439c832e86e3343c623436b80a241221b4c0ff0687014405a43058a422072156c2ad060a34241248ede860b094c1238d06855b3b6c682824d1db109ae02690be84cf2d6c2bf424f8bda42a2122c2451ee23ce41248d82848b202c69c82571e2508ce2af85d322bd08c619c81b2844b15941e685ae84230c2411c90e71a064814415420f8062007c09f41eb945e124c50f41df89fe42da003c0071bae372413d8dd283b719e433e836a83a3127423241cf83a238420e6ce5b039a37fc0b38cec839b05840ad8ccc83871a3c19b8ba08383248c1f68d70837717dc252418397ea01fa0c0c5bd14f5053e035800482231acc46d410b85c6494207bc5f50b0103ce31490ae81871c84871408b84c2338203bc103016501862fb91e6807b18d4313831e805b1904627400f88da073c3b0400d859a309a005c4532199002619b836e800f001c7bc827f1e41001e142827d1e310016103882a8003002c6548c13000a00040858d89001637d2000cd9f001632a400083f5000e3672000c0011b3213946d08d9f001632a46c8802d1b1a093400280e704ce1dcc0038d9d08da14dc24c82250c0a307c6cb8da31b3636940e085990375001e6cf800b1952001408681ea800336440168d8d0562002c654824d00021ab4883911503b6001c0c0823300260f0a003c0010d5a441c0ed8d91005a3634158800b195200141269115001e3674088846b077e004c11882fb0b110006007800902aa002c6548d91005a3634126800501ce032c064800f16de0bec32c80011b42137c6cf83e504d601dc6c5803d018608344158d9680030ac40058ca9049a00142398001038636241828cb701ea060c0038b4d0e05000600280e7001632a402f800d030236741f08000805b003c0048c8b02a90006494800101e900160028d9500160f146544005805a00140a78d98805b00b46c78093000a3664036800900c203941638da480c300141cb8d98805b03dc6ce802d000a3664030820f1b1a0ac40058ca9049a03cc02f808b0f7a45242c286b10382365c1be81cd10fa36920e6c00b195201841078d8d07a6099a0e0c03d07da342a07bc02d000a36640368061041e3634158800b19520934079805f001211dc6d280f7004203941638d8f011607048a487bd0d6216145b8902d1b2d07066d280051b3201b423b800901ee008407282cd1b2a053e0e581cf18a9030e007800902aa0c2c6c9402d801632a460980051b3201b40058ca900c2083c6c6824d001e00245b7815505f613842728d9f1b4211b42388d9d1b4a366c07b802d070a449c1fc82c71b1e0dd488a86ad03be2dc401b8d97240633fc8164005800a030c0a74005801632a4030820f1b1a093415880051b3a06040798bf30d25053e0a78069039a11bc0e08d9a839b00146ce8061041e3634158800b19520934079800d0303161c0c041c1800a36740058ca90012449c5f980051b3a01841078d8d001632a41268da501ee0b1c2c38d8f19361c0c88a91c90d5a0f0c00381de800b0eec030820f1b1a0ac40058ca9049a03cc004800507c211ac6d286930b0a07046c78093058e03940348d85039a1fcc10841cd839607346ca41c1841e36340058ca900c20934158846b01e60f8434985851b4a0eec00281c1048907360e68a011b41084602f89288383083c6c68205011611ac0058ca907c20184158824d01e6017c494846b001632a41f08061041e3634158824d038208c438191150d5a077c0038b4c8383072c0e0420f841e0b2c6d2420f841e3674035818100120084072847b1b49083e03082d1041e345c6d1420f841e166c6d2420f842236640308009047e083c42842119b4a167c004848510a101860308d9083ff12941b484a883b7002c5f98ca883830bec59f8d84830303dc6d240f587c2342a030c00b0301011e108823e801703d42c281db008e002c6c8404783b603d42c280611b3236940238da30042019c00481c11b3a11ec85a80e51b2e0b2c16383d906ee36346c7824f11ea326a0e0c0470bfd03d60238da3038201846cc80471b4607fc6c685871b4a0084033800900163644302824f1b3a11ec85a80e51b2e0b1c1ec8d8f0686326a005c0611b3236940238da30042002c6c48067001203e416083bd1b3a)) (q (ReplayFast.packedGroup 6 0x149c783448d9d9a157c24649ed8c8a2e0a134c205056a09a24c7c63f02721fd24b6c6331fa6410c28c43f39c1e0fcc85449578ba6344a14fc4091ada167c019829f019e08fa49dc0cd01c212a2421c84320a924a668c8000924b043c25444318862288a237c46f24da2372491c68f06e60c4400448f5816217dc80b4783a1a618cc5d3453982ea0b9c92d85390f061c723eed05909622ea45a087dd11ea083c200921291eb194425888f4922746e439286eb03da427247accf909d9239628190c091b704dc3c048c78c8e1afa461c4930c1d22ee31d8f7291270df490948898ba63b32441cf251f0a091c7a748818abe03da415c0ef105521fe2f38fc890fb14ac2aa48618a5a218243cc4ff0a0e251243acccf02c23802437c15f197d2146014813e909f050c2da813e9097179c5e74843a42634da41bc5e720b912368ee842a85cf05d409c82e688e332348b143ff880a0ffa044c0890a1611c4246482b887e11a405f48238b923f223c0c78118e520767ef8135026629aa3afc75f1751206649d91a08fef1ff43ca863d0726123c27a8bc30a8e066c3fb480b85ca45623f9c5e716191fc631a82ed22c51fbe17683328dd304dc73042e78dd20b9a3f1c5e700211f763288cf909dd0ae615c82b71e7519063208c5a8ebf489c29490108c5718ac318863724c1163e2e4875e885f19242c7442d885e10b23e2c33721e91f0e2f385e0851317ac14446b5805e1ad2052c3370149000e0e3800288df11bc6f947bd8d1e44223ccc46b1405089632a82248a4b443c292478d8072231a3c3c65524e50da60d683688b6b12c467444858c4a18b42fc85b5090a19bc83a90c700f51d16856811f0cee063c61680910062486c61481b9057e499a395c103217115261ea85488a5f12e429746ef866a492a30dc63f0c351b9e2f38c208d6b006c907469b8cee429a314c5ef22dd15060ad8d148a7f19bc41b451785d6430a095c5170255143e07f8b78899718ec31f8a728857015c84a4359857a30921a6c34d06b219fa164c2c7170907d63148d468383070449183e507ba0f5c6b541c1838207d41f783e91add07d67e783f51ad107060e08fd0830b372c7d741838d1615420c0c5f3093a0ea422e41638592090a008c16314d20044258878714aa060c53b818514fe18ec5438a5f092617b43a2906303022f3a0ced16925210616008878722f629520b1c42b0023132c0088a7f0d6a004453f863b0cc61f240b1884f13d9058e0088a7f0e8a067449283370996198c3e487790f0a1f443cd816314e212e49068b69085e146c437887f110217dc058925f030a08a415541638c86060c53b85210a8241fc0f38a550a1e07d2008c68d17ae34ec346819d124a132c19b818314ee295429f8a6900220e442f9867f112e19bc53d85f914e2192429086ef194900460c18a77092a1a3419b869b0eb61e541fe85470022058c5ec85e517851a6e3bc8cb314e217cc93b453fa192132e52f830514fe132c28f869b0ddd132e52f830514fe1a340c18a770926132c53885210a7e1e4c8058f7d14f6467c2508ff28997297c1828a7f16d212e48218f7a860b17b4707419d830629dc0ce87950f321e4c352900b099629fc69d875514be0c1434dc6490c9629ec0788a40860b1b9c0c18a7703da0c143418a710a3e07e40b7819f025e04d45da8a6889971e5c3e5869b0cc506760c18a7703da064c2a085470a3e122c24a849314aa297c5438a69028604d42658a7f0c861cac3e487cb0dce1de40ce44cb8d1a467c26546878a421a1a3c3c1830a0629da3b7c64f1e06228c76682cb1af51d5e2ea864f0796467c33686791d9a1ce478188a309e20b2c48947458a3e190c377472b9f56212c52a8fa514f51bc639584ee8ddf1bbc53f86f10b76060c3a28a768eab17b488d46f18dde29fc0c18a770de206043a2c50514611bc63778a7f0caa1bc439cc55f114649042d746f1830629dc1e5907f14a91bbe0c18a770d6629ec7be87f10f360a0c2eb8a55092a4662359c6510d271744346866683d307a405f460d84720862215c18309f229da0faca8714d1060e2158a7f0dde060c52a85d71e85060e0c18a410856425c53f4183931e192c0c181f50d261bc428f86830fde1a94306842b14fe1a2c840860909220b5c52f89ed0bee1aca377c42b0ca229fa306c42b14fe1bbc2158a7f0b763d0a0c1c42b14fe1a2c0c1915d14f5060e0fd842b14fe060c2458fc683071bc428f8f7d0fde1a94324898f0b8207ec2158a7f0d164204306873905a2060c004445588aa453239cc42b14fe1a2c2f285ef0cfe0ce44f641c38d1e0cdc5ed81c28e4305d43c344359832197a215c69b0c761bc428f8b8f0fce1f2419d868f0e4207ec0048e83066e07ec378887f0bca17bc2f6869313da297c33782db016210ac21a81b48e4318ec0fa86930ec5143e2578c730a1e1c6609791a28e07157c5d346f18d1e1bc237ac07507f91ace19a82d10cfe07d40fd80b1221e1aca378c6f114fe442449288190dea29a40a1813524f21c0c27e85d714a91c0e4c784cb21422954040807519b11bd63788a7f212e15965a0856517511bc688486f103ea1bd237fc3cb0caa1bee25884e88deb1bd437689ec8deb17bc85446f18de21a6c53f46f18b76199c377c64f131e170453d46b59f963e940c046b385a20b5c1b7833513d9) (q (ReplayFast.packedGroup 6 0x103a246c01709190a7e00b829e8637005c18d442b802e10aa1acc01706b111c600b84708fe3005c3f841c3802e070a133c01704cd084600b8210872f005c1cb485d802e33d242bc0172355214e00b9126909b005c85240f9802e03e2006c0170019211600b8d449083005c5ad483d802e4a32417c01723b120a600b8aac9043005c92f40bd802e02f2407c0171a8514be00b852e9013005c6ea4803802e37423fdc01723d51f5600b920283e7005c0f94717802e2e7a320c01720390cce00b83328c33005c5fb45f7802e26b2288c0171515039600b80e4806b005c01a434f802e400a14dd0db0f4109fe00b80e12526215a101cbbd0c3242f206ec5f72029036e19c80b116ca06dc20e8510819717dc05882a8813b124c579406b89ee3f22034c1fb2531019e2ec857c80bb15ac31c4041a45a06e2016c04104fe080c04e889d0fa9009e11c91ba804b3eac2e48023982e1cea00bc025004e005c01188771195008e8bd8024802f005c012802d0e9e1a342c28bd700b9005e00b80250046319c0a2802d00d2019c5a68c61195e338a02ec027004a0ca4455402581ba009402e8dbb105d017602e8023002e130c0a2405d80d2019c0e6805d004a01ac5d4882f0196009441e84c3069d032e61680db019648cc14d836280bb009441e806b00ba14140348067039a0d84702406d85c604bc35f406b80d2019c011801700d60734088813f028a07ec320406b81ba1c5c012883d065601b4033841900d60eac03480670046005c0a2834f105e07ec27f8e0480d70174282864100d51c5e38b85bb005a009441e87e7866e1a3c0fd87bd06de147c19d87e68e2f009441e80250e2e0d3e4078821069e20ba38bc023002e316206ec02524010366347833722a5009606c88cd004a1c5c03480670046005c1958a5e804b009c06c87171116009402e8db50f92423c06e884d21c621b206ec02701b21c5c445802500ba141432380dd019612a440188c1076237ec3fd48038b9636d43ffc7cf0d4a1d523fdc809021621b2012c68f0e2e0364616832b004a20a474f8b4714911c5e06c8a55004e231427f88a910da190c09b8be080d71964036806b00d21fec27786370e2e07d23fdc06900ce008c00b81451c091c5e1a98326804b005c012884504550a6e14d82de81b300b4401884110ba03640978853025e009400b822b01b6032c16f81fb0e2d036600b80db01960b7c01187fb066e07ec4918c5b028a07ec19b868f0196005c91981b3016e17cc06c47fb804a005c11580230ff604fc3ff821f16dd1c5e0358067055a01a44d487171c0a091c6304845866a30b45e34803967e22944208803066e172c3478c2d01b6032c00b80250cfe17d42f982df108a02dc44f827105ae48cc53887af1132174c00348419082217661686ec9083036c06582df0326008c00b8025045604fc4208b6f10a72eb44074841802e21040118193027e01ac03380db01960b7c012822b0ff2087c43185d3175a217442f88530c8a13fc9294b6f80d6019c7128cc5049a38a2420c193108236ec40748418326036c06582df00d6019c0118017004a08ac420813f16d738d466582491c512d9e32383a690830b5c4204b3f967e0bec1954b3f802e01a403381cd00462cfc0884b4d80d631847214b3f83f604fa572d19d1ca52b1e673824719c92aae0b381611bf92a0e15689a902d2057c38b824719cd29fe0758dc702c20f1a53dc5bd14e129de2fa90208f5714a43d54a718c8a179c21a48c785c6231a534c339016217dc15548bd917a3a8a52fc14503992956034806d0cb23142524c06900ce0442520c64f0cd520a60358067105128c62f386068d531aa417f4a2f84a634d2501c1f723a1280602c916492af1914323899c92930ba41728a3c91df17cc1d88ac68fdf175c1d586670cf22f5239dc5ed0e7517ee2b182070af906560ca8c8e833718147c94195996a066c0ca8dae8b5f37840cd8ef48b4b01fc90d459b8d1e1552293d0ab03611306002826a897f17b4116448d8cb213bc69b862f0c6e0c6a207d00309b10c6e8b88db0862b19e42ac429f8cde18e426084bf00690016026904b019e30c40028207053e166c2d18948853f0c6c14f831486374a0c026904b019e255c6184315809a412c0678c31000a081c2d28948847f00fc0cd8652800b013482580cf1862157c207804d2096033c6188403047e019c103802125061fbc32b831523de001218ad04b019e18b48b385ae861300fc0cc8c0c847f08fc02680c9209508fe1cf823f059635ec10391ff0b460c6c184804d00ce0ccc18a88ef025201ec6a24315866647fc2d18bc523dd08fe1038067091a0c5411f921901aa038c681857123e912366a584030ae217ea18dc2070bb60c6c11e80e306330dfc18c431b86fe081c18a823f01c60c661d4843286130c6418481e51c42056c78243198612055c0af8e74862b100c68943098a4e4a0c1848319005200c4091804d040e019c0af904b1f82328406787af18620c542fa848c86330134825820700ce03241994309a5060c2418c8eab21ce3a9218cc06706321e8c08e8317063631d4064800486134a0c033833b06121e8c08e8317063603240688d0300090c269418067178a3a94940884918620c54184855f019247740024527a2622ffc026820700ce4a0c82580c9019e30c419982ed0246) (ReplayFast.packedGroup 6 0x1fce55e8db51501168627f85a08407186c10d8203072244fa3f8c05524651a46002917c8b87179c2f78a108b43170c10d80050b92168434880110bd6383a348c21b000a33f48be45c38b7644fc76685e50722080a2d0c9f319fa278a292c5251a05155e32382e3026e13fc6df4513874a1fea288c3a323b5137659f88a288e317b43f94315896200842af851723de0c5220cc5cb10790ffe09d813d04cd0d5625e8b70862b0c5418dc3a517450c562af85bb227e15ec7888354857b0ec48ed42398b7617cc4778b6d02762e820fac68f210d009e5ac90431199001600280210b7619646dd84b10b6a053c86984d30abe0e944018845219a01ec52f830d124500162e580050b76009c0a7883d03ea08cc27f8137047217e4807833b0c4e18b473b81430d1e226419b87bd211a2f1c55782bd0cfe0c9c2b784e508310a7e09b84ff203d08e6013883d046604dc27f829f047219d48f785f923be39da11cc027029e0a7c1d481f50a7e20f4119813709fe16ec2be85f9219a403c19d807b04710a7e013883d046604dc27f85bb0afe15ec2fc8675047347bc6018e76846716f44e5422586da1554288855883eb009c41e814f004216ec170863505d60bb43f883330bca15fc10d82f3211618ec34a40278b76195c2af8233004e07d42bc8225237d07d601382330abe195c01085bb03ea11c41e584bd02a213ba0fac80100b62dca013c2330abe001401091170d1e009c2f286750cfa17cc2fa83ff21762dec0fd922b230e34f402985570a262112013c0050d1e2304119855f0b7615ec02d8027226a08ac11c8335039b19bc5e34027846616ec2af857b00b607344608657000a00841d187d50472009c14f41cd9182445c2af85bb039a1a442bd41cd846609ac21c855f0cae16ec0fa837d19020e0c4518317039908e688b85c9136626d446d89a2804f157c32b85fb004e228c24285a109ba170a0fac02100b61f542dd8439108a07d411c831a83eb29240fa4233804216ec766913f0cea0c54119839f0faa157c32b80210b760f2c18d82391145223e09191de862b16ec76685f30bca44fc002911724ba0c541ffc8c107fd0c562af8e93227e48cc0fd888f062a3b32460c4ff0a0e26ca348c5e520d50ffe2e4869111f900162e5800507fe14144ea483d8b7a263239cc57f0c66134a2d8c5f508e10ffe00283fe8b4f033c5bc4437943a383a15ec2bd0b4d0ffe32185bd24a6276a0a7c5c9137100161ff8005029d0896026904b09822d8c2d840058abe195c01085bb0796228c11c800506661ce45d94005800a15fa0a7c14f0b76157c74982290bea15ec646865700420894258923b0762211401a880302a210dc03d8b7d10a908960a785bb0abe3a4c11485f50af6323432d80210b46245411286fd074623020a7c55f0cae00842dd8bc516f642ec0a784b106aa15e402d883d108a17ec4d44355804216ec2bd86751359053e5e2821b222e157c32b865b0b7624540a788a3047208ac02d8bbc84230d2c1aa414f879e2f14135865b122a1bf485d821b222e157c32b80210b76053c5ea857900b608448c0884523821384863832697ab16ec5decbbd0af5053e5e2826b0cb6245437e90bb16f6157c32b80210b762f542bc805b230221140a784e103e92f565e2855f0b7615ec2f2826b0cb6245437e8b7b1806445c31d869521162f5427081cc97ab086c8788c56978b157c01085bb0afa44fc33a8bc5074a150c1758ba2978b196c48a855f0b7615f45e1c5e51c1d2ef62f2861a9747157c1db841687ff157c32d85bb08f62e8c2fa857b216a2ef47d283ff094e2d8c6894bbd8b76157c74982290bea15ec646802109420ec41d187d5122a1bf418d4ba38b7611ec5d18fa5094e2d8c1e58d1288f711dc23d8d12974716ec25085f31d9a157c8ed805b0456009c098cb6302612e862dd923b004215ec319862d0c4e26b25cccb71027d2e5e5cb87c90c762e647074b9f827613625cccb99107617ac1a04b998ef21d8c2678efc970705441934b7d83c6462a5b9c657045617ec12d4b718cb2490a5b7d053054d2d6e3ea8846864318d41904b4d804216ec2c1857d076e21022d1c26b2492160a190c6270646168c19047878ac2210a2d1c5fb2431089632b83b907021e1c11283cd0b4613a259fc4c108310e761ce87fa95db006c05b4aad9a2211fc1b84a8b89622d045d4902d1ae514c625c853086e312cc1b84a718cde12cc31c45ad80e6149220bc34f1089001600284168b570cd415445a38b56168c2d68153062e14fc8ca4a5f89aa33a440a843910892956321852120f9292631984e1246126b621584d893531214013448d82a21232491c4850b6123362949004919708e491843b3876604ec01a48c5868e0392460c7d50635215e25d8856813b027457543a785a20e9a455c2d1066122a62498aec86630cec44c41a1867a3b2c2908175066103065d48b41025e03020cfc51f0ac903060cf80c10341229619581c2913f02c40da489d867a402c8b490930a3e4a440b78d10903305d440c48998d1e07ec00441c383f62e540e187bc82bb3aa46b2815d1df5222e61a827490ef21dc445843f087a376a445cfa70886377243bcddf1f6e11047d44041808206da436d0ab2531218e5df855890bf26a477640cb8672032a41bc28512dd103e17188368173040405c4017802e)))) (q (q (ReplayFast.packedGroup 6 0x67c7034d03890e2a7a526ca5b0a02293250cc01112a6325c5504a0b8bda17bc50c8a0a99ff49244574cf98cb218e4277830f00f50d0e652834304ef033c13b4cf588e21784595caa91656463c4e645a78dde169c13b4ced8bb2205435c83828be317c427d8efc99cb17642bf4ce38d1e49da670c5e721ed06366f68d7f1cea3dfc7b68f91007e09340c64ccf93b213e44e742198c7208641a74ccb8912046c1534cc9809e41349444cc59212271c04d897c997b0e8c5f94b378b822cda611cd4f00112b4656f8bff15c1297e0298a5e950b2b445698bff1509188e174862297cf04bc00b429b97ce0a6c29d4bff984641b429d401797fe005a36ccf6d1e6a1b641238aaf1f2132de2f785ed12e1253e24e83c0872f1254248894e86d70da41b5855881eb00d41cb811d09d901de80b805100ee02cc22e80d11fc500ee01d80f4996b0adc15a8f56996324a47134b07961229545834a198a02286257ecb0515e2108c57e4c91992205a40af8cee992334340b08e8090bf0f1c0ac80ea8827104c648828510bd32be8118462995b3f0477a815f1d4932a665483dd07ea35d2654cd7d07ca3f9a652d29b05452c6e4328261117d1af658d86bc8a8b15147cf44f3870a13ca64dd21324e1324e0b48ef4991f19242c94b518cde19d403d8d0316a124962c5892498a331445474c5ba4260f44617cc5b09d930a6220846e837f30bc61441bd837a06fc36290cf0d95322e2ac855518eb043c23c84a4883739d420d8d7e98d741d4820803120b5215e0ee84f0832b065465648359dfe215c01a4831906220d47324c67a4423502630ccc5048e331a1bbc73506ee129262dc0e10d31316624a849113853156283850313b1104e6d684131b811af65788493160506560ca82490d7931462498a9287c30f846964a418d1a2902627cf4f02c23a2a61ecd3107ae34ba2c3cf550b0e3ed2618cfbf1f5a110c6f04c2f985e34cc1f78f5c985f0fd41f48d2e87c33d241f08f4c985b08bc35e4a2f945e324c691824d1e3d28be79f8a2f1e1d30ae6918f3307c23cc2572cc2b049a2b92615ce4302b23a32614cd351ebe0fb47b44be597ca34cc1ee8d3097cb0f941fa8f6287ef0fdc69a4bd39a6a3d941f08f6896eb12441c9809b1bd12d462328c7887ef3d7c1ed8f6487e3033c06f81fc87d7043c5a843d587e20f541fb83eb1aa90f566b083ed1f5906160c283d51c32356a5adc3b10941066e0cd8ffa87ab2dd41ea8d54969f043425349d59f6a3d542c38fc491af124446b43f19f7e356c1f88fa886db0dcc1b68be5057e2d3a46bc393026a0ff446b84ce91e321045ad44eb884a0ec44ea401791d210941d885f31eea405c0298017251602cc068810324ae420a013c02717a62ea45a08b59244e14a42758c6911e12fae2598beb06fe147215dc42d0fa9032e53480cb05764982613c187006930962f68aa098432a3c2808a9e983f04bc5d64919923204e45124c1d867a30aa60cc8e907624a2c114801681b731cc659812f01b5305e049808f0551155e2e98556982728742434c118cb61762606c86b16c20aaa605c5d919192ffe1d88bb897ef179c2394bf38be63aec5b64bed867a40325f5c4b3242234425f0c20317b7179c8544bd98bce1d8a5eac55f0a852f163fe8986977b02044358815232d2ece4748ba7174704f409d88409743125450c4b9f8bce1a525bec3db1ac12dce09a8137123d09fe06f827e817b038c05e47878abe1e1a5b7c63f1da1280e19a8a02861303bc18449ed8bce27b22e2c5e70b891c5e288871684b7174c12d4b3f8d1e4232447c4d1111d1ad601886b48a23158428844b5896a453a556c6770cea492a180c64d0601226e018889a93b7179c7c140bd81ae02f23b7c5d10edd042e323810a8b8b171485449ad9f5a3ecc1ea8fbe90b317cc2be414986e210cc070814915590e0e31c838309a249522dec20308e5106e0ac8eb888331edc3f588590c11066e0cd8ff6846707ec919811f2531036e1c880da840716f42e58233000a26740028233029e172c2dd85bd083236ec20d8999040625fa20dc14f1b76106a478c1a50aa5155e12d914b227908ce0a785bd0b9608cc20cc5e713b63e944e24233829e001411989ad08363072119c5cb029e10646dd82328833155c20c441b8b96053c2dd841b09fe08ca20dd13d079623c45b1841a94bf0a645f54a49931613dc4c349b98a0a26e2478d13d04b60b2c819454783da151a2a2ce9d02c2354a1d6c3ad00ae136a255c4ab0a891af635e88f118223afa4eac633173e21024dcc4ff154926b632a83cb096214f45d449a983c613ca491c0310976410234fc33703e21a7c1b745a1867a243212dc65504b5053e2d0814e84730ec411c4691867217d434848ef96de0a8a46dc13918d51a4653482ab015648e22d0c0050d2217d42dd855f1d26168432d882511830cac13584388fe703fc15345a18d2216ec2af8e930436168441e85c9000a23042dd86910abe3a4c10d911720c21c9c3e9871d2016172432380050fe60cf434248c1952e28d45478a810bd208b2348c63b0b92170c3ec91690d2217242e5896f1376022c4d146918b921a42451c371177517c62f88a0b0bd228422f8c5eb0be22bba41ec55f057916862af85a10b76445c2e48e930436001431d85cb132a26ec76090608b4316842e485cb1365) (ReplayFast.packedGroup 6 0x29dc6dc87ad0756042c1828c7d0c8e179c441824f1625042e01287bb013a0e5c036820308f217d491286470cba1f1c39480a510ce10d42fa8a771b721eb41d583370cb60a8c8c2810a8f5b03dc5d188e680db02743dd8647040601b45dd43058bda124c182443585a210d45f68ac4886b17b421a4479943a320a1cbc0250cb622920cfc49514a90276323819f09fe0272118c68f03ea1ef459f8cc908f2129420586b8813b1eb404e80f70abe156c10186470cba1f3c3cf87c921b617d40128339046211c467a825f1f4610d2118c2030c8e19743e4863b0f760b8c3d6809d01ee156c3e0855f046212bc1cb8b1317fe2c420cfc47118f902761c88231004a1eb42fa87bb244a029410186470cba1f1c394886703ea02747668c8d0bf209040cf8471086a3ce41238f70833f191c32e87cf0f3e1f243bc8cb3072e2c4429d8b12813b080c32e87c90ece17d401280a506722d7c45d8471121a222404e8aeb16121254583409d860a067c04e490d8bf210d46c082531e6d22ee1c882030cba1f2486d87790bea009419c84c9196618748e28b130bfe3c6c3e148678c5a01ec07b8e9306762d7c895843922e60d4436e42318f5a17d401283390f76191c10181cd0cbe1f24847821d0fd6219c45d890d237204bc118816f2341243655c888915a213dc54248c38bea158c42080ab0ddd22ee3dd8203004a1eb419c81cd0bea219c323865f0f920874761812f046205bc8d0888398fa494c43fc5ed1591219e19c836705560a8c244918506ce0d9445747eb8cde1bb23d6c7bb0c8e32143d6865b0f7622cc50e90468f5b00941b6c1fb0d1e0cdc32d832b06d90e9e2f38c7c849f0cf4765406b8272204c717865c804b009410183a700d6093c2f4820310fe1fac4bf8a370022080c3f587ad24de277a3d6c3350bea338c51d84af0846219c3d68a3e90cf17d42af888901ee219c51a487f8bd2080c31d8937123a24b447c887f121a1a54239821f20f521fe19a85f519c624c4257842310fe1eb449a487f8bea157c44480f71256219e1c884fb22724622035c3a70bd20094101863b00d62a9454d87f989262f3a2f4c5e7184901ae2f483a704061fac0358a3c8fd704e445d45e9874e080c49b892d126613dc24984498cc61f3c3528a30874f080c3238025074e11c423943a78406191c32f87c9211e1eec43383a70bce17b44a9424f849e2a6a0cfc4910609042e1958cfe804b00941d5891f033e080c08584490a0a17a2224c647004a0eac101865f0f92423c22487bb8c8e080c363cbf70021112660980f70c661eea085c0250756247c0cf82030cb6220c07b86330c5a189c65c86c70ff20b4433187c90f9e423c352810b12a2112443f8aa10fd6230a224c449153d254651f8a7b0021042e33187cf0d4a1f24847896b133e26c42f38bff1186042c4a849b1943217b4461499f821625845ff896292d721fc00846c7833e080c33187c90f9e1b1c352896b1362265c5b7899e9363080c0cf86630f921b1c3e786a512d6423c3f5904692d71d544c248838406304c441491f8ba644fa441ca1d0c76198c3e48883123e34544fe8b6f13e9247e4ef90890021220e4b59089133d1fe619588828d8f262c36389c28deb041c15545e98c762a7c4f28ab50bd2197a224cb6f156900960cf8203004a11241278c20889300940cf8d09074f080c24343978bda320a182c65b074d00964f185f5066a196c80483b7194a4a141c8819f0942009410186630f9e1d741828397153e2a3c3fc85e715410e5e18289e30bea0cd432d9009076e3294942819f072e009422486f5208d1fe624a83fd1a92094c1268f0c8deb1bd42f38aee8deb080c33187c9211e41843e7875d0cb617d48048391094212541fd83fd077601bc1248bd28893191c182819f24a62c621cbc02513c60cd40cf8397146e28f451a90070a02123c3e487670bea080c32d85ed089235221cbc19f004a278c19a82030c8e197c3e48767072e29342fa82030cb6345c2f683a688930b4422445e98bd22e421cbc2030c8e197c3e7875d033e00944f185f50cb640241c887f9123e0e5c37a47f99362080c323865f0fa21e6c8948546874f0e9c224c2ab0546025c4359285089245d43fc49b18406191c32f819f14b61f3c35282031a2e28c40084025804a27ec0cf82031362140450549b1936217b46874a0b938a383a4fdc19f0406266c4e186470cbe1f24363cb6f13ad00960cf86c7130625fc4c286470049278e0cf843713c60b44101863b13f614045058a8f18a2472a505ca0b090d27ee0cf84a118aa10dc4f180b905a2080c5598b6713f62a7c4998a93043e124404d8dc496cf191c32f87c9211e438c8998d02956729346898a3d1a2e2d9a4f2c6450c8e2aca4f1cc55033e080c50e89e31f922794681cd030a02121c4f94d03890e27ea4f2c19f0942080c16b821f1e3a2794280848718a127964f28487152527962488d0293c7080c31d89e5149a345c5e082d713c614044f54d17892244a45284d15843e186a4f2c20313ca3f22689c5ed14b5343e7e48487133614044ca4c558406067c62a4d0d8406343262accb70cb6343462a84871329343665b8fc89a1717d4155419f9b76196c195868f033e0cd45e3862f08724924269419f8d1e28740cf4d098bce17b4577850116311fae2f385ed1431067e31d87630fd6)) (q (ReplayFast.packedGroup 6 0x4e45ce831c8be319bc5e680a5043116e625985b88bbb0ec45f945b98cde4264874453f892a14fa2cfc5ef0b82167a2d3c5ef0b3f31048bc456f8ad6015229fc5bf179d14ce2f785e712f5143e4b38139165d14366fd80610722107428644dd995e128225bc00112520a1472444b582ea29ca238c2ed247d10de2508e708837083c25a44058cf219f41b943ff827a280426c43eb89fa36ca1e6cdf11f0209f47ca43b98126023c153439d821211921c0c39d105d0d56058833911a60d540da4359971a42aa1aac11f23bd03e68f480f9246a01821a6c4ff0a0a29921a1c50509fe2b3a191d1b90e321dea190d1cd180206ca18fc1dd04fd054e0a9831f21550c760ba8c4a863714047e4408d811a492a18ac50920790c465ac8bc911990afe018835481e703cc3f742258cde41d491b807b090634a433981e30ab219dc15f8351044a008431884e50c4a0d24191801915761ae4202874f0b3e1762183c5ed22090b562f38db684f7174c26e40898392022211dc6ff151508c632a8314839b0b8c172899282930cdc93b40f786720732052c66f100e12cc5e685170635011e0a88046811b01441a140558c662e8c26c4025804a36ec02a8203215213fc2384055804a36ec16a402580aa009432d808d014a0cdc07b81490bea402448a83b7074a0c1c047828f0ff600bc1c0414980aa0234052865b01ee0094101827311be23245a0865917520edc1d2813b0faa1fec420823b19d903de59f8c750f79029604680a505ba196c2fa900916f20cd4012830700aa02341688203238602ae2f390ee814b023402a80250cb603dc05288c904e602ac0a4421989620e945b880d88293196425892170b16462c29981510f5205242af823b079a134c1db8034829317641e883a50e7103661db83a511e102ae4518bbb179a0dfc0a440a581ee0234347802518860fac2c585510ab20d641ab8361063a478c67b408d804a080c32d832104320cdc06c85f505460aac049918501561eb41d287fb0faa158c43580a509422ea429f81ad244a023418840a58bea0cdc15180930f5a029411840d980aa009432d80d911922d0432c8ba9076e0e9409d87d5108223c45388675244a492466040d981b209ea10cc321004a196c10c85f5066a0a8c15587ab1d9a024c2af865713ce3acc1d28b790faa03445388c7907fd08660128321175216d45a0818d027e00a410c432180aa080c32d832101ee17d419a82ab00aa080c32d891523861a3c2f38db70a1e4022190c7e7122903de02a85f1049d015607b833700aa0094101865b05aa10dc2fa82dd2012020c1db83a5069a4894183808f051e1f541c08151064217745ea43218bb21ae41b183208703230c01a8e9304761762183c5f520120b7404182db05520c1c2ec8216869b17d480483a5076e19bc35a88070966230c422834c863f2bb4289415383f60cdc40640f780aa00940a9855f086e0b7407b8b7901060b54183c5f5066a0aa4049855f01ee195c75983a50faa4614538922500e60c7a16ac2031f9211c483b87e282a7015432d84370bea0cd416e82db201217645bc821705510156012820302a6157c32b8055066e10dc2fa82a3014a0aac07b8ca3015621ac16a83a5230a1f5453890cd0462128404683070872211a183c36506a601ec53b408d8b0a211c36e86d10dee1b3436986f9011a06f4234886885ab195c89a83b906fa461430b85b8843349241db83a50cae157c3ea8a71219a330418d82150475036619b86570abe03640fd8b9511320c1c1a3830d21aa29c4289804905aa19d410c8c57096e0ef202ac02502a6157c21b85f5066a0a8c15580f719462de402a80d107020e9488087d507ff2d8c2a1807f00f50e0689a85a685ab1a3c33f8ce3244a330211dc2eb0c19085632b90d50e7e09d416a888b042a08ec2708f6682a7009432d815307020cdc21b85f505460aac055831181261eb41d287d5230a17647498c8d0c4e230c9108b8284f70cdc34780d9172a22641838311061a43542ec827b0836339431983ff09b1106e33a83b70ade08621c0c65b0f5610da1a6c5d91d2509ee2be862d0cfd099e912807a831b2ea42da84b1041e2e620a9c65b0e52054c2ec869082a7196c0a985d904063f020a9c34d0e520cdc01282030cb612842ec8ff50bb23e4479a81930cb20634638826704ea3dfc13d815319ca3f6c31985610f0e48541898fef1eda10f4123897082a70a4c92e856f2492106c8b5830b02a614fc8554267803a00bc89a8266831b19642ec8ca105f640243dd857d0702168c92e878711160c4c0c647bb8bb2402402a92388e53196c39487ab8bea0cd415185d9201232342d34321864215f2394c2030cb6050c2ec8f911cea20ec16b8d0c8a2707ec119886c886b05443d5434d97860d346088582869b0094149834d066e03640fd8899230e0c1c18891df21e61fc45a4434da26a10d42fa83350b4e0a8a18fc34d06c60c7a23cc1f1234910d61c88b96881719645c08bb0872f0cac21c4025804a17a41274305943a093e10190a88217179c43f4025804a191c10189c508e50276759851280db102c2a840258c8e009410187bb013a0e5c036810b08f217d405292250cbe1f1c394886714ee36e43d683ab1a12320a085c06d004a0cdc04e87bb0c8e080c32e87c90f8e1d9c805872908f217d4052922510ce) (q (ReplayFast.packedGroup 6 0x9e408f812b0cde15dc22e9075083a05cc8a0904b0dba32ac36d86c30df205e438886d3065a11ac8d441738bb61304227412b8aee1174095807e829306f4366412b8cde0b348d3411f8d421c3408f807a81f317d42bb866f01c203e4018921b24ae1174386811fa136113a07cc0df0bea15dc92380610cee1894317872d01f21c7c08f812b08ba0e141b9836f231a26a2095c62d0c5e1a841c7807b0776426c643411f83aa075c0e9862f0c4a13cc03d40f98aee19dc2fa80e5854e119481d80b18e1a113a030c0b10672018407c82170452089c2bb8b651bf611d408f81f1025606dc072803107162242072c3390162018410b8229044e03e42bb8b651bf611d408f81f1104219a40fb80e5025606dc16182c503f615b42dd85f5006a23d492c8121023a04ec0a491cf0e323bfc1b2851f081605cc3f68dfb09162d9420e87c1121905ce0b987ed156e2cbc27c88bc82e71fb459c412b86b205cc613411f842e03e42bb8b65044e08a419c88d3113e047c0958890842f01840588a690da2085c19c80b106aa1eea10bc3390bea2d1c31786250c5a18c4556921d0cea00bc8ef81b681f3018405885f5191a03e43774061812a032406b8b9500c103e628883390f5603e4469811f113d03e62fa81e5042e19a416d8b4701f2113a10bc1e503ee079c05885110f5608cc19c85f504be0a3410b80e3058a0b0c163921b0cc203741b2881f00c2495c1d98187239e06dc28f84710d3a112c7ff89150335112e245844b09ba15ec7d2855b0952277437389a08953255c10184ff09563cbc4cd406180c22d941d484a89263108c308492d8c7e2eda266c63d099924a62f3864b0a424202489c5e71e81022e325808a921b2b9c53e863f121a46e484586950bce2cea486c12f1f422ea459646758b0219d431c485f8bce17b4577474789d213c425e8588813f0de422083bf0e8e027a370c85f096f12dc65846cb803a2b5a362cbe517a5166642091da890b3ca47c482851bc50f5e17282e912fd0b2e362801f121a00c401982cb0d9617e424291930b3201ec379880907ad1b2e00f890d089d0f5e37083d70df90b2e00f890d00660b2a362c01f121a00cc48886c5081a113a362c6770cde19cc01880330da6113c8c9861723d22d8c361807b0db642b48d386c505820dbc196858915020bf436549118596121422742cb847a0b2c227490d90d601f4068810910362d42477c65b197a0092473c5ef22f1237e338907908e5230e10d90eb0b6d22ee10d8bf291672e9c15e821b0b76322242cc89903f6322a3fac4b10ca22d0426a83a518b614f2210c13312250cbe19e832e85130b5c144408b81160cf4210469790b20092144c21f05121a5c90546e3985634841fa83dd1a3d15362a68e6a8aa31b8c8128550894740d425147d393e6283c4888c2d12dd1cb611482270069092e1258cc48bab12242ea87d302123e7c0b28e57102a1cb433647d38baa412c0258e5702ca3e7a396c40904a23e7c6ec8f9d1f2e0e547cc45d58e5a1f4c02684c104d6412c06780d10fea1754327840317d11fd6026904b021209ac2ea90a28fa71f4c2dd872d0c9e199c33c90b28fa71cb42c284890fea175445d8815010222cc08383131186237c0b287d31bca005479548df8002394400a8e2c91873d5c0b28e388feb1cb42c284891bce3cb44618f8d002a3d647e687f502be0c4c75548c3955e230a00ac201002a091c868472da12e1cb23eec1b9036a047c93f472d8e5a12240f387dd155e233246ac4ef09e212e483748cd8d1a00223eec1e711662d740d8472d8e5a49e4396868b03ce07bc2ac472d8912079c194868d0fba23344598b5d157e30ec82c85bb03de3be44998961250e1cb2466c68d00362f5c85f47dd8d1a1f740a148c39f9a059473148bb810242fc40a80cd00360554459c8b302ae057c73048b39c02059475447f59f9a05a40b2815f1ace398c4a08eaa8fa717540408f8b020a0594772478f9abe142c6804069812e01a22cdc5f31d890ece05881730966306494583b28a0b1a3c330434d8c7e1fd21a1c53b0f1e3252110c43d069a10f428289b909fe00145c787c9211e196c11088b324160d0a110c43d0a0a26e427f800511be17d41a18fd9191204bc10d80251112077c2e288d30441141621e834d0fa6166a27fc50509fe27223e9c21b0c8e418439387d30ee3080c32f459b8c8e237c10180251f4a077c32f87cf0f3e141427f8b270a76272221ec5290b3510a621e87710851228e3c390d690df4774601443d88d210f43e6439982ce0e640b08df88a83381446a886f0a8232ea437c8d510de330a441c8831d2e3a646d583951d29220e0af888282bb32440ae48839dd636f477383951dd121fe5418a2e90eb478443a816702b633ba436c08103de04147e342a1a50a353c15046f589121bd4040486989222e82433c025108b0ec45b6482f91d200923fdcb1b11e51fce2a581fc8fe31cfc3f7c34f09a51f9e19d807a8f8315744ed47bb8e7e17d492540478c6618b42b080468f5b0cd41ab87388f57323401a82290e2d02be2fa801d045202bc37740478cb21f5402380348ef70edc804473f8bea158c1138580869f18cc759834e8e731fcc47747298a42424463947198cde037237fc51f210111c632c84708da30ec43d6412d85da04b2348c5ef13dd18362ae8b88863b) (ReplayFast.packedGroup 6 0xe07d8ee1002634b46278f4f02ce38dc08e81d316aa00b479e80fb1dc2004c6968c4f03a600347a68003093605e402286191e760abc2a58f510a6a3d3c0b38e37001e3734074805f1d92489c0448f4b1136253a022c00d1e9a03ec77080030a963d4424e8535005a3cf40098d2d189e3d3c0b38e370d3a003c6e680e900be3d148f191e505660112001c17901f63b840068f4d001e37340098d2d189e074c7a781671c6e00b479e81fd03260694764804f1e8a000c79d88291ea9013e07d8ee1002634b47a781671c6e05e462781d303fa069476481930d3a04740078dcd007203a40068f4d068a214c6238f4b20563d4411d809f23be3d1a016c0fb1dc2004c6968c4f03a600347a68179005a127424d846106ae00347a680fb1dc2152c7a88535002634b46278f4f02ce38dc34e800f1b9a03a402f8f4523c6479415c80458292146c81e8ec901123d2a016c0fb1dc2004c6968c4f1e9e059c71b869d0cb204740e9800f1b9a03a40068f4d02f207f41ab8193034a3d148f18ec9017a11845a78f3b150e00b46018f0a802700347a680fb1dc2004c2a58f511e9e42d47a382170822101c7a98f4911d61d443a5913103ca38dc0228f0a802703ec7708013226238da01dc143027e048c2694013801a3d3485a812f01f63b847a7815b1d1641445d7817903a623647a3800f1b9a06dc0928b5d212e010448a850909720f4c20387a91e9233c46148f4a801f03ec7708489001d00360068489001a03ec770800f9a5a075471b8c4f00a246d2006c00f001a05ca007c00f1e8e05e411b400d81f63b840e9800f1e8e05e400681550d32006c71b80131e9e059c696840300f9004e6e680fb1dc2074c006801302aa00a410280ef1e92019407d8ee103a61a6471b8b5d1d9206640aa8113005e0d5c7a28b4b03ae3cea006c01301f63b841ab80a11ea600846e6800f1e8e004c01d8087032638dc01f847101f63b840e9859d05d6047c1be800d1e9e013c0b38d2c823f3d4c01081791e920f7c3298f4b1012213402788271a5a05dc2c382c109021a02050c00f1e8e00ec71b817916be0752043ce3708e20bec07d8ee103a60d5c7a2859d1d120bac76481990e861c5479d403b88e203ec7708013001e3d1c6e6817900b2021c5af80a1007602547a588d11a5a03bc2458c0f0d763d548a181d91e920f8446e40a19a5a00e402c848b06fe0df47a58f4907c2493c8394087801e3d1c02c84710026373407d8ee11ea60084002803b00660dfc1be8f4b1e9241cc8ef843f07be19b41c083a115e100ee02c83570019004e0078f471b9a05e479e82371a5a00e400981931e9e0fd40b38e37010e00ec095408791360df47a586531e9100ee07d8ee1002605e40078f47046e34b47a781671c6e313c34e8659035e04741fa81931b9a00e404384011e92194c7a5888f012a3d2460d84e9085600ec21d9274810f3cf46e685770ae63c2c45782ab106d004e0078f4702f208dc6968f4f189e059c6758e36801f05e400783d307da0204696400f9b9a110c1c8848b01f63b8400980a1001e0d5c08f400f81f63b841028d2d00be110c1ab81c904f22d4c36087750f9a14d400791f103a6313a007c2db01f63b841af836704f22d4c35b8f45040a306c0f88821001e0ae4148867e801f3d14077808701f63b840bc8761001e072c0e38f511d163b2423f81250a5e48b20e4c17905be0b047aa411f9e8a024404980951d923cec22f832d115902860098d2d1e7a37340e484430d761ecc050827904fa3c2c08f8f54839334b41c891430d621e3445781c91c6e015c0e787991e92313c2708890839f38dc08e8c4e80273734221804304520064026804b1e1638dc11981cf1e7a20cc05080990d76004c43d41cf8886010c07d8ee1040a073c3a6839b098e3d3a0e7c44301de03ec77086bb0ee625e424c8193033214d40e78ec8846705e404084091e9e0e547a4420588da3d544078f5081f705e407d8d2d040a3a2c0ab88491c6d08a60bc904a840b081471b81651e9d085e0bc8080840b03ec69681790f45075e30b8f5483ab34b40e4c1671e9d06f622188b912f105e65b18f54829305247a74173989e34b20a4c16716ae38da01dcf3d1e1600ec8ab80a0825718147a9403b9a5a22bc01d8f0a823f0b2479d40fb82d23d3a07cc73f191a175c89a40e580162f1a058cb73128a04cc52740a9920204cc4c34073903a0f144f68340801b1f54192400b8c5a3adc03085f500161444749857b0752003438f845910d61b7437c86050d71003633b800d00fa1ccc0678263054d0036337800d24ae1204227400d80f616b48738438801717d4006800b044e15dc14a861701621192005c00d230a01840c78bd10cee19bc318862d0c4a18bc2fa867507520e8c6068cab00160aac0398eb1089d002e8c286d300c6024c337843b001602a422c828f00f61bdc37c86dd08d203ec158844f19e617dc379870106f60efc0e48b44801b18b475b86770cde01842fa800d05522fbc291800b16c201ec039833b07921d22006c6770bea15dc072800d0d4201ec84d807e801b03e405480610e3e17d42bb92470c5a3adc13c845d02e6412c33790752282107465586db0dba1be438891190da6113c235820509020034361832d038e1c3a07cc0a90c5a3adc07c904b029103e6030871f0bea18b475b80f90152))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc04d8a05158a050405d84a116e9026e49f802300962af42fa85f3140a2b14250809b0726124400082f71ccd06f655e90b315be171c4d541bb8046012c49f8139157a06ec0de81c91356168c03a8cdc8393086c49f81b715c6008c0258139037626ac10f8a05039219945d281cf866a2f1a0e4c9ab157a01d4666886b0b6601120dec5f51e2e28120ddc023028506de011804b1572080c0358a46804706e45718023043617740124023837a291c0dc8ae3157a26ac2e781b703762b7c322865d0f92423c01182f9025e291c0dc8ae3157a26ac2e781b703762b7c322865d0f922b8400b8b6f1589008e0308ac503722b8c55e89ab0b9e06dc0dd8adf0c8a008c32e41bd83722b8c55e89ab036e06ec56f8a0505ae173c322865d0f9e1c1c03a825c837706e45718abd1356173c0db86630f92423c52381b915c62af44d585cf036e198c0dc8ae30abe05e410d863b116a1f2c17c812f176e1abc5628c19140906e684b81b8836f06dc5719097036e2b8c0dcca470ca226ac34981b515bd06de2838abc836b2a242c281b515a22b8a0daca8922f62af403a81b5009604dc1a18ae0836b45ec32881b709622ebc92481b4836f03cc40a89ab157a01d484b84b10ca206d68698ac5151226ac0798abd0d262b7c250822f09221be465c8d32835f12cc28e845117d5066e337821106a60cec5dd812f0966134c50d816f1a22147494c837f08a903be07781bc831327bc09b8a2682f32e9c0124177967e1ef424586fe82e70eac5d680570075052609c84cc823f21e408f412b86160caa092c6390faa32e2091c05715b1047e4a684fd12b5046e2f5824e8227044c85d8b4282272d0c81683890b0103ee2b0858081ab035406b860281cb3df4897842e80832014309804081b72dfc15340bd8c7a18fc51c40a7857a0ec42128054814304d40998a38813f06d41de800f8206003a043c49f014d017e7198e450492336a02dc4af01b501462f6804f89222f3a025c05114ca012c51185f5154a272402d9223009e1a3419a8bd715e601d404380f90482017c13586f4810f2724552804b14462c9c02d8b2500c22554099834280bf2c2457984a1092234ca02dc05f009e012c51180870bea225c859876f00b624e2043c04f0d1a012c5118073866a0392009c01319b9017e3ab804e80a3425c027cb2904062f6c593404b80962ca42f7824e8097425c5528a650bde272431f80c2809326dc27c89b2808f179c2f78a2c808317ac13082e9065d00e63d28bca805b00b401c8d8304a63ce201cc25904aa349a016cf951aa2095c7914007850600e41ec8025005a024c0478007007b17d42d540078042023c0498c43000e2192016c03d00820ebc826840300720a0c11b810706561964044802d0cf219f4664836f21b22352020c0390b0636ec1ec88a700920a0c012891f121a19f433c857f0ac600f492680472096212400d8ead00960d8413a804f00821f6480586490d06147c4b6404f903a079c25b8e8913de289c48d8a09071a0b9c515404b865624340dc881d0002331402582df0582170473c404b86de48841a384b7031217e4709891a808f158c2b08025019e03440848107020a09c421980490fba050c40e8831096e287a01ec039007a011c2bf8583123e158c44a921903b5011e01e8039075e08dc0838105080a15f476685fb008e0902022c3351a1500f6244803907b20094141825b0006013c8258237003e15fc2c188a70cfa36ec02580510fba00f441989cf12fa264409b84850e8212da01ec90d05be162c1ab82c1086600f40224051903a0004715824b1cb9013e48680cf01a2042408385fd106627544e38403208621da022cead008a01442e0805e808b287404f4039808a013482580c91082021c2bd8dbb0cfa19e42d880cf170a166450e84c104b603442fe810903ca046c2448283014215643ee80390c8a066c63e84fe8073013c01c8ff8809f07ac1e6804f092601ca050c045009a412c0648841010e15ec6dd8679019e130412d80d10bfa04240f2811b050624342ac80bc810f0114026904b019221042d8810901a203340f2811b0912130412d828307a6100c1d483ab073e477c1678319010e243410180a10a4e0f1473c4087943a412c1678109019a0324244871b13aa0cac40190ab010e027e32285bc810f06c440e80871c26027a022c04d008a100c04482832096046c0f2832b1036031a05ec1df03350286110819a813f17044844089805200bc24640879e0e3fe47f68e79047e37c2039cb3713b1017e7b88fdd1be23fc41178441154501464ee89a1122626ba027c5c1138d0116260804504b6013414184892096046c0f280cf01a22dec19a85f5054e097c2fe8dbb245600ec027881d1cbd013e10180731cb90116018802909820134022865902a21f541938489023600bc910834b193e2dea022c283065500e62fc8203121a17046628ccf1bdd00b62c1857d075e08dc0648840802715c4437400f88b606ec5df400d88ee2742001c0fb1dc200347a680131a5a3d3c62781671c6e1a7432c8003001e425c48a84b1017a3e6a007cc1b01f63b840068f4d002634b46278f4f02ce38dc34e86590006074c08e884f035e40dc016819316aa489c2a58f510a9e3b240078dcd007203a464091df1e8e027c7a5844d078100b62a7854b168212c422b80bd0d11) (ReplayFast.packedGroup 6 0x106c03b425384a631b46a6425395562b920e3c1ef021a15020ccc1c5073206640ad8ac6838b2dac6308253049a38920ccc39918d905f6258853c822f220c7768e9b02ae394a08acedd1a0a059c70a40f38d1a03a682c80f30ba21fd206ac251012b20545d740939af2205473840858ea6004a01fcfc105f60244049808f1dae3dfc6f6803f1d720c4c1878f6d1f9a45fc0e380851cea04540cc817d1ff61b7c8bb80d50b0a21ca042cfc1007e3ae418580931efe0c4c1878cb5012245fc0478ded0052328417d8085180612c43f28846810b3db479a86d90e162fc201fc08f1bda024c7bf80911dae00a47e082fb0fbe045c3679155222600fc73a8085061a3f348bf8a8d056e2fc40c991ed1e6902160488ed70fbe1b5487086cf22c245540e28117012a3fbc0478ded01263dfc064808500563db415a83750db21ebc42482791afe09a407487b3083e448201fc2fb01223b5c3ef86d521c21b3c8b08117012a3fbc0478ded01263dfc7e08199007e0c242cb8ff522fe0c347b68c0710e60dec1bc85851fd640b47ed423b8762005c3c180570475092e323823f8f961dc211dc03b09b508de29c831c8467087c11641358a0613f402540a9815204d409b88f682b335e475a81591ce108a602c813f0ad64772110c68b0c5e189433784d309aa33a43358551249241cc03d86fd06a646f210cc21b025e20ba10bc7830049022600d80888423352c150420587561fc20fec567119507ae2128c1883bf0e1423e92590fad076e1d5821883af04341bb41d589fa235a0e4c0d304fd06ee2f69188833709ec48f4191826643120bfc4af0092027c27e816f173505062f7882280930504024415d8d1a2162024c99500920cf44d140498092050684b81828093260c0ea89b7132a01240bf89b3026e05744da81f90282268a0bfc1d5136e260c4ca82e30306194425884ed02962d7435181f9039101264c18995009226cc09b851f130621c4849404982fe01244c181d5030619440dd8b410962135429e837d242629044d1819b1a5105fe02481e301c60d220aec77718ed05362d987c5010101260ea8183029a492440a80810baa2ebc08280491df505360eb899503aa060c32886c30a8a05741b2835d0cce19fc0a685731681053643a812f037605740d681a51306064c4d980491d52359476a8de5029a1e34356819117fa1e040bf41d783aa060c328898309be139429e84d51366012437441d58376060c3a787bd066e2cfc0fd83290a562ef40ea86c302ba3ff45ae809e83ab06ec0c1874f065226543258b3f09160cdc5de81fb24f216ec1908bfb1ffa17942c941bb8306425c4ca898311fa04cc17181bb20b9072629089b4837b18ec46f41bb8bce26ea0c1c9bd040626f45c787cb0c762e7c4dd400b8ce6002a039c1bb0b7601cc547818315322e3c3e5892c830717b42dd863f03061fe454941838bda18fc2e88a950c9216ec5e788870916147c0c140738b7626540de81c900e627ca0e4c63f0b4d01ce3468072837b06f449585bb153217645c7855f0f921f2c84787790392086c5f981790722386c54841c99256223431f82f9025e04e45488c190d5e27ca0dec1bd132906ee4ca81bb15320cac32185cb18de1f243e5908f039224b454741c98392018405389f31522087c14f41c9925604cc72e82f90286086c43341bb932a06ec34681bd125604cc03989f30c7e1abc10f8f00837b01844f98a8105122a5a0ddc68d151e17b40dd892b026641741728a8083772a3c4ca81bb13e6087c2f6822d150106ee2fa8c8d0b46244453b41b5800a2e3a07cc35302c6341c69a816502be331c8e68ce681e3004407c81b501e206ec53c41b5808203e42f3833514ea262c2e081b514f21a3419485f90c9231943b18418836b29d44c585c10c8a1b1a07cc98b01f229e451e8647074d03e634681d5131645b453a81d5036a01040e480f9037a28f20eac1b50082072407c8a5b147a17442eb8a750482345c250898b045e17e47b541c9836a012c31e8a3d00821c64536898b095e07242dd85d114ea1574326862300250726020898b0bea28f464681c9112e29d40dec241045e17040de41c9808232344c58a3d075229442e6851514ea090411781bd8bf23dc20dac68d008217d419a81b514b6002c33f41b5808217d419a868d24ee29b40798a510bce124421181bd072211143b4879d20b228f42e881b4837b01042fa8a3d112e29d414d898a836b06d44c5405b8ef21e1402d4041839206f453c89eb0022004c0788a3d129201020e4c98b14ea17040de8a79002227ac84b8a3d0a761e743dc88e6837b27ac08d801083771f8c0dcc005215106de3f19122836b14ec53a414182de286a04dc86b010249241ce4023a2f62bfa009c01303722b8a009c0231b76004a011c04b20ee291a009c02300962af404d801315c62ae42e48a4700d624fc30d85ed0bde2b140308a048027026c011804b157a05044d58013140a0b5c03a825d0e0a423c8a88a46802726ac0a0802300962af42fa81b50c9e17448598897148e168c03a81370d72004a0daca4715be26ac84b81b48283050455e409b957a026c0a0c5cd1355026e523809b1356008c025863d157a087c502806100a22b1205dc5ed179d026e523802300962af427e809b127e086c0db8ae3037a06ea04dc023009624fc09c8abd0bea)) (q (ReplayFast.packedGroup 6 0x18040e087d31caa09f47264115828a071436480cd022a055425e805c822b0714000857704a6071c1268cd119a633641ca8cd6818b16cc924886b010242fc13580c5019a041400d8155022e091c07cce151c62057c6fb40438ca2002484b810d01f2010a086c20f02860f4490984b1185d010e32890970086043419a9097021a1b243468bc6821b1b24086815501c20e1c1e8410d80622dec1e8858b038903b606680d104ca0552031d1fb02a90176093895880871b24004805d01ca018c3468281212e15041a9836110ea071412982b3049a336465f82fd0396010c029829d20e1010e5e48cd519a2000407680430882043485d8b4308be335c1f48a8e821b1b2413c80bf1056119c66b810d03fd017634686510cce0a0484b8b3d06fa035c0708483022a1b2402e81550aee0714092c3610a81017625e84ed024e017208ac6cb00b203d2072c6510012039492486d302520df408a81252529045614092490d1a194408a866682530a04924868d0ca2199c84b8145022b331c72181691c2e0d842bb81c481cb1944004909701ca04540a28cc71c8604a40b481611c2e37e40e98747021a1fca0a2c17d028504a6369868d0ca2199c14090971c76331c7218e411c7a05a41ca8e1700020d841ae874701fe07142ba9030822b16cc435881504d6031471a800103ca0a1471240e581ca03e604090bf01a220b2072cbc901ca2d0c1e8921301c203e40a1869924f503e671d8cc71c86390471f8e4502c214dc6fc842916ba142c70540e58062083c6638e4302d2058470b85891bf102567208e4307d238ea049c1ed11c901d6924809480131acc0044023945e05940e2400f833228ba004c00922f6425c34686510cce1fd4072800f066e03e42508023012601d405bc53124ee12e405b4075822a04dc03a4093892a22a203ac4f9012601d43948afa822b1a3484b8af516162a9c58f849300ea140c32586871af20cec0a640f985020cdc0fd868d167e03948bd87bd0a56129408787c5064210f407c909704c62ef43288667094615d443f4023962e008c250804b092201d409b8135012503968bd80a38d1a0cdc08a862f0cc1003e3468337212e1acc5eb86510cce16ec52980750fea299c27e804d0cc22974248839307fa1d6c3b38779037632cc26484cf083a29bc256812f0a6214745ac818702aa2ef42508158801345ec0048585212e19443fa821301ca087c0518115001e320429e826124261a642764115866e1a34330866f0251003e2c2868d0ca2199c19b9097001e14c493b80b78aea15cc2b486750d6a41040aa91f31935003e2c280f9001e425c2c2865101f232e405b81150f0e13bc276863923e6484a08ac281212e2d740d88489028a233486c8b7b038a04540b28a2e828b485c08081ae816f0a0484b85850ca203e465c868d06a60d840f881f7029a05140aa801b16f602dc0e28a2f111603ae0b380ea828b07c4328918a814700248bd821301ca425c2c282810d1a1fd419b862f0c6612f425c866104ba028c1a98361245a05340a282690482007489b426985ae094a0a2c65110de05148c1801d04ea29fa051c585097609843468651066e18bc33084b9097a18dc31990970fea028c4378383230616048558d3e8147161425d826104ba12e425e80a2801f003c3de426382c6308a007c52b001d028e29384890a81003e19b8b3f1ffa48cc25280a3001d098634680e1242e0f4434f425d897a1a3484b84e102aa485c34f42138b0a1a3407b80f914ed05760b282ac81f318bc09440e58426425c2c2868d0ca2199c3fa85bb00ea09744fb822f01f210c43de851f01ca289207cd0970d1a1fd419b804d0cc2285424880f909423da46bc8163029903e634686510cce0a0484b886d01f2057212ec075212e0a0434686510cce1fd419b84fd026e0134330825d03f61ef459f852b10da05746458321094a040c915816310fd097625088690125084e84b85850fea28344f982130e461e7c29d8a10842704dc8dc89fe83cb39040008e3d0a9238ea0d7cb5d0d32055457681b082530a0484b82cb0c4a0cdc635807b06a60c8490f4125823a210c8ee404d977a1bf2004c009002100ae19b909703f62cfc0d981ef16ba1502004c58500561a3432886670b760a042fc800906760d4c1a8804d0252179c0924129845e464477187a702be1aa2092c5bb212e19240bb80f10a06175c51a404d9ede3e4c123824d1e6e360402687e8801316142fc802b0d1a194433385bb212e049400482d102523dbc11785e70c9205dc30480f10f6e1ed486d900b0e623df420e851f0a422da451d41298d1a049400482d10ca2199c2dd909702521ef459f851f0916179c3249080825316ec07884f90aba179c30487b90f6a1e74805858d23223df41dd8d251471049614085850bf200ac19b868d212e0d840f881f703f604947b78f93048e093479b81e51b010496078855d0ca2199c2dd84f9024a1624094869909aa291451c833d0601049607884f90b0a17e40d78a39045e3a3c51c822f0b0a17e40ad8161024a212472341af8ca22d042588ba9231606940d79276824b16142fc8a39045e34e2015c68d0ca2199c84b840d0482058c1218d4f003a00ac01780330426033c07188cd0b4a412c2c481250962051460a8cfb1b02056c66f425987ee30f41f783e51eb5095e8dc801280ef) (q (ReplayFast.packedGroup 6 0xb45914043a49a018486f402d89f22cca015c0010655003e1228d4f00590026281804c8003002434690970ca2199c000800f0056010c5da80a90ba201144e58999192a1c748058c1d134d013624a8546808b1a3432886670bae1744015909700862ed40548045009213f45d285f3212e037404d8cd9039a236c1f683db1ce2044c735404591f2241464a871d2016307447d4043a192050a015c02b0a6a1a3432886670bae174402484a10a06125464c90970086179480a8cb68087010c48284e71339010e31f853e805718fc34686510cce16ec01585d70092010c0228051137d01163288b411752088411440438056425c079804a8057130c0a181370d1a194433390970bae0124015804d132d00ae27e84c309220e4c7388e6903de4a4c149815503ae1502007c0010012010c0078045026e425c34686510cce01740fd87bd005610f4296869903f62cfc0f78bfb03ea1ef428f868d10fa00ac19b85d70dda15d4024817f1916027c27e89750352104a02ec045212e266c026c9c522b5011684b868d01d21944333804b133226fc01585ed2359010e34686510cce175c29a80010c7e1a3432886670b76002484b8049008601142e887f518b202ec4df4045866e00240248503009a1a343304043866e00240248503009a000434686610086425c4cb83370d1a194433385d1016e31ec4e04043826e130c02485030a6a1a3432886670b76425c21d848f072636cc3be875d07f60eec491804324aa10da021c049087614d42508b768003002402190970d1a19443338985000203c44bf85bb0bda124c8ae898d191e0cf44c040018002425c4bf868d0ca2199c2dd85ed0c9605da021c0090002003e34686510cce175c2e880a280031a3432886670bae1a343288667212e00040a285d10219000602480010d1a19443338043001e2ea44c380a909fa33642a681d91ced003e021872b009223dc34686510cce425c022800f00ba261c27e81970e6a1d1a02ec4b1018a4102022c5d12059010e02480010d1a19443339097175e261c05484fd0d923364734839307da0f6c4c28e711cd617442f98477022607fc07681c680031a343288667212e45ec0f78251091201bc47b85bb009216cc0408815217e09ac06a8dcf019e033400e801b130e02a411e815509fa075400080f9012a394c100809880131acc00440338d960f3c258813f024247740ef822518ce486a004d17b0011003e5ae86f109e10026004868d212e19443338043025e017c007826b0aee2ebc1e280b1004608bc36981bf04b211dc5a190bb03fe0b3c7b78d3907de3d82011c0a1125e04dc48e400f825e1a3432886670b76425c00782d117520f141a085e70c121edc3dc879d0a7602f43b1400f825e2ea4019805f00461224517800f212e0f14058804509fa0284497404582961a3432886670502122419a85bb212e08bc32686d3008a0dbc19d90d905fe12f4093872f0c721e7c2ad85910ad60eec12c4045866a03fc2c4904f0036017414b8ffc8067008c244805f01bd003e011848900be04bc84b8033145e003c0ae907100361622019d097020202e405987db0036228c90b8154804704bc140802306c216cc2a08023212e00cc328806305020d4434686510cce425c90b858b02aa00c425e921b02ca18e2019c0230bea011437782810d1a194433382dd0b660d4402f9097005e00cc39f8abf02aa17e4070921b03fe2cf486580b10d8a1b8c65482491b010116140812f0b660492011c04500be04bc05a8023001e020485f80cf003a09c206fc12f001d008e05a805f212e04bc94e8022816b017c0979097016a008c097801b217e28bc06280eb1075031625e84d4804716240aa80cd0102008c15640638c6e049c8f98063208102d60978651016a20ec6e3815b078d02d62588baf09de224c276405f825e425c38482411a96090c6a7801d005e033c06f90bf00ba05541088ba90dc220ea021c0090502425c0218c050e1209040b18d4b0486353c00e802f00661b2c06780df01c642fc0aa83d10b4a13c402e8211096e150443a81290bca017c4ef833d13c1017e626914513e1017605980b5066a148a021c68d0ca2199c004909701ca010c0a280c50d92017c08a8575022e410402e84ee822f014c38f9097050219440a284bd022e0d7419a80b3019a053208bd09705021a3408b858921b20dba08bd097050219440a286c909e2150407f8128822b017c84b82810ca2051406281c506c204542a081c505020d6c364868d212e055406f8101178e0b7a08ac28106c2425c3288145097a13a45f18e2319be05a473b405fa12e0a043288145018a1b2408a815906c20d6c08b85f505ba0b6c15484272082053425c84b101c207fc02f81950316215a02fc54103c2017c2a98947250e04d47394117a12e0a043288145018a1b2408a83610d1a199c90b814d022e05962b4836282b3425c140816b06c219440a289230d1a199c2b681170e5a485c0a6c1550a81045e25e91d4822b425c3288145018a1b243468667038a04542ba814d02b213c42748637022d056634686510cce15d484b814502b22dec55f854082b31a3484b8335054e0dbc16281e3069105363288281212e1d1c094c35d2061045e328868d0cce425c14081450d9225642bb84bd00022d7426f81550b12436406f80e106de0cd41e1826f1276) (ReplayFast.packedGroup 6 0x402c2f681391666238401690c50a8e07b4409909f02da05c4236849703461a14038833f017d038e14489d28187274c51585ef09961a548458a7324162b7201dc001007629cc55884cb01c628ac2f780c313a5038e000803b01c62c542f685f514e62ac4171895f09961a543ac908b0f3a1a9407281391646274c179821b166a14ec48692651d9a01242dd873a81cb000401d80e3162a17b453991451561038e000803b12be29cc071812f027207ac59140e3800200ec5588a73081e2cd201dc0e50076190c073892114c6038c04e80c901e1038e4c480e281cf190c00084cb01ce038c2e589c1047e2eda073c0e500760274101864308e6179c03240e58076190c10180e3084a0ec494587ee81c7009410d84730bda296461f8a9c809f17d44128c7f040a230201dc203007617bc00084cb1d0500ee01d89e920ee288201dc03b009e012201dcbad0756085c1d6803a809f000426580e313f243242f785c9009e2a72071c5c90002132c06d90c914b21244425801081bf1ff459040dd8b7e1724486405b89f2016a024c0010091016e290805a81ab05bc0c84073a25203c2024c049049e012406a8073013a217a06dcc3f0432231a06ac04901aa01ce101863b0b861d8c03940d5809218ec06d8b0101ba2a5c0da87c90ec6217c030894b0192035206ec0110406121c61f88c710be086c097806111d2252c0648af681b7080c31d85e717b201ce23987c90c8e06d403940d5804e2bda067c5d9014d012652b8ac10092284c0678b0480932c14024894d14ae18fc2f386710e4e2b0492d8af91e82009c54c4049958203545818a570092036c030808915e1036e0598a1281ab295c560868f119e2c140678a1301ee027457e807d01a60cec30840d3813a1a3c07b8a771132297c04840cf8512060a065cc97116e0022064c20309ee415c4b540c78bde179c50340c584361d8c05ec7e30ea6042a05dc04709ee30e203bc5f302f220bc1d88076810b021407840b98bda06f205bc7e319fa3382039c073146902d6433856f02f102ce2f7823281630cec19140ada0ba188427140a3874a03ea050d08f237204bc10e83370a0a48cc0fd84530fce0c8a04fc5ed2179027600586ec808b0114400409b843606f204cc90720ae273204acfad16fa3eca044c5ed0c7e124c04440918bea002c13340818c7e173424a82d705b10196598895d20ae2c8200fc65f0f92423c00f82f917ce019200fc65f0f92423c3a9893d003e2b32032c2030cbe1f24847875315b62dbc56140378b82239a00fc1391faa0be200ac025015a13ac0bc4003806e02040828ef5020e3e1c06880cf10d6378463190bf04d6205400e801f1e4e39741e88585002a000c0ab823d1d4a0c5c2708234806f02040828ef5020e3e1c0848fbf01ce21ac6f08fb300ca11ac85f826b102a492401b8f271cba3eb461889ad050a16bc02480ef05a607a2047c59b004902261169085179e1edc12a860a80fb07ec3479299063e144a03dc21b097d016e02d850d0f2a2e2a03ccd771796178c352913a80df17ac88f403d86d2218a00cc01910a100d61a288c48063095c078400d8962135425884d3074a009c0378031140612c401e813b00020cd41ff8dbb006a01e429e842b186a032c2fa8c8d0dda00945a682a3001a010c35e832b05a231745e040798caa12c419a803107fe04ec013806f006a36ec0008c0a80df12c40698807172a311403c8655231500f601384b118fe19bc3128c6b00f6206c15284ed0bee01fa018c027096202445ae8ba9027a04ec0d481a5007a19445a084ef0d360df40e78035085619e4018403d975206a409d813d012236ec01384b100de01f432a885d0112411421c854305de082c61a803c81130cd40138ba90352069403780c7080a036a03ecba91b7620540378ba9034a009c5ae85f9044501be013832a80c73a846ad81611f75017e1958fbe80bb12d4525403f85f21f8a019c26b0d7100c661a85aa804f00c46dd862d1d66002c33786730bea009c19a84b11752134c1d290cd00f600cc01f8cf9061e0c341e78855044a34a40f183b9221e0dac0f9809d04da089c8854033896200cc01fc439181201f2019c07b0c5a33e418787be806317d45a08027066a12c442390390ae2305c0ed4029805204fa013cb4105da18c4013808f01b1009e019803105da12c401f88611752009c42d813e807f00c417682eb0c620cd42fa80d90756492c01088070aee00fc84b82871192238c47688bf110a108440b4031806200ce31a8eb2806318c419a8bc70d1e19e419a80310faa0d9c1dc40318cf218c419a8b470062106c1f8862b0e7100c67ba83650cf218c45a3847905d6196419a84b1035a2d5c153926101c600c437d864102f500c6258837d09a500a601483ab028500a625e815105da00c400d8029005e196487680f5057e00cc1129038806700cc15f8659006200a400d802f01ea0544876848300ba050c176922116f615e41d885f117aa0cd43d6910d1a5219cc395855880bb12f41768031243640e2019c01b217e05441768031005200bc32c8143076243b407a818d0f0e410c1c180331d26089466040518ce2417439382e505f226bc10f8a08809b41dc61c4045875e0e7c3ea83cb0ba6157c0fe8834800f19641e5819b0ba63e94044839f075e07f4003905f0666451c06484a6805b)))) (q (q (ReplayFast.packedGroup 6 0x14e21190130c3a177a00fc053003e080c5c787c9211e005c85480c70fc6482c04d8fd90bce2462029c09d004a086c1018b8f0f92423c05e90a8803f01ac1828203171e1f3c3528017003e012402982d70bde0fcc3074053803e01841018b8f0f92196c347833703f60b5450380111912028445d401f8326018400f85f303020ea40e8849d20ea122420a401f8cde080c5c787c72016005c2f9801f03ea190c342926f0b42243a00fc01f093a14a45d5401f8cb6007c4778bf3076a014c2b58c491005014e2f9857d1d9a18cc3139245086a1c5a00fc5f30cde07d425c865b003e047c2f98b7b043619bc1018b8f0f92423c00b865916b20834426822b00a61194245831118ae0b8417986291215007e03d801f150e006432c85b9042d007e543801e80f736ec00f807b004a42ec40386b5213219bc6dd88f1003101ee0129099100e19bc03d801916f642ec478407b804a426425983ab15b21362016c7e104ee332a00ac015100e02d200fc0270031005e03d802d0132007c00c81b50f92423c04f821b05f204bc04d87cb0c76005c5db89a4813f085c00f409b8ea6086c10b401f813601ec016801e8133026c03d802d013e007e101801f1f92179c04c409f813601ec5438203004a086c60f85b68137007c28080491b76080c00f84f72152179c4e6402d803e00b404d8061013e13dc4b9811b1399027e04d8061040614cc7e4409b804a086c00f802d00f6282c27b89a7097e26fa016cdbb0136009410d807b003206d43e4908f0ea600b44d2409b80f6007c32d85f3150e0ec411c80a700923aec28088c280f701ec04d8a87003e080c024850112d5026e4c286430bda16f203dc01f0a6a2924321807b013e261203dc07b11ee007c29a8a4900c225a42f78e0e80f7261c064801f803e026c01390c900f5026e04d801f036a1f2431d8bd91399026e83b801f036a1f243f18bc480f732dc0dc401f803e01ec1b680f112ee266c00981cd067a092c39b922913ad01ee00f863b00f625fc4b4898107ae2014008407b839a02a404d8a8700f5026e0128cb7013502a602480030b92086c7ea82f280f7190c10180a90d7d007e03d801f066a18ec2fa809d19c60094002821b015625fc47b8985130217b440c40ab8c7607341798727138a19c200fc01f00f701ac078801300c2009403d89c2803f03c44cd8903003e012c09c8203118d026e10d802d130a23fc4cb801f131e26fa04ac0bb016d024628c800480ff3444002407d97d62ee2035c6ed00c201ac5ca868f01ee01f443580d3066e07ec21c832117f501ae34780f70dda17d4035888910220242035cb95040a1bb40fd806b053201fa043cad5189a29aa03fc89900fe2fd43de4077943646e40b7871d0d56146a039cab7067a2ba2035c3392455015627c81370e51013e024857b07aa02542b0855f16850066001826b0031011e1078f74803300640358a1d040618ec03b8e028033196c195843900d6011c0018049009e128402a85770bb2061400c8bd50c6e135a00cc22700321cf41a7859480ab128410180491ac23efc1fa805480d7011c11d40558006086c039820319fa190c2f48472808f00340238a1d0092080c02a80110a0e198c3e786a50bfe181c80682d1066201ca02ac047143a000c101809a808f0ec42f980030436196c024804703ea021c08c8396808f10941d8805500c208e402380411166004a023c31b016e14040234003804a000c0358179108a10942b7406b804a000c03082030092141c7e4804d809a1f8a007cc390ec5000e01280030e06304442240038092080c32d80250be640241c8800317b6009410180110c86197c3e4908f001e2aa44e690e3144a0274283804b033e125483f80050b1e147c1dd81f90caa12e46f5400f8406190c32f87c90ef20faa001c2030cb6176432186970ab62f84008865f0f9e1e7c0018b2b00d624dc483918f12c9000e32d85d90bf2012427d8003001e273203bc5070091000e0a7865b0656000a032c0dd009100160008004807716fc02440058076080c5c787cb000a18ec5148694800b00ec0028061004a086c10180771912019203bc03b04062e3c3e3900b0f9e1a943218005002229643aa80ab0d0a22ac07840658076080c2fa800500ca0cdc34781fb03ea0b5494f4065800a018456180130076080c3ff8b8e807700ec58a85ed15ba274c53984cb018617d4002833900762c543ec8695045a45a4845821b01122ccc41281fb0162024201dcadd000a01845158b3501c629ca016c2030171007e10180da800b0014000802d007606d43e484cb17b1001605f8005000200b401d81b50f9228a403b80de800b0194000802d007606d43e584cb013a00145db8a58800b00040168065013a009410d86430076001400f406580ca0004265803b005a06d43e48bd9166101de000802d0c8600ec002801f043601dc0124065817e14d4000802d0076001407280490a021254224814100ca00ec000802d036a1f443cd80270012245a072c001005a00ec0da87c9099606e45ec85ef0bda00ec0728027142d03960008065005902fe000802d0c8600ec00286c6805b00b456e80c312be29cc265813323721c9c8e9809d162900b65398add05ca030c13c895f0076009c5918303005a274a038c6491026243427a8fa5009100b6591925b0e4a1e6c37586a70e3a) (q (ReplayFast.packedGroup 6 0x50c024c6c91049011e01a85f50d1e011c3168824808f17d4749806d0b0100d605085d9007617d42fc8ca71049006e619801b0002023a00dc7bd025e07ec19b868f006a0dbc9198b3f03f60cdc0d981dd0d1e21f43a281f51142006c1044035a4662cfc081868f03f621f45ca80350056070a020cfbd0a163b3a010c5bb008200843278f43008900861d590b5008e01142dd832b0041011e1d883ab008216ec23d84a5021e040c2928230808b0eac5ad4041875600040324021a16a10e401b8021008a35740238fb108ee0df44589069175212c4020811109ca04742aa842b0cf23b32022d0b5087200dc0108029008a355c23b837d116241a45d485b50962010408884e501ea31a428b80911ab22d743c74041896216d45d4854b0a9e159428b80f4806f00dc85a8d611f82324c0b3854b0a9e39742b28fc309a2002c63481a51f7202442858ed2806f3efc01b8d6100823f0201bcfbf010604147e08553195a01242728fb2802f00dc00b404987ba0122023c3e7009101161f1804880830fd4024402987f2012200ac5cd009100462848c78800b19bc002400b80b200a2004c0410cde1bb400580770012016c75680410cde01cc2fa87e3010203c402380150fee01242498053008a02845e785c10021014e3f18f4100e1011e0048041001601dc75687e301e21d643b584930672016c75687e309f20c1c5fc851f03ce2da420e876d088e0e4404b922b0f750026006804701e201040398015004e36ec0388049113a1e4c00440478fd60106005807701020014020808701e20814024849100ee17d40358825002a063c003805d00fa2f7c5ee80470781010602d8ead001601dc00280730fc62f2c3b287a50f161f8c003893100a60cb480d400b813a018400a80f100162a1c0f58049025e00243cb86d701260042005c0f1010e00140038061001610ec3f180811d5a12e4039842d015e3d043b187d900e21e843db87910576200c62b855b002202842ef90010b8211bc2c640378136001c0348041014200dc03740698136001c04c8ead00b6004416b807900ee17cc80c85a70c1a086c2dd8ecd01410106020868f0ebe001c039801105ae026c04c80691712187c61b833b011600543ec805d170d022e34783371132485c13985130912040436d866102a501a603986130c2a1f0c62f87b102de0174389801500d20a2a020c00700220b5c04d80990082022c002878921f6107403b8a870e06420c10d89250262314c80c408b8116001a01bd0db0f6e00dc008408b813601cc045807100220294050806f1fca00da043c0070a42179c87d808700ee3ab402d84af00c200543908072810f43ec03b8a87009212540138071125216ec41e911c80fb10ec20e8423000a0dc403e40038006021a028c00300a10176001805c814f000c0c440a18006243204fc0030ff5026e00192068133000c348409580061af2047c0031039021600190f88103000c442407b80062c3a03bc00314c101ce0018a4a80e3000c521405b800629aa02ac003107d013600188648087000c565403f80062822018c00315a9009600189428047000c4d740198006271a00bc00313dd005600189268023000c4c8400f8006273a003c003000e003c59740079b76001a007c003001e004459c801f002d00460018015000a00644b3800715d236ec59782370021001e0018ae900220b9431f800f0046259c0038b39003e1a5484580250a1e0bd200fc09d003d00960018ae9002a00140ba800f0182009c3728ab700e60672003c00300462ba400a8535000d008e00180110c7e012400a800f00d6010c59c8eef092a20e473d800d165d007e001924c8033000c0088015000a003c0358b39001a2cbc02a805b09262c7200ac003001e0cd44798ae9002a2cbc00c89670022143c00f85e5249a338c21680af167212e492d80710e4a01dc3758073100621040a180d50259007e0018015003200442878c4d15d10066001801500862cbc00bcae91016004200ac00f001a000c0078967002a2ce40138dbb156e01240658010802b1fac007c003002228cc57480b313b9001e0018b39000a01244b381a1156e004411b8b2f004e28cc04089dc8007007c001800f0abe05e410d8007004e195c0da87c720161f2484785b9010a03f4002400f800e000c00780150436196c00b8a87019d005e0da87c9211e1f2c31d80bd0d29003e00381b50f92423c0018203042e086c854807b17ce00fa003c0031b760062001c20300061f8c8544003800e003c00b80230bea000c10d82030bce06f2011c5f50006086c10186430022197c3e4908f037a30fc17c8aa90bd204e40308936800722240014017800e003c00f8be10046157c00b40238006004410d8203012a06f200bc08f0aae081c12d400f84062e3c3e4800f0c762f6483b8010801f080c31d8b8f0f92003c101801f171e1f3c352879f0096001c00b8025004601843aa8b0b23222c32012caa70b8a2aa2011c203171e1f3c3cf85f9000e080c00b865b02860cac72f83c5068246440114007804a007c0da87c9211e080c0db8099009a141c27b8049010a004c018800705e2496c26289611f1e258a04cc1b50f9200940db908f0c762f645698341237101360da87c9004a06dc3bf8be10681009602681b50f92423c31d8061018a009203dc025043602f2026c04d0371) (ReplayFast.packedGroup 4 0x2542508011005900be7508fbb02c2057c6ad90671de100b603a832b00c500ae000800b1149009e01d80368023047400584b1188a009c33e8335014600441d88bb316ba1a6455f8b9301c216a42314011804e19dc000802d00562f54095802700160474016802b0caa19ec6dd8001005e06ac34c8abf02fa072403f8315002100be0138677005a00ac0058c45023a19544208e7c805b009c33e8dbb00021dea015c0010016009c33e8c45023a36ec4208066804f2d041d883b7003b002c34e811d16ba1a6409f80cd0039007e005802a803b0034406400b8002009c25885b516820eac924801d16820ec42da802717521a3c005803d02762e540fd869b01b100761d88085074a0eac02280950df200742af8517042a105c1158081009a027c02a821f1e29007604a80a10bb200ec64e8bce8033009409c80308023128404a80411f6d00162fa8047006a0cd40168c17040a0064151825f0bea001404e806b0036007c05080070aba17d42fc80110bc200e403d4019806a17d419a802d182e0814002804700d60274050801b05a2007c81f8011003201ec2e086090c7a3102008c335000e00442118e6f011a00740178146800b0014412402d803601ac01a81730286089c2fa8335005a0122023c5f5003614ac02380d1006a1f8406b820500d6))) (q (ReplayFast.packedGroup 3 0x1d8c3db8021004600fc16b859f0b4e182c05080151f4a0042011c289014d0086006800f1016008a00fc1370061007631f800d00a100460098493008500362f3800680172ea48648b41001a00040088dbb001615dc2bc801d003e0114010868f0066421a00fc05f102a0cac6ad80291f7500760008dbb09162cfc04a400d8022048c000801100ae36ec00584b10bea003419a873d003a20541958439207202842ec803b009e00dc01640119b7600042ee8dbb0056000400584b100222d042da813f00ea0cac0908439207202842ec8026802300046dd8011003e00b62508095005d00ae0008dbb0056003400581a71766) (q (ReplayFast.packedGroup 2 0x2c0028003002d00160048003801e001c00c80030022001400d800f000e0034012803102920e441a6821b1101004600d801c801f001c006808f1899001e008801f001e0044003806b00c204dc025808900f5003e0088137001d0046003806b000700346268013000613e40564007803a001c31f800d0036) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35486 : (runProg 6 (evenMask 217) (s35486,get4 s35486 0) p35486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h55 h56 h63 h64 h76 h84 h90 h93 h96 h107 h108 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35486 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4060 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5224 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R Z6348 u55 55),Z1847,Z1847⟩,⟨(R (R Z2876 u120 120) u127 127),Z7044,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4300 u90 90) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1083,(R Z5419 u93 93),Z1083,Z1083⟩,⟨(R u71 Z2019 71),Z6620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z3230 63),Z7193,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4911 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5689 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z6769 u28 28),Z2259,Z2259⟩,⟨Z3505,(R Z7464 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z623,(R (R (R Z5074 u84 84) u90 90) u93 93),Z623,Z623⟩,⟨(R u65 Z1694 65),Z6076,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z6880 u55 55) u108 108),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3715,(R Z7687 u55 55),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4126 u84 84) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z878,Z5269,Z878,Z878⟩,⟨Z1876,Z6424,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z7080,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R Z4355 u117 117),Z270,Z270⟩,⟨Z1123,(R Z5460 u117 117),Z1123,Z1123⟩,⟨(R Z2077 u120 120),(R Z6696 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),(R Z4944 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5764 u117 117),Z1390,Z1390⟩,⟨(R u63 Z2404 63),Z6801,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5100 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,Z6148,Z1743,Z1743⟩,⟨Z2651,Z6898,Z2651,Z2651⟩,⟨Z3786,(R Z7739 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4190 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5323 u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z6492 u55 55),Z1931,Z1931⟩,⟨Z3018,Z7102,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),Z4470,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5530 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z7297 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4975 u93 93) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1569 63),Z5918,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6825 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,Z7586,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),(R Z5140 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z6220 u108 108),Z1788,Z1788⟩,⟨(R u56 Z2673 56),(R Z6942 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3835,(R (R Z7764 u28 28) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5371 u90 90),Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R Z6560 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7141 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4641,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5568 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u107 Z2230 107),Z6748,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3446,(R Z7413 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z555 12),Z5037,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1649 96),Z6004,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6846 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3661,(R Z7611 u55 55),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5194 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z6280 u108 108),Z1825,Z1825⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6999 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3877,(R Z7823 u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5233 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,(R Z6364 u28 28),Z1854,Z1854⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z7054,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5424 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R Z6640 u108 108),Z2024,Z2024⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7211 u108 108),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4919 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,Z5710,Z1369,Z1369⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨Z3519,Z7490,Z3519,Z3519⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5080 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),Z6092,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6886,Z2629,Z2629⟩,⟨Z3738,(R (R Z7696 u28 28) u55 55),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4142 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z909 114),(R Z5288 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1893,Z6440,Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z7084,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,(R Z4374 u93 93),Z289,Z289⟩,⟨Z1127,(R Z5469 u117 117),Z1127,Z1127⟩,⟨(R Z2081 u120 120),Z6713,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3339,(R Z7261 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R Z4952 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),Z5772,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2428 107),Z6806,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3572,(R (R Z7530 u28 28) u55 55),Z3572,Z3572⟩⟩,⟨⟨Z683,(R (R Z5107 u84 84) u93 93),Z683,Z683⟩,⟨(R u114 Z1750 114),(R Z6168 u55 55),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2657,Z6905,Z2657,Z2657⟩,⟨Z3801,(R Z7743 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4197 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R (R (R Z5336 u90 90) u93 93) u117 117),Z973,Z973⟩,⟨(R Z1950 u46 46),Z6512,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7107,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4488,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u46 46),Z6736,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3386,(R Z7322 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4995,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5956,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2488,Z6832,Z2488,Z2488⟩,⟨Z3632,(R Z7590 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),(R Z5150 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),Z6236,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2683 56),Z6957,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3859,Z7788,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5378 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6572,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3119 u122 122),(R Z7148 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6752,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3454,Z7437,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5057 u84 84) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 Z1653 96),Z6020,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u114 Z2587 114),Z6856,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3674,(R Z7623 u108 108),Z3674,Z3674⟩⟩,⟨⟨(R u12 Z765 12),(R Z5200 u90 90),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1829,Z6296,Z1829,Z1829⟩,⟨(R u62 Z2780 62),Z7011,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3881,(R Z7827 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5254 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,Z6384,Z1863,Z1863⟩,⟨(R u57 Z2933 57),(R Z7064 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5444,Z1106,Z1106⟩,⟨(R u56 Z2042 56),(R Z6660 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨Z386,Z4925,Z386,Z386⟩,⟨Z1374,Z5727,Z1374,Z1374⟩,⟨(R (R Z2320 u46 46) u61 61),Z6786,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5086 u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨Z2637,Z6890,Z2637,Z2637⟩,⟨Z3757,(R Z7728 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z5305,Z938,Z938⟩,⟨Z1919,Z6460,Z1919,Z1919⟩,⟨(R u121 Z2960 121),(R Z7091 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z293,(R Z4390 u93 93),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5486,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6717,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩,⟨⟨Z446,Z4958,Z446,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5819 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z6811,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3579,(R Z7548 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z700 u110 110),(R Z5127 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u114 Z1755 114),Z6184,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2661,Z6919,Z2661,Z2661⟩,⟨Z3809,(R (R Z7750 u28 28) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5356 u90 90),Z980,Z980⟩,⟨Z1956,Z6528,Z1956,Z1956⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7119,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4524,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5546 u93 93),Z1182,Z1182⟩,⟨Z2171,Z6740,Z2171,Z2171⟩,⟨Z3425,(R (R Z7358 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u107 Z535 107),Z5007,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1637 96),Z5972,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6838 u55 55),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5168 u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z6248,Z1814,Z1814⟩,⟨(R u114 Z2694 114),(R Z6978 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3863,(R Z7799 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4274 u90 90),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1072 u117 117),(R (R Z5393 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z6588 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7163 u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4704,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1296,Z5661,Z1296,Z1296⟩,⟨(R (R u107 Z2240 107) u108 108),Z6756,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3473,(R Z7448 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z602,(R Z5062 u84 84),Z602,Z602⟩,⟨(R u96 Z1657 96),Z6036,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u114 Z2596 114),(R Z6865 u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3690,(R Z7632 u55 55),Z3690,Z3690⟩⟩,⟨⟨(R u96 Z787 96),(R Z5208 u93 93),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1834,(R Z6312 u28 28),Z1834,Z1834⟩,⟨(R u62 Z2792 62),(R Z7036 u55 55),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3885,(R Z7842 u55 55),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4121 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,Z5261,Z859,Z859⟩,⟨(R Z1868 u108 108),Z6408,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2940 57),Z7071,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z259,Z4350,Z259,Z259⟩,⟨Z1114,Z5452,Z1114,Z1114⟩,⟨Z2052,(R Z6676 u108 108),Z2052,Z2052⟩,⟨Z3322,Z7243,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z404 1),(R Z4933 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R Z5734 u117 117),Z1384,Z1384⟩,⟨(R Z2342 u110 110),Z6794,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3547,Z7510,Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z5092 u84 84),Z657,Z657⟩,⟨(R Z1736 u50 50),Z6128,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2645,Z6894,Z2645,Z2645⟩,⟨Z3761,(R Z7734 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4174 u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5317 u90 90),Z958,Z958⟩,⟨(R Z1923 u117 117),Z6476,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7098,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z297,(R (R Z4406 u93 93) u117 117),Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5522 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6724,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R Z7288 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z459,(R Z4967 u93 93),Z459,Z459⟩,⟨(R u126 Z1546 126),(R Z5848 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,(R Z6817 u55 55),Z2461,Z2461⟩,⟨Z3594,(R Z7566 u55 55),Z3594,Z3594⟩⟩,⟨⟨(R Z704 u110 110),(R Z5133 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1760,Z6200,Z1760,Z1760⟩,⟨Z2665,Z6932,Z2665,Z2665⟩,⟨Z3828,(R Z7757 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4226,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5365 u90 90),Z989,Z989⟩,⟨Z1963,(R Z6544 u28 28),Z1963,Z1963⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7131 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4564,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u32 32),(R Z5561 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6744 u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3437,Z7398,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z548 12),(R Z5017 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1641 96),Z5988,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6842 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3651,Z7603,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R Z5176 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z6264,Z1821,Z1821⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6992 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3873,(R Z7812 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4288 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,(R Z5401 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6604,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),(R Z7172 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4906 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5670,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2255 12),Z6762,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z5068 u84 84),Z615,Z615⟩,⟨(R u1 Z1666 1),Z6052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2605 114),(R Z6874 u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3708,Z7641,Z3708,Z3708⟩⟩,⟨⟨Z799,Z5214,Z799,Z799⟩,⟨Z1838,Z6332,Z1838,Z1838⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7040,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4052 u84 84),(R Z7848 u55 55),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5227 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R (R Z2877 u117 117) u127 127),Z7046,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4306 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1086,(R Z5420 u93 93),Z1086,Z1086⟩,⟨(R u71 Z2021 71),(R Z6628 u55 55),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7198 u108 108),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4914 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5691,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2260 12),(R Z6775 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3506,(R Z7470 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z625,(R (R Z5076 u84 84) u90 90),Z625,Z625⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6883 u55 55),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3733,(R Z7691 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4128 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z5270,Z885,Z885⟩,⟨Z1879,Z6428,Z1879,Z1879⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7081 u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z284,(R Z4356 u117 117),Z284,Z284⟩,⟨Z1124,Z5462,Z1124,Z1124⟩,⟨Z2078,(R (R Z6700 u55 55) u108 108),Z2078,Z2078⟩,⟨Z3333,(R (R Z7253 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R Z4947 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5766,Z1391,Z1391⟩,⟨(R u63 Z2415 63),(R Z6802 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3568,(R Z7521 u55 55),Z3568,Z3568⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5103 u84 84) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u114 Z1744 114),Z6152,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2652,Z6899,Z2652,Z2652⟩,⟨Z3787,(R (R Z7740 u28 28) u55 55),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4192 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z5325 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z6500,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7103 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4472,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5534 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4977 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1574 u32 32),Z5926,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6827,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3611,(R Z7587 u55 55),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z714 7),(R Z5141 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u43 43),Z6224,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2674,Z6943,Z2674,Z2674⟩,⟨Z3839,(R Z7766 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,(R Z5374 u90 90),Z1034,Z1034⟩,⟨(R Z1975 u110 110),(R Z6564 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7143,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5570 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2232 107),Z6749,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3447,(R Z7422 u55 55),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z557 12),(R Z5038 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u96 Z1650 96),Z6008,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z6847 u28 28) u55 55),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R Z5196 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,Z6284,Z1826,Z1826⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R Z7000 u28 28) u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3878,Z7824,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4076,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,Z6368,Z1856,Z1856⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z7055,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4322,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5426 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z6644,Z2030,Z2030⟩,⟨(R u126 Z3302 126),(R Z7217 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4921 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5712,Z1370,Z1370⟩,⟨Z2310,(R Z6783 u28 28),Z2310,Z2310⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z647,(R (R Z5081 u84 84) u90 90),Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z6100 u55 55),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,Z6887,Z2633,Z2633⟩,⟨Z3739,(R Z7701 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4144 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5290,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,(R Z6448 u55 55),Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z7085 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,(R Z4376 u93 93),Z290,Z290⟩,⟨Z1128,Z5481,Z1128,Z1128⟩,⟨(R Z2082 u120 120),Z6714,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,Z7263,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z4954,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5779 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2432 107),Z6807,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3574,(R Z7535 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z684,(R (R Z5108 u84 84) u93 93),Z684,Z684⟩,⟨(R u114 Z1752 114),Z6172,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2658,Z6906,Z2658,Z2658⟩,⟨Z3803,(R (R Z7744 u28 28) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4200 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R (R Z5338 u90 90) u93 93),Z974,Z974⟩,⟨Z1951,Z6516,Z1951,Z1951⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7108 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4494,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5540 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u46 46),Z6737,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3388,(R Z7333 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z4998 u117 117),Z493,Z493⟩,⟨(R u96 Z1633 96),Z5960,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2489,Z6833,Z2489,Z2489⟩,⟨Z3633,(R Z7591 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),(R Z5152 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1799 107),Z6240,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2684 56),Z6959,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3860,(R Z7791 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5380 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z6576,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7154 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5653,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6753,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3456,Z7439,Z3456,Z3456⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5058 u84 84),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u96 Z1654 96),Z6024,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u114 Z2589 114),Z6858,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3675,(R Z7626 u55 55),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z769 12),(R Z5201 u90 90),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1830,Z6300,Z1830,Z1830⟩,⟨(R u62 Z2781 62),(R Z7012 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3882,(R Z7828 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5256,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u108 108),Z6392,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2935 57),(R Z7067 u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4340,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,Z5447,Z1107,Z1107⟩,⟨(R u56 Z2044 56),Z6664,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3318,(R Z7234 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨Z1375,(R Z5728 u117 117),Z1375,Z1375⟩,⟨Z2334,Z6788,Z2334,Z2334⟩,⟨Z3534,(R Z7500 u55 55),Z3534,Z3534⟩⟩,⟨⟨Z652,(R (R Z5088 u84 84) u93 93),Z652,Z652⟩,⟨Z1723,Z6116,Z1723,Z1723⟩,⟨Z2640,(R Z6891 u28 28),Z2640,Z2640⟩,⟨Z3758,(R (R Z7729 u55 55) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4162 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5308 u117 117),Z940,Z940⟩,⟨(R Z1920 u117 117),Z6464,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),Z7092,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4392 u93 93),Z294,Z294⟩,⟨(R u7 Z1137 7),Z5489,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6718,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R Z7274 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u12 Z452 12),Z4959,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5821,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z6813,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,(R Z7557 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z701 u110 110),(R Z5128 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1756,Z6188,Z1756,Z1756⟩,⟨Z2662,(R Z6922 u28 28),Z2662,Z2662⟩,⟨Z3823,(R Z7752 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4214,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5358 u90 90),Z982,Z982⟩,⟨Z1957,(R Z6529 u55 55),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R Z7124 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4540 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1189 56),(R (R Z5547 u93 93) u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6741,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3427,(R Z7360 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u107 Z538 107),(R Z5008 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 Z1638 96),Z5976,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6839 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3645,(R Z7595 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),(R Z5170 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z6252,Z1818,Z1818⟩,⟨(R u114 Z2695 114),Z6980,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3864,Z7800,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4276 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5395 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z6592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),(R Z7167 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4716 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5665,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2241 107),Z6757,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3488,(R (R Z7449 u28 28) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z606,(R Z5063 u84 84),Z606,Z606⟩,⟨(R u96 Z1658 96),Z6040,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u114 Z2598 114),Z6867,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3691,Z7638,Z3691,Z3691⟩⟩,⟨⟨Z788,Z5210,Z788,Z788⟩,⟨Z1835,Z6316,Z1835,Z1835⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7037,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨(R Z3903 u84 84),(R Z7843 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4122 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5263,Z864,Z864⟩,⟨(R Z1869 u108 108),(R Z6412 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2941 57),Z7073,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4352,Z267,Z267⟩,⟨Z1118,Z5454,Z1118,Z1118⟩,⟨Z2061,Z6680,Z2061,Z2061⟩,⟨Z3323,(R Z7244 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),Z4935,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1387,Z5736,Z1387,Z1387⟩,⟨(R Z2344 u110 110),Z6795,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3550,(R Z7512 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z663,(R Z5095 u84 84),Z663,Z663⟩,⟨(R Z1738 u50 50),(R Z6132 u28 28),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2646,Z6895,Z2646,Z2646⟩,⟨Z3762,(R Z7735 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4176 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5319 u90 90),Z961,Z961⟩,⟨Z1924,(R Z6480 u108 108),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7099,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z298,(R (R Z4408 u93 93) u117 117),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z5524 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6725,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,(R (R Z7289 u55 55) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z473,(R Z4968 u93 93),Z473,Z473⟩,⟨Z1553,(R Z5864 u117 117),Z1553,Z1553⟩,⟨Z2463,Z6818,Z2463,Z2463⟩,⟨Z3596,(R Z7568 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z705,(R (R Z5134 u84 84) u117 117),Z705,Z705⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨Z2666,Z6933,Z2666,Z2666⟩,⟨Z3829,(R (R Z7759 u28 28) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4228,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z992 u28 28),(R Z5366 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1966,(R Z6548 u28 28),Z1966,Z1966⟩,⟨Z3071,(R (R Z7133 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4576 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1210 96),(R (R Z5562 u93 93) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6745,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3441,Z7400,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z550 12),Z5019,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u96 Z1643 96),(R Z5992 u28 28),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2507,(R Z6843 u28 28),Z2507,Z2507⟩,⟨Z3653,Z7605,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5183 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6268,Z1822,Z1822⟩,⟨Z2729,(R Z6993 u28 28),Z2729,Z2729⟩,⟨Z3874,(R Z7813 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4294 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1077,(R (R Z5408 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6608,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),(R Z7178 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4907 u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5682,Z1341,Z1341⟩,⟨Z2256,(R Z6763 u55 55),Z2256,Z2256⟩,⟨Z3500,(R Z7457 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z618,(R (R Z5069 u84 84) u117 117),Z618,Z618⟩,⟨(R u1 Z1672 1),Z6056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6876,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3710,(R Z7646 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u96 Z800 96),Z5215,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1839,(R Z6336 u108 108),Z1839,Z1839⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7041,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4054,(R (R Z7851 u55 55) u108 108),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5228 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z6356,Z1850,Z1850⟩,⟨(R u56 Z2897 56),(R Z7049 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z194,(R Z4308 u90 90),Z194,Z194⟩,⟨Z1088,(R Z5421 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7203,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4916 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1366 u28 28),(R Z5703 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2261 12),Z6779,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3509,(R Z7484 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z629,(R (R Z5077 u84 84) u90 90),Z629,Z629⟩,⟨(R u65 Z1698 65),Z6084,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,⟨Z3735,(R (R Z7693 u28 28) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4132 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u50 50),(R Z5273 u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1885,Z6432,Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z7082,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,Z4362,Z287,Z287⟩,⟨Z1125,Z5466,Z1125,Z1125⟩,⟨(R Z2079 u120 120),(R Z6708 u55 55),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3335,(R Z7255 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4948 u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5769,Z1392,Z1392⟩,⟨(R u63 Z2417 63),Z6804,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3569,(R (R Z7527 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z679,(R (R Z5104 u84 84) u93 93),Z679,Z679⟩,⟨(R u114 Z1746 114),(R Z6156 u108 108),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2655,(R Z6900 u55 55),Z2655,Z2655⟩,⟨Z3789,(R Z7741 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5330 u90 90) u93 93),Z969,Z969⟩,⟨(R Z1945 u46 46),Z6504,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3020 57),Z7104,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4474,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5535 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6734,Z2140,Z2140⟩,⟨Z3384,(R Z7303 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4992,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 Z1584 96),Z5934,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2479 u64 64),(R Z6829 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5144 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z6228,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2675,Z6954,Z2675,Z2675⟩,⟨Z3854,(R (R Z7768 u28 28) u55 55),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z5375 u90 90),Z1038,Z1038⟩,⟨(R Z1976 u110 110),(R (R Z6565 u28 28) u55 55),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3115,Z7146,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2233 107),Z6750,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3451,Z7435,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z559 12),(R Z5047 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u96 Z1651 96),Z6012,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 Z2547 121),(R Z6852 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7614 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z754,(R Z5197 u90 90),Z754,Z754⟩,⟨Z1827,Z6288,Z1827,Z1827⟩,⟨Z2772,(R Z7005 u108 108),Z2772,Z2772⟩,⟨Z3879,Z7825,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4080,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z6376,Z1857,Z1857⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z7058 u28 28),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4324,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5427 u93 93) u117 117),Z1103,Z1103⟩,⟨Z2031,(R Z6652 u55 55),Z2031,Z2031⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7223 u108 108),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4922,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R Z5713 u117 117),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z6784,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,Z7496,Z3522,Z3522⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5083 u84 84) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1704 65),Z6104,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u55 55),Z6888,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3754,Z7703,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4148 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5294 u117 117),Z922,Z922⟩,⟨Z1899,Z6452,Z1899,Z1899⟩,⟨(R u121 Z2958 121),Z7086,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z291,(R Z4380 u93 93),Z291,Z291⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩,⟨⟨Z436,Z4955,Z436,Z436⟩,⟨Z1461,Z5781,Z1461,Z1461⟩,⟨(R u107 Z2434 107),(R Z6808 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3575,Z7537,Z3575,Z3575⟩⟩,⟨⟨Z689,(R (R (R Z5111 u84 84) u93 93) u117 117),Z689,Z689⟩,⟨Z1753,Z6176,Z1753,Z1753⟩,⟨Z2659,(R Z6913 u108 108),Z2659,Z2659⟩,⟨Z3805,(R Z7746 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5352 u90 90),Z976,Z976⟩,⟨Z1953,(R Z6520 u108 108),Z1953,Z1953⟩,⟨(R u57 Z3033 57),(R Z7117 u55 55),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4506,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5543 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u46 46),(R Z6738 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3390,(R Z7356 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z499 12),Z5000,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 Z1634 96),Z5964,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2490,(R Z6835 u108 108),Z2490,Z2490⟩,⟨Z3635,(R Z7592 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5153 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),Z6244,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2685 56),(R Z6961 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3861,(R Z7792 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1050,(R Z5390 u90 90),Z1050,Z1050⟩,⟨(R u7 Z1986 7),Z6580,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7158,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5658,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6754 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3470,(R Z7440 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5059 u84 84) u93 93),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u96 Z1655 96),(R Z6028 u55 55),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u114 Z2590 114),(R Z6859 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3677,(R Z7628 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5204 u90 90) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1831,Z6304,Z1831,Z1831⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7032 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3883,(R Z7832 u55 55),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u108 108),(R Z6400 u55 55),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2937 57),Z7068,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5449,Z1108,Z1108⟩,⟨(R u56 Z2047 56),Z6668,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3319,Z7240,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z5730,Z1376,Z1376⟩,⟨Z2336,(R Z6789 u108 108),Z2336,Z2336⟩,⟨Z3545,Z7507,Z3545,Z3545⟩⟩,⟨⟨Z653,(R Z5090 u84 84),Z653,Z653⟩,⟨Z1734,Z6120,Z1734,Z1734⟩,⟨Z2642,Z6892,Z2642,Z2642⟩,⟨Z3759,(R Z7732 u55 55),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4164 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R Z5315 u90 90),Z942,Z942⟩,⟨(R Z1921 u117 117),Z6468,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),Z7096,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z295,(R Z4396 u93 93),Z295,Z295⟩,⟨(R u7 Z1141 7),(R Z5490 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7283 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z453 12),Z4961,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5833 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2454,(R Z6814 u108 108),Z2454,Z2454⟩,⟨Z3591,(R Z7562 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z702 u110 110),(R Z5130 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u114 Z1757 114),Z6192,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2663,Z6923,Z2663,Z2663⟩,⟨Z3826,(R (R Z7753 u28 28) u55 55),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R (R Z5359 u90 90) u117 117),Z983,Z983⟩,⟨Z1960,(R Z6532 u55 55),Z1960,Z1960⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7127 u55 55),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1194,(R Z5549 u93 93),Z1194,Z1194⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6742,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3428,(R Z7366 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z540 u76 76),Z5014,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1639 96),Z5980,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6840 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3647,(R (R Z7596 u28 28) u55 55),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z739 71),(R Z5173 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R Z6256 u28 28),Z1819,Z1819⟩,⟨Z2700,(R Z6988 u108 108),Z2700,Z2700⟩,⟨Z3866,(R Z7804 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4284 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5398 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z6596,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),(R Z7168 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4904 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5667,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,Z6759,Z2253,Z2253⟩,⟨Z3489,(R Z7451 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z609,(R Z5065 u84 84),Z609,Z609⟩,⟨Z1659,Z6044,Z1659,Z1659⟩,⟨(R u114 Z2599 114),(R Z6868 u55 55),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3696,(R Z7639 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u96 Z794 96),Z5211,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1836,Z6324,Z1836,Z1836⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7038,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3907,(R Z7844 u108 108),Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,(R Z5264 u117 117),Z866,Z866⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z7078 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,(R Z4353 u117 117),Z268,Z268⟩,⟨Z1119,Z5456,Z1119,Z1119⟩,⟨Z2067,Z6681,Z2067,Z2067⟩,⟨Z3325,(R Z7248 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),(R Z4937 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5748 u117 117),Z1388,Z1388⟩,⟨(R Z2346 u110 110),(R Z6796 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3563,Z7517,Z3563,Z3563⟩⟩,⟨⟨(R Z674 u46 46),(R Z5097 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1740,Z6136,Z1740,Z1740⟩,⟨Z2647,Z6896,Z2647,Z2647⟩,⟨Z3763,(R Z7736 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5320 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,Z6484,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7100,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4414 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5525 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6727 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,Z7293,Z3376,Z3376⟩⟩,⟨⟨Z484,(R Z4971 u93 93),Z484,Z484⟩,⟨(R u63 Z1566 63),Z5874,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2472,(R Z6819 u28 28),Z2472,Z2472⟩,⟨Z3608,(R Z7578 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z707 7),(R Z5136 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z6212,Z1771,Z1771⟩,⟨(R u56 Z2671 56),Z6935,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3830,(R Z7760 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,Z4234,Z88,Z88⟩,⟨(R Z996 u28 28),(R Z5368 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1971 u110 110),(R Z6549 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3092 u64 64),(R Z7135 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1222 96),(R Z5564 u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2226 107),Z6746,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3443,(R Z7407 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z551 12),(R Z5032 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u96 Z1644 96),Z5996,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 Z2518 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,Z7607,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5188 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6272,Z1823,Z1823⟩,⟨Z2738,(R Z6995 u28 28),Z2738,Z2738⟩,⟨Z3875,(R Z7817 u55 55),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4296 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R Z5410 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6612,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),(R Z7184 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4909 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5685,Z1358,Z1358⟩,⟨(R u12 Z2257 12),Z6764,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3501,Z7458,Z3501,Z3501⟩⟩,⟨⟨Z620,(R Z5071 u84 84),Z620,Z620⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6877 u55 55),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3712,(R Z7663 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R Z806 u76 76),(R Z5218 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1844,Z6340,Z1844,Z1844⟩,⟨(R (R Z2874 u117 117) u120 120),Z7042,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4068 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5231 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z6360,Z1851,Z1851⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R Z7052 u55 55),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R Z5423 u93 93),Z1095,Z1095⟩,⟨(R u71 Z2023 71),Z6636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7204,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4917 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,Z5709,Z1368,Z1368⟩,⟨(R u12 Z2262 12),Z6780,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3512,(R Z7488 u55 55),Z3512,Z3512⟩⟩,⟨⟨Z632,(R (R Z5078 u84 84) u90 90),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z6088 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3737,(R Z7695 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4136 u84 84) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z897 114),Z5275,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1888,(R Z6436 u108 108),Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z7083,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,Z4364,Z288,Z288⟩,⟨Z1126,Z5468,Z1126,Z1126⟩,⟨(R Z2080 u120 120),(R Z6712 u55 55),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3337,(R (R Z7256 u28 28) u55 55),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R Z4950 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5770 u117 117),Z1393,Z1393⟩,⟨(R Z2423 u43 43),(R Z6805 u55 55),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R Z7529 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z680,(R (R Z5105 u84 84) u93 93),Z680,Z680⟩,⟨Z1749,Z6160,Z1749,Z1749⟩,⟨Z2656,Z6903,Z2656,Z2656⟩,⟨Z3792,(R Z7742 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5333 u90 90) u93 93),Z971,Z971⟩,⟨(R Z1948 u46 46),Z6508,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3022 57),(R Z7106 u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4486,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5537 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6735,Z2151,Z2151⟩,⟨Z3385,Z7304,Z3385,Z3385⟩⟩,⟨⟨(R Z491 u90 90),Z4994,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 Z1585 96),(R Z5950 u55 55),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6830,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,(R Z7589 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R Z5146 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z6232 u55 55),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2676,(R Z6955 u108 108),Z2676,Z2676⟩,⟨Z3858,(R Z7787 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5377 u90 90),Z1044,Z1044⟩,⟨Z1977,(R (R Z6568 u28 28) u55 55),Z1977,Z1977⟩,⟨(R (R Z3118 u108 108) u122 122),Z7147,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z334,(R Z4658 u117 117),Z334,Z334⟩,⟨(R u57 Z1245 57),(R Z5579 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2234 107),Z6751,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3452,Z7436,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z561 12),(R Z5052 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1652 96),(R Z6016 u108 108),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 Z2548 121),Z6854,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z7622 u55 55),Z3672,Z3672⟩⟩,⟨⟨Z758,(R Z5198 u90 90),Z758,Z758⟩,⟨Z1828,(R Z6292 u55 55),Z1828,Z1828⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7007,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3880,(R Z7826 u55 55),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z6380,Z1860,Z1860⟩,⟨(R (R u56 Z2904 56) u64 64),Z7059,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4328,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5443,Z1105,Z1105⟩,⟨Z2041,Z6656,Z2041,Z2041⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7226 u55 55),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4923 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z5715,Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6785,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R Z7497 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1706,Z6108,Z1706,Z1706⟩,⟨(R Z2635 u55 55),Z6889,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3756,(R Z7708 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5296,Z926,Z926⟩,⟨Z1902,(R Z6456 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2959 121),Z7090,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R Z4384 u93 93),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5484 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7268 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z440,Z4956,Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5784 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),Z6810,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3577,Z7547,Z3577,Z3577⟩⟩,⟨⟨Z690,(R (R Z5113 u84 84) u93 93),Z690,Z690⟩,⟨(R u114 Z1754 114),Z6180,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2660,Z6918,Z2660,Z2660⟩,⟨Z3806,(R Z7749 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4208,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R Z5353 u90 90),Z977,Z977⟩,⟨Z1954,Z6524,Z1954,Z1954⟩,⟨(R u121 Z3046 121),(R Z7118 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4508,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,(R Z5544 u93 93),Z1177,Z1177⟩,⟨(R Z2162 u46 46),Z6739,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z519 u43 43),Z5005,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1635 96),Z5968,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2500,Z6837,Z2500,Z2500⟩,⟨Z3642,(R (R Z7593 u28 28) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),(R Z5155 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1808 107),Z6245,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2686,(R Z6972 u28 28),Z2686,Z2686⟩,⟨Z3862,Z7798,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R Z4272 u90 90),Z141,Z141⟩,⟨(R Z1070 u93 93),(R Z5392 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z6584,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7162 u55 55),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5659 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6755,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3472,(R Z7447 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z599,(R Z5061 u84 84),Z599,Z599⟩,⟨(R u96 Z1656 96),Z6032,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u114 Z2592 114),Z6864,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3689,(R (R Z7629 u55 55) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z782 u32 32),(R Z5206 u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1833,Z6308,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7033 u55 55) u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3884,(R Z7838 u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1867,Z6404,Z1867,Z1867⟩,⟨(R u57 Z2939 57),Z7069,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,Z4344,Z247,Z247⟩,⟨Z1112,(R Z5450 u117 117),Z1112,Z1112⟩,⟨(R u56 Z2050 56),(R Z6672 u55 55),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5733,Z1381,Z1381⟩,⟨Z2339,Z6793,Z2339,Z2339⟩,⟨Z3546,(R Z7508 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z654,(R Z5091 u84 84),Z654,Z654⟩,⟨(R Z1735 u50 50),Z6124,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2644,Z6893,Z2644,Z2644⟩,⟨Z3760,(R Z7733 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4172 u84 84),Z35,Z35⟩,⟨Z943,(R Z5316 u90 90),Z943,Z943⟩,⟨(R Z1922 u117 117),Z6472,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R Z4404 u93 93),Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5504 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R Z7287 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),(R Z4962 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5845,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2459,Z6816,Z2459,Z2459⟩,⟨Z3593,(R (R Z7563 u55 55) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R Z703 u110 110),(R Z5131 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u114 Z1758 114),(R Z6196 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2664,(R Z6928 u108 108),Z2664,Z2664⟩,⟨Z3827,(R Z7754 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4224,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z5361 u90 90),Z986,Z986⟩,⟨Z1962,(R Z6536 u28 28),Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z7128 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1195 56),(R Z5559 u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6743,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3434,(R Z7393 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z547 12),Z5016,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 Z1640 96),Z5984,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2504 u110 110),(R Z6841 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3649,(R Z7601 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5174 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,Z6260,Z1820,Z1820⟩,⟨(R u114 Z2706 114),Z6990,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3868,(R Z7808 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,(R Z4286 u90 90),Z164,Z164⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5399 u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z6600 u55 55),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3199 126),(R (R Z7169 u55 55) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4905 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),(R Z5668 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2254,(R Z6760 u108 108),Z2254,Z2254⟩,⟨Z3491,(R (R Z7452 u28 28) u55 55),Z3491,Z3491⟩⟩,⟨⟨Z612,(R Z5066 u84 84),Z612,Z612⟩,⟨(R u1 Z1663 1),Z6048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2602 114),(R Z6870 u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3707,Z7640,Z3707,Z3707⟩⟩,⟨⟨(R u96 Z798 96),Z5212,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1837,Z6328,Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z7039,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3918 u93 93),(R (R Z7845 u55 55) u108 108),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z5266,Z875,Z875⟩,⟨Z1874,Z6420,Z1874,Z1874⟩,⟨(R u57 Z2946 57),Z7079,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R Z4354 u117 117),Z269,Z269⟩,⟨Z1121,Z5457,Z1121,Z1121⟩,⟨Z2071,(R Z6688 u55 55),Z2071,Z2071⟩,⟨Z3326,(R Z7251 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R Z4940 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5763,Z1389,Z1389⟩,⟨Z2401,Z6799,Z2401,Z2401⟩,⟨Z3564,(R Z7518 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5098 u84 84) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1741 114),Z6144,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2649,(R Z6897 u108 108),Z2649,Z2649⟩,⟨Z3784,(R (R Z7737 u28 28) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5322 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z6488,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7101,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4416 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1163 71),(R Z5527 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6731,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7294,Z3378,Z3378⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4972 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1568 63),Z5910,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6822,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3609,(R Z7584 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),(R Z5138 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),Z6216,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2672 56),Z6937,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3833,(R Z7761 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4238 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5369 u90 90) u117 117),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R (R Z6556 u28 28) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7136 u28 28) u55 55),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4584,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5567 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),(R Z6747 u55 55),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3445,Z7412,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z553 12),Z5034,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 Z1646 96),Z6000,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6845 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3658,(R Z7608 u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z748 71),(R Z5193 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z6276,Z1824,Z1824⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6996 u28 28),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3876,(R Z7822 u55 55),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4298 u90 90) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R (R Z5413 u90 90) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6616 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7192 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4910 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),Z5688,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2258 12),Z6768,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3503,Z7461,Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z5073 u84 84) u90 90),Z621,Z621⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6879 u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3713,(R Z7683 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z811,(R Z5223 u93 93),Z811,Z811⟩,⟨Z1845,Z6344,Z1845,Z1845⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7043 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4058 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35486 ok35486)
