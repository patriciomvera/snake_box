import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22496 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 126457259802696) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1432179870104240182) (lf 105558888316992) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1908841) (lf 101166210940966) (lf 1908841) (lf 1908841)) (lf 1008889888743620632)) (node (node (lf 12013707411) (lf 1144008871808253996) (lf 12013707411) (lf 12013707411)) (node (lf 927851487757353094) (lf 9371972922318135263308) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056419) (lf 114361021677590) (lf 2056419) (lf 2056419)) (lf 9328836662)) (node (node (lf 990895282651824268) (lf 112155823800372) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 123709085573325) (lf 1117018059967381604) (lf 123709085573325) (lf 123709085573325)) (lf 8523604031) (lf 83568655499288)) (node (node (lf 103915460010125) (lf 1035940071326974006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826911) (lf 1103509463061299236) (lf 1826911) (lf 1826911)) (lf 3211591) (lf 11543150636))) (node (node (node (lf 7158066364012550996100) (lf 15301640276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581121) (lf 1008911876761583680) (lf 1581121) (lf 1581121)) (node (lf 136355080077512) (lf 114362497957958) (lf 136355080077512) (lf 136355080077512)) (lf 1138742)) (node (node (lf 85772108734610) (lf 94563772039212) (lf 85772108734610) (lf 85772108734610)) (node (lf 128106595131529) (lf 1144034160575987796) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147479) (lf 999903582692819006) (lf 8121147479) (lf 8121147479)) (lf 109960223342664)) (node (node (lf 12013838499) (lf 125351037157428) (lf 12013838499) (lf 12013838499)) (node (lf 5704933397) (lf 134701181370404) (lf 5704933397) (lf 5704933397)) (lf 1157564758855778496) (lf 94568469331996)) (node (node (lf 105564995961004) (lf 1008926169741606966) (lf 105564995961004) (lf 105564995961004)) (node (lf 1144037465621381278) (lf 1130525563669954602) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473755) (lf 12482723892))) (node (node (node (lf 110511187370117) (lf 136354072559706) (lf 110511187370117) (lf 110511187370117)) (node (lf 15235326147) (lf 1144024264971288648) (lf 15235326147) (lf 15235326147)) (node (lf 7315497005) (lf 909808497985142804) (lf 7315497005) (lf 7315497005)) (lf 15436144742)) (node (node (lf 204821) (lf 9371927868729675431980) (lf 204821) (lf 204821)) (node (lf 981896882577490058) (lf 1117012562409111638) (lf 981896882577490058) (lf 981896882577490058)) (lf 1153058410315284712) (lf 139647305891926)) (node (node (lf 125355399856260) (lf 1117018059967332404) (lf 125355399856260) (lf 125355399856260)) (node (lf 8120885321) (lf 134705744773224) (lf 8120885321) (lf 8120885321)) (lf 3195173) (lf 85767544553500)) (node (node (lf 11437512784544503578646) (lf 1144050653250650166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181459491) (lf 134705745166440) (lf 7181459491) (lf 7181459491)) (lf 3359091) (lf 13690830902))) (node (node (node (lf 1302667) (lf 139654620758136) (lf 1302667) (lf 1302667)) (node (lf 125907840344261) (lf 1144024264971468872) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007715) (lf 104465953816638) (lf 1007715) (lf 1007715)) (lf 109960223064116)) (node (node (lf 120407194837147) (lf 7113982004) (lf 120407194837147) (lf 120407194837147)) (node (lf 130306155323533) (lf 1026940568922259546) (lf 130306155323533) (lf 130306155323533)) (lf 2056429) (lf 1144050654123114616)) (node (node (lf 102816082649251) (lf 900825483422728246) (lf 102816082649251) (lf 102816082649251)) (node (lf 12765696389844703002650) (lf 1130531059751780372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359031) (lf 1035913683047972892)) (node (node (lf 9224227824150620029098) (lf 1008908577555529786) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229092) (lf 1130525565817438282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506557) (lf 136351925076026)))) (node (node (node (node (lf 1335429) (lf 13690896460) (lf 1335429) (lf 1335429)) (node (lf 106115691405471) (lf 1116998268757901376) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032805) (lf 107763951796292) (lf 8121032805) (lf 8121032805)) (lf 774704907143184412)) (node (node (lf 14161207443) (lf 9150449846254446313516) (lf 14161207443) (lf 14161207443)) (node (lf 1035941177349128326) (lf 1144026463994724428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 101166882258980) (lf 1859763) (lf 1859763)) (lf 123154631229494)) (node (node (lf 12819095703) (lf 1117004865827602484) (lf 12819095703) (lf 12819095703)) (node (lf 123159329751244) (lf 1144040757645885542) (lf 123159329751244) (lf 123159329751244)) (lf 141304358756543) (lf 83568655515672)) (node (node (lf 8707655931444491223180) (lf 5772050486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 69825364451415) (lf 1130512369261789222) (lf 69825364451415) (lf 69825364451415)) (lf 3342663) (lf 109962706092076))) (node (node (node (lf 11074084997) (lf 17046683732) (lf 11074084997) (lf 11074084997)) (node (lf 106115557171377) (lf 9371972915721065496640) (lf 106115557171377) (lf 106115557171377)) (node (lf 58830516477995) (lf 122059750441054) (lf 58830516477995) (lf 58830516477995)) (lf 13422878792)) (node (node (lf 47832447000599) (lf 94565114216492) (lf 47832447000599) (lf 47832447000599)) (node (lf 1044945627757707400) (lf 1144037459110920276) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523800631) (lf 891820490707484740) (lf 8523800631) (lf 8523800631)) (lf 1008918476045942860)) (node (node (lf 12013887651) (lf 139646433148980) (lf 12013887651) (lf 12013887651)) (node (lf 6376054855) (lf 16845766792) (lf 6376054855) (lf 6376054855)) (lf 3326211) (lf 10469670940)) (node (node (lf 3691421747) (lf 1117012562409111606) (lf 3691421747) (lf 3691421747)) (node (lf 123710025212113) (lf 138001461411902) (lf 123710025212113) (lf 123710025212113)) (lf 3375461) (lf 688180))) (node (node (node (lf 109961364447366) (lf 15033253984) (lf 109961364447366) (lf 109961364447366)) (node (lf 14161633475) (lf 1117002666804428872) (lf 14161633475) (lf 14161633475)) (node (lf 130307430383788) (lf 693636815382593558) (lf 130307430383788) (lf 130307430383788)) (lf 16644137080)) (node (node (lf 101715094446217) (lf 9371954890327439704108) (lf 101715094446217) (lf 101715094446217)) (node (lf 182526178598986) (lf 1117015860944044118) (lf 182526178598986) (lf 182526178598986)) (lf 1153058410180968632) (lf 1117012563684425818)) (node (node (lf 161635054706722) (lf 1144050653250650164) (lf 161635054706722) (lf 161635054706722)) (node (lf 8120967253) (lf 137999045197850) (lf 8120967253) (lf 8120967253)) (lf 3309863) (lf 1144000075715231772)) (node (node (lf 136352328261784) (lf 8043645209526441345082) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (lf 3408249) (lf 15033172022))) (node (node (node (lf 1433735) (lf 94563771777068) (lf 1433735) (lf 1433735)) (node (lf 1026932878649893058) (lf 1117004865827668044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 811059) (lf 5682272796012252938260) (lf 811059) (lf 811059)) (lf 9328836660)) (node (node (lf 8043492070650799079562) (lf 105558753935412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8707800064226900869260) (lf 1117012562409242714) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2105581) (lf 702645111867277336)) (node (node (lf 1417261) (lf 1026926274868150326) (lf 1417261) (lf 1417261)) (node (lf 120410684874907) (lf 1130514567211335702) (lf 120410684874907) (lf 120410684874907)) (lf 3522875) (lf 1008892084881113116)) (node (node (lf 9224227823600260169882) (lf 8412697184591615311930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 81373256810516) (lf 1892455) (lf 1892455)) (lf 3408255) (lf 119859653066816)))) (node (node (node (node (lf 1335431) (lf 125358016593996) (lf 1335431) (lf 1335431)) (node (lf 140200551866543) (lf 1026926274868330560) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835916005) (lf 107764488667204) (lf 136904835916005) (lf 136904835916005)) (lf 1035913685531148316)) (node (node (lf 1220629) (lf 900814490588217388) (lf 1220629) (lf 1220629)) (node (lf 7047028805) (lf 125351037157460) (lf 7047028805) (lf 7047028805)) (node (lf 958565) (lf 936857585150640164) (lf 958565) (lf 958565)) (lf 136348770959414)) (node (node (lf 6510092317) (lf 123151745450036) (lf 6510092317) (lf 6510092317)) (node (lf 5839167571) (lf 16845766773) (lf 5839167571) (lf 5839167571)) (lf 1153061709118423230) (lf 1026904284635758616)) (node (node (lf 11879702699) (lf 7114227766) (lf 11879702699) (lf 11879702699)) (node (lf 140202833862863) (lf 1103509463195516966) (lf 140202833862863) (lf 140202833862863)) (lf 3490125) (lf 119858310889516))) (node (node (node (lf 13221601413) (lf 15435874390) (lf 13221601413) (lf 13221601413)) (node (lf 1153027620231151792) (lf 9372062987713613070400) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315742821) (lf 738671712144752660) (lf 7315742821) (lf 7315742821)) (lf 1106004)) (node (node (lf 1252047979033059346) (lf 1008900880974135340) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 58829979623499) (lf 126450951569492) (lf 58829979623499) (lf 58829979623499)) (lf 17114800375) (lf 123154362794068)) (node (node (lf 29140078338083) (lf 119853881704500) (lf 29140078338083) (lf 29140078338083)) (node (lf 52232641372183) (lf 134703328854084) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 125354795368476)) (node (node (lf 12550824083) (lf 1117015860944044086) (lf 12550824083) (lf 12550824083)) (node (lf 1153045214564942032) (lf 13960085621) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506533) (lf 15301640244))) (node (node (node (lf 1663115) (lf 15301689444) (lf 1663115) (lf 1663115)) (node (lf 46734412161093) (lf 9150593976835685220424) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523702375) (lf 855768600991481882) (lf 8523702375) (lf 8523702375)) (lf 900814492534374444)) (node (node (lf 101165338640520) (lf 1116987273641803820) (lf 101165338640520) (lf 101165338640520)) (node (lf 130306155323595) (lf 126450951569494) (lf 130306155323595) (lf 130306155323595)) (lf 1007707) (lf 123154631311456)) (node (node (lf 126455515504774) (lf 102260219002934) (lf 126455515504774) (lf 126455515504774)) (node (lf 8120868889) (lf 138001461116990) (lf 8120868889) (lf 8120868889)) (lf 3457325) (lf 8412580074508629049372)) (node (node (lf 34638576050203) (lf 8043699252721969889338) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076773038304280644) (lf 1130531062973005892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539321) (lf 16643981366))) (node (node (node (lf 1695919) (lf 1116987273641361452) (lf 1695919) (lf 1695919)) (node (lf 1026932878649892996) (lf 1117004865827684428) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056437) (lf 828752501322055700) (lf 2056437) (lf 2056437)) (lf 126452897726516)) (node (node (lf 1286173) (lf 1116998268757737524) (lf 1286173) (lf 1286173)) (node (lf 14027448523) (lf 9150612004428334268512) (lf 14027448523) (lf 14027448523)) (lf 2007261) (lf 10201251864)) (node (node (lf 164933992292388) (lf 918844280247222326) (lf 164933992292388) (lf 164933992292388)) (node (lf 9224362949183415074970) (lf 1130496975293464602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375425) (lf 1144000075715493916)) (node (node (lf 12953559213) (lf 9371981919621785370682) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 675621317093015572) (lf 57731273252903) (lf 57731273252903)) (lf 10201686040) (lf 12885770304)))) (node (node (node (node (lf 1597579) (lf 139651667968076) (lf 1597579) (lf 1597579)) (node (lf 1144019871287689374) (lf 8412697187890150195264) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136355080093924) (lf 909834885995774020) (lf 136355080093924) (lf 136355080093924)) (lf 11543863340)) (node (node (lf 46732801155093) (lf 8412634126500250615852) (lf 46732801155093) (lf 46732801155093)) (node (lf 114912455614601) (lf 1008926169741606996) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007269) (lf 104465954111550) (lf 2007269) (lf 2007269)) (lf 102263910383674)) (node (node (lf 2885984291) (lf 136347495596084) (lf 2885984291) (lf 2885984291)) (node (lf 6107586579) (lf 134700241846294) (lf 6107586579) (lf 6107586579)) (lf 17249067201) (lf 1026904284635775000)) (node (node (lf 12819226795) (lf 125351037157430) (lf 12819226795) (lf 12819226795)) (node (lf 1144037465621479630) (lf 1130507971483648042) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539285) (lf 11543593004))) (node (node (node (lf 1122439) (lf 123159932829786) (lf 1122439) (lf 1122439)) (node (lf 5033746499) (lf 1008916274136907848) (lf 5033746499) (lf 5033746499)) (node (lf 893005) (lf 101165003014164) (lf 893005) (lf 893005)) (lf 15033491552)) (node (node (lf 86871553228934) (lf 8265123224305089069100) (lf 86871553228934) (lf 86871553228934)) (node (lf 120410282221763) (lf 1144050653250650196) (lf 120410282221763) (lf 120410282221763)) (lf 2039929) (lf 119856096297046)) (node (node (lf 125905692565667) (lf 123152416636980) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167513) (lf 138002266390602) (lf 5839167513) (lf 5839167513)) (lf 3195163) (lf 1026906483658752028)) (node (node (lf 11363716796102272647188) (lf 126450951569462) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913040483) (lf 138003608895582) (lf 6913040483) (lf 6913040483)) (lf 3342703) (lf 17046683700))) (node (node (node (lf 774704907278172292) (lf 136354877866086) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97926681115941660810297348) (lf 1035937872572366920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 958547) (lf 114359545200666) (lf 958547) (lf 958547)) (lf 1035922481624170540)) (node (node (lf 1270046982634954770) (lf 109955995058228) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 130305886871693) (lf 8412724223781565628506) (lf 130305886871693) (lf 130305886871693)) (lf 2056379) (lf 1117019160754192486)) (node (node (lf 1342130966025822242) (lf 1035930175722176566) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1794139) (lf 134701986775060) (lf 1794139) (lf 1794139)) (lf 3424565) (lf 9150503880653881835548)) (node (node (lf 105015911276715) (lf 102261695610938) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108474425509) (lf 1103509465343000646) (lf 128108474425509) (lf 128108474425509)) (lf 3391869) (lf 12482953274))) (node (node (node (lf 1812111379) (lf 94563771793452) (lf 1812111379) (lf 1812111379)) (node (lf 1468229559387750471) (lf 1008918473831350348) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2056439) (lf 114361558532116) (lf 2056439) (lf 2056439)) (lf 139647305891892)) (node (node (lf 990878240020267148) (lf 981894675969933364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14966972619) (lf 1117015860944126048) (lf 14966972619) (lf 14966972619)) (lf 1810621) (lf 10201415704)) (node (node (lf 95119232770189) (lf 1144024264971190326) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832853149) (lf 1103509462390210586) (lf 14832853149) (lf 14832853149)) (lf 3522881) (lf 1035913683316555804)) (node (node (lf 35738356244535) (lf 900825485704495168) (lf 35738356244535) (lf 35738356244535)) (node (lf 1044962122311188646) (lf 882787999464062998) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 83572212531224) (lf 13422461000))))) (node (node (node (node (node (lf 1106053) (lf 13422641224) (lf 1106053) (lf 1106053)) (node (lf 1432213955031851062) (lf 1008911876090396736) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 7047274597) (lf 891803994811842598) (lf 7047274597) (lf 7047274597)) (lf 1116976279532273688)) (node (node (lf 14161191059) (lf 864785692092792876) (lf 14161191059) (lf 14161191059)) (node (lf 8486430125394151096454) (lf 1035940071595622476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056403) (lf 8560172038198548529174) (lf 2056403) (lf 2056403)) (lf 119855827861558)) (node (node (lf 10671579287) (lf 1008918473160097844) (lf 10671579287) (lf 10671579287)) (node (lf 123709085573321) (lf 1144039658134257764) (lf 123709085573321) (lf 123709085573321)) (lf 14093884496544902398014) (lf 1026904284635496472)) (node (node (lf 130303739076749) (lf 112157300195382) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332690034775) (lf 1130496976098770982) (lf 53332690034775) (lf 53332690034775)) (lf 3227975) (lf 11543167020))) (node (node (node (lf 2483200005) (lf 15435874388) (lf 2483200005) (lf 2483200005)) (node (lf 21475369022) (lf 9150593972437638709312) (lf 21475369022) (lf 21475369022)) (node (lf 7315742795) (lf 999907978054975558) (lf 7315742795) (lf 7315742795)) (lf 12483387450)) (node (node (lf 83572884127876) (lf 981879282807242796) (lf 83572884127876) (lf 83572884127876)) (node (lf 128107132035209) (lf 1026943867054456916) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147447) (lf 114362498285638) (lf 8121147447) (lf 8121147447)) (lf 109960491778120)) (node (node (lf 15235063971) (lf 126450683002932) (lf 15235063971) (lf 15235063971)) (node (lf 46734814781461) (lf 137999850471462) (lf 46734814781461) (lf 46734814781461)) (lf 3162371) (lf 10469408796)) (node (node (lf 12886352046) (lf 1026940568519524406) (lf 12886352046) (lf 12886352046)) (node (lf 1144036915530023070) (lf 1103509463463952426) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490139) (lf 12885426228))) (node (node (node (lf 83572078723204) (lf 139652607492186) (lf 83572078723204) (lf 83572078723204)) (node (lf 13624729795) (lf 981894675970048072) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 114359142547476) (lf 15906676941) (lf 15906676941)) (lf 15436177510)) (node (node (lf 84122774184073) (lf 8486511174787770613804) (lf 84122774184073) (lf 84122774184073)) (node (lf 981897982089117834) (lf 1144034160575987798) (lf 981897982089117834) (lf 981897982089117834)) (lf 9445854497302812360888) (lf 1008926172358901850)) (node (node (lf 125355869642884) (lf 1144039658134208564) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839069209) (lf 134700107661332) (lf 5839069209) (lf 5839069209)) (lf 3211559) (lf 85767678771228)) (node (node (lf 136902151184537) (lf 7379562422871689527354) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504023779) (lf 1130512370872401982) (lf 15504023779) (lf 15504023779)) (lf 3391859) (lf 688182))) (node (node (node (lf 1433739) (lf 900814488306352172) (lf 1433739) (lf 1433739)) (node (lf 112713432342661) (lf 1008918473160163404) (lf 112713432342661) (lf 112713432342661)) (node (lf 1007699) (lf 13960151180) (lf 1007699) (lf 1007699)) (lf 112159514787892)) (node (node (lf 102814874558611) (lf 136347495350324) (lf 102814874558611) (lf 102814874558611)) (node (lf 130305886822541) (lf 9371972930014716657754) (lf 130305886822541) (lf 130305886822541)) (lf 2056413) (lf 7526974227183351070744)) (node (node (lf 783720904639398026) (lf 105558753935414) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12765696389844702937114) (lf 1130496975025029142) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3408183) (lf 85769021194268)) (node (node (lf 9224227824150620029082) (lf 1116994970223034426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003056068993060733092) (lf 138003609157726) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539325) (lf 112163071557696)))) (node (node (node (node (lf 1597573) (lf 13690912844) (lf 1597573) (lf 1597573)) (node (lf 140200686117051) (lf 1144019866924777536) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258185) (lf 108863463424070) (lf 7047258185) (lf 7047258185)) (lf 85771235524636)) (node (node (lf 12013756563) (lf 7527172396562072010796) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 882802294994272292) (lf 1728691) (lf 1728691)) (lf 126453166161974)) (node (node (lf 14966579351) (lf 1144026463994478644) (lf 14966579351) (lf 14966579351)) (node (lf 123159329751240) (lf 9372063008604333998182) (lf 123159329751240) (lf 123159329751240)) (lf 1153061709118619870) (lf 8265042148516679974936)) (node (node (lf 8707709976289488486540) (lf 119852807913526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123710025195727) (lf 1130514568285077542) (lf 123710025195727) (lf 123710025195727)) (lf 3195211) (lf 112161729380396))) (node (node (node (lf 13221568645) (lf 14630469718) (lf 13221568645) (lf 13221568645)) (node (lf 141300197695665) (lf 1035933474525855808) (lf 141300197695665) (lf 141300197695665)) (node (lf 109412288167125515646877738) (lf 127557308579944) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 13422911560)) (node (node (lf 1252030384833749010) (lf 1116987273641623596) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1044949476249747592) (lf 125351439925332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798679) (lf 8560181070686570725444) (lf 7986798679) (lf 7986798679)) (lf 112159515033676)) (node (node (lf 15235113123) (lf 1008926169741606964) (lf 15235113123) (lf 15235113123)) (node (lf 7986733143) (lf 16443179144) (lf 7986733143) (lf 7986733143)) (lf 3449251) (lf 10469687324)) (node (node (lf 3959857203) (lf 1144034160575987766) (lf 3959857203) (lf 3959857203)) (node (lf 141302345490641) (lf 134703329181764) (lf 141302345490641) (lf 141302345490641)) (lf 3391845) (lf 704564))) (node (node (node (lf 1155211) (lf 136354475212896) (lf 1155211) (lf 1155211)) (node (lf 15235375299) (lf 981894677043822664) (lf 15235375299) (lf 15235375299)) (node (lf 876647) (lf 747682209934393370) (lf 876647) (lf 876647)) (lf 17046757502)) (node (node (lf 84122707067016) (lf 1026915280154820652) (lf 84122707067016) (lf 84122707067016)) (node (lf 1495254455082893380) (lf 1144037459110920278) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 2056315) (lf 1144034161448697946)) (node (node (lf 1324114369164140578) (lf 864793387331960886) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6510256153) (lf 134701181403172) (lf 6510256153) (lf 6510256153)) (lf 3326247) (lf 7527109337371195686940)) (node (node (lf 16644513944) (lf 864793390150582330) (lf 16644513944) (lf 16644513944)) (node (lf 15504007331) (lf 1103509464806129726) (lf 15504007331) (lf 15504007331)) (lf 3424633) (lf 15301640246))) (node (node (node (lf 1695879) (lf 1008900880973856812) (lf 1695879) (lf 1695879)) (node (lf 918844288368394372) (lf 1144026463994544204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 679987) (lf 6272568606372032331796) (lf 679987) (lf 679987)) (lf 119856096297012)) (node (node (lf 8043618172539944263818) (lf 1008911876090232884) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8707854109071898132620) (lf 1144034160576118874) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105565) (lf 9150287705672744402968)) (node (node (lf 1351139264859291684) (lf 105560230330422) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9224371956933029675210) (lf 138002669158422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244351) (lf 1035913683047989276)) (node (node (lf 12953559227) (lf 981886980462428218) (lf 12953559227) (lf 12953559227)) (node (lf 7047274595) (lf 84671791693850) (lf 7047274595) (lf 7047274595)) (lf 3539327) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 126457528238156) (lf 1597575) (lf 1597575)) (node (lf 140200551866527) (lf 105560230510656) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608659657) (lf 108864000294982) (lf 128108608659657) (lf 128108608659657)) (lf 85771235967004)) (node (node (lf 29139004465171) (lf 9150485875051465343020) (lf 29139004465171) (lf 29139004465171)) (node (lf 114912455614661) (lf 7114244180) (lf 114912455614661) (lf 114912455614661)) (node (lf 958549) (lf 909823893161197610) (lf 958549) (lf 958549)) (lf 139647305891894)) (node (node (lf 794689) (lf 125351037141044) (lf 794689) (lf 794689)) (node (lf 6107603027) (lf 138003608412254) (lf 6107603027) (lf 6107603027)) (lf 1148555360443547838) (lf 83569997938712)) (node (node (lf 11879702695) (lf 136347495596086) (lf 11879702695) (lf 11879702695)) (node (lf 140202833862815) (lf 1130531060959739942) (lf 140202833862815) (lf 140202833862815)) (lf 3391829) (lf 123156845821996))) (node (node (node (lf 11074183301) (lf 868438) (lf 11074183301) (lf 11074183301)) (node (lf 1153027620096901296) (lf 9150503904843137646664) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315742797) (lf 747678911399510036) (lf 7315742797) (lf 7315742797)) (lf 1106006)) (node (node (lf 87421443301523) (lf 94565114232876) (lf 87421443301523) (lf 87421443301523)) (node (lf 1486246157188948034) (lf 1144040757645852756) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 16712130791) (lf 126453166162004)) (node (node (lf 29140078338053) (lf 1117012562409111604) (lf 29140078338053) (lf 29140078338053)) (node (lf 6510272597) (lf 138001863737412) (lf 6510272597) (lf 6510272597)) (lf 3277079) (lf 126454307012636)) (node (node (lf 102266595197074) (lf 1144037459110920246) (lf 102266595197074) (lf 102266595197074)) (node (lf 140752589668560) (lf 16443375792) (lf 140752589668560) (lf 140752589668560)) (lf 3457387) (lf 15435874356))) (node (node (node (lf 112710479093893) (lf 136354743648356) (lf 112710479093893) (lf 112710479093893)) (node (lf 55530505183301) (lf 9371954905720602493000) (lf 55530505183301) (lf 55530505183301)) (node (lf 201219084468326) (lf 882790198755754010) (lf 201219084468326) (lf 201219084468326)) (lf 94567328809004)) (node (node (lf 101165338624136) (lf 1144008871808679980) (lf 101165338624136) (lf 101165338624136)) (node (lf 114912724082829) (lf 136347495776342) (lf 114912724082829) (lf 114912724082829)) (lf 1007675) (lf 1117015861950873696)) (node (node (lf 1400875) (lf 102260353220662) (lf 1400875) (lf 1400875)) (node (lf 8120967241) (lf 138002266423370) (lf 8120967241) (lf 8120967241)) (lf 3522861) (lf 9150449837458353291292)) (node (node (lf 11585104751532957909034) (lf 102260353433658) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280612) (lf 1130514570432561222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3187075) (lf 17046683702))) (node (node (node (lf 927837191354269830) (lf 1144008871808237612) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1630279) (lf 1144026463994560588) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 114361021661204) (lf 2007267) (lf 2007267)) (lf 9329000500)) (node (node (lf 1946378261) (lf 918844280247222324) (lf 1946378261) (lf 1946378261)) (node (lf 14027448519) (lf 9371972933313251541088) (lf 14027448519) (lf 14027448519)) (lf 2007229) (lf 123155503644696)) (node (node (lf 97318390292645) (lf 109956800512054) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224371956382669815962) (lf 138000521707546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408193) (lf 981870487788011548)) (node (node (lf 12953559197) (lf 1116994970223198266) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 101165002981396) (lf 6912794663) (lf 6912794663)) (lf 83572212269080) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 704596) (lf 1335443) (lf 1335443)) (node (lf 9371810785588751483038) (lf 981890278997311552) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108541542600) (lf 114362363740228) (lf 128108541542600) (lf 128108541542600)) (lf 1105972)) (node (node (lf 46732801187861) (lf 918828889097732140) (lf 46732801187861) (lf 46732801187861)) (node (lf 128106595147913) (lf 1026940568519524436) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023543) (lf 107764488994884) (lf 2023543) (lf 2023543)) (lf 109960223162440)) (node (node (lf 2886000675) (lf 139646433132596) (lf 2886000675) (lf 2886000675)) (node (lf 14698569923) (lf 137998776729622) (lf 14698569923) (lf 14698569923)) (lf 17249018081) (lf 83569997955096)) (node (node (lf 12819226791) (lf 7114244150) (lf 12819226791) (lf 12819226791)) (node (lf 1008928926708908190) (lf 1130512369530224682) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359067) (lf 136350985551916))) (node (node (node (lf 1237127) (lf 125358956118106) (lf 1237127) (lf 1237127)) (node (lf 13356277955) (lf 1026930672914825288) (lf 13356277955) (lf 13356277955)) (node (lf 892973) (lf 855765302456598548) (lf 892973) (lf 892973)) (lf 15033524320)) (node (node (lf 1253401) (lf 8486484153190006341676) (lf 1253401) (lf 1253401)) (node (lf 120410416439491) (lf 1008926169741606998) (lf 120410416439491) (lf 120410416439491)) (lf 1693419988264583272) (lf 123154362794070)) (node (node (lf 125905692565637) (lf 1117015860944044084) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510272585) (lf 16846028936) (lf 6510272585) (lf 6510272585)) (lf 3277083) (lf 1116978477548339228)) (node (node (lf 1387172460461588500) (lf 1144040757645852726) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181475939) (lf 138001461477438) (lf 7181475939) (lf 7181475939)) (lf 3408241) (lf 12482723894))) (node (node (node (lf 918820095354028164) (lf 139653412798566) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 112713432342723) (lf 9150620998433449492552) (lf 112713432342723) (lf 112713432342723)) (node (lf 974947) (lf 114360216289316) (lf 974947) (lf 974947)) (lf 94567328989228)) (node (node (lf 1270064574820999186) (lf 5637586996) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 121510062301381) (lf 1008926170412744794) (lf 121510062301381) (lf 121510062301381)) (lf 1007725) (lf 1144040758518464614)) (node (node (lf 1342130966965346338) (lf 102261695397942) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 52232909840411) (lf 134702523645972) (lf 52232909840411) (lf 52232909840411)) (lf 3473717) (lf 85767679016988)) (node (node (lf 105015911276699) (lf 1116994970223018042) (lf 105015911276699) (lf 105015911276699)) (node (lf 125909316706469) (lf 1130531063107223622) (lf 125909316706469) (lf 125909316706469)) (lf 3416479) (lf 123157785346106))) (node (node (node (lf 1812127763) (lf 1008900880973873196) (lf 1812127763) (lf 1812127763)) (node (lf 1468229559387742274) (lf 9150593979034708475980) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2023651) (lf 1044936278552674324) (lf 2023651) (lf 2023651)) (lf 109960223064118)) (node (node (lf 990895282651873428) (lf 1008916274136809524) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14966972615) (lf 1144037459111002208) (lf 14966972615) (lf 14966972615)) (lf 9445858999802391134396) (lf 136349643374616)) (node (node (lf 97318390243469) (lf 112155823800374) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305037) (lf 134701986906148) (lf 15101305037) (lf 15101305037)) (lf 3547567) (lf 9371981903129110954012)) (node (node (lf 69823350956091) (lf 9371846814931498893376) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076843046387410583718) (lf 891795198718820374) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 83571944112152) (lf 13422477384))))) (node (node (node (node (node (lf 1138821) (lf 136352864600136) (lf 1138821) (lf 1138821)) (node (lf 1432213954964701238) (lf 1026926274868314176) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 8121032807) (lf 1044926382142717990) (lf 8121032807) (lf 8121032807)) (lf 10470088732)) (node (node (lf 10403111059) (lf 8043645201829859950636) (lf 10403111059) (lf 10403111059)) (node (lf 1035937878814244998) (lf 9371981929517390020684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056371) (lf 828755800259641370) (lf 2056371) (lf 2056371)) (lf 119856096297014)) (node (node (lf 12819095707) (lf 1026932871938015284) (lf 12819095707) (lf 12819095707)) (node (lf 123709085556937) (lf 9372063007504822370404) (lf 123709085556937) (lf 123709085556937)) (lf 141304358953183) (lf 83569997676568)) (node (node (lf 6936768500368374268044) (lf 1117004865827602486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69825498701915) (lf 138000521805862) (lf 69825498701915) (lf 69825498701915)) (lf 3260743) (lf 102266124582956))) (node (node (node (lf 9463472261) (lf 868436) (lf 9463472261) (lf 9463472261)) (node (lf 106115691389105) (lf 9371954901322555981888) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459531) (lf 1044943974328762438) (lf 7181459531) (lf 7181459531)) (lf 12886007872)) (node (node (lf 85771907383428) (lf 1008900880974118956) (lf 85771907383428) (lf 85771907383428)) (node (lf 1044949476249747652) (lf 123152416637012) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523800679) (lf 127557308907624) (lf 8523800679) (lf 8523800679)) (lf 1117002667811340360)) (node (node (lf 11476983971) (lf 7114244148) (lf 11476983971) (lf 11476983971)) (node (lf 5704818709) (lf 138000118906922) (lf 5704818709) (lf 5704818709)) (lf 3260675) (lf 10469425180)) (node (node (lf 12886352044) (lf 1035947767908483126) (lf 12886352044) (lf 12886352044)) (node (lf 1843297) (lf 12349472885) (lf 1843297) (lf 1843297)) (lf 3318163) (lf 13422362676))) (node (node (node (lf 109960357789828) (lf 125359358771296) (lf 109960357789828) (lf 109960357789828)) (node (lf 14161600707) (lf 1008916274136924232) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 999880490532716564) (lf 15906676909) (lf 15906676909)) (lf 1138794)) (node (node (lf 101715094462613) (lf 1008900881645305900) (lf 101715094462613) (lf 101715094462613)) (node (lf 1679437) (lf 1026943867054456918) (lf 1679437) (lf 1679437)) (lf 1153058410315284664) (lf 1008926172627337306)) (node (node (lf 1368103) (lf 136347495776308) (lf 1368103) (lf 1368103)) (node (lf 8120885273) (lf 137998642544660) (lf 8120885273) (lf 8120885273)) (lf 3227943) (lf 1035913683047727132)) (node (node (lf 12886417560) (lf 864793388674187322) (lf 12886417560) (lf 12886417560)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (lf 3424627) (lf 704566))) (node (node (node (lf 1695883) (lf 918828887084269612) (lf 1695883) (lf 1695883)) (node (lf 125907571875973) (lf 1035940071327039564) (lf 125907571875973) (lf 125907571875973)) (node (lf 1007667) (lf 127555697999976) (lf 1007667) (lf 1007667)) (lf 9060384820)) (node (node (lf 120407060603027) (lf 139646432886836) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707854109071898132676) (lf 1035947768177016922) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056381) (lf 702645110390882328)) (node (node (lf 837765199746654346) (lf 105558888153142) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12765696388194831515674) (lf 138000521674774) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3359035) (lf 1116978477548601372)) (node (node (lf 9224227824150619963546) (lf 1144016568389910586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074083391570215076) (lf 134705745363048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359103) (lf 12885590080)))) (node (node (node (node (lf 1138823) (lf 119860458373196) (lf 1138823) (lf 1138823)) (node (lf 140200686117039) (lf 981890277923536960) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500738633) (lf 13960085640) (lf 66527500738633) (lf 66527500738633)) (lf 85771235786780)) (node (node (lf 14161240211) (lf 900814489111822380) (lf 14161240211) (lf 14161240211)) (node (lf 4899528773) (lf 119852807929940) (lf 4899528773) (lf 4899528773)) (node (lf 9224480056518695862450) (lf 114361021792292) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9329000502)) (node (node (lf 14966841503) (lf 5772050484) (lf 14966841503) (lf 14966841503)) (node (lf 123159329734856) (lf 1144050653250650218) (lf 123159329734856) (lf 123159329734856)) (lf 1153061709118619838) (lf 83568655761432)) (node (node (lf 8707709974640019669132) (lf 123151745450038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 140202833862875) (lf 138002669289510) (lf 140202833862875) (lf 140202833862875)) (lf 3244363) (lf 11543412780))) (node (node (node (lf 10000375941) (lf 15033172054) (lf 10000375941) (lf 10000375941)) (node (lf 9445602264933595545776) (lf 1116998268758081600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 675621317361451028) (lf 1941613) (lf 1941613)) (lf 13691314252)) (node (node (lf 1252047977019793426) (lf 1144008871808499756) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1663051) (lf 1117018059967332436) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 999913479639646276) (lf 7986798647) (lf 7986798647)) (lf 9060401236)) (node (node (lf 8338730055520019054755) (lf 1026940568519524404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376054807) (lf 16845832328) (lf 6376054807) (lf 6376054807)) (lf 3482023) (lf 119857237147676)) (node (node (lf 3959873587) (lf 1026943867054456886) (lf 3959873587) (lf 3959873587)) (node (lf 123709958095056) (lf 111062486523978) (lf 123709958095056) (lf 123709958095056)) (lf 3424613) (lf 14630469684))) (node (node (node (lf 1269899) (lf 139653010145376) (lf 1269899) (lf 1269899)) (node (lf 8338874188302428700867) (lf 9150566955237920948296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1040491) (lf 765696608443908122) (lf 1040491) (lf 1040491)) (lf 17046790270)) (node (node (lf 101165338640532) (lf 9371972904725949218860) (lf 101165338640532) (lf 101165338640532)) (node (lf 182526178598980) (lf 125351439925334) (lf 182526178598980) (lf 182526178598980)) (lf 1040507) (lf 1035951068658057312)) (node (node (lf 95668720124038) (lf 900822184887795766) (lf 95668720124038) (lf 95668720124038)) (node (lf 8120868937) (lf 137999850504230) (lf 8120868937) (lf 8120868937)) (lf 3195179) (lf 8043618171436002656284)) (node (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 134704134651972) (lf 1876069) (lf 1876069)) (lf 3449251) (lf 15435874358))) (node (node (node (lf 1433759) (lf 1026915279751774252) (lf 1433759) (lf 1433759)) (node (lf 1026930679425286276) (lf 1026932871938097228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 111830139851395718072385586) (lf 6125012668180596998164) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154362794036)) (node (node (lf 8043618171440365453450) (lf 1026926274868150324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8707854107422429315212) (lf 9372063002007264231514) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105533) (lf 112160387203096)) (node (node (lf 164933992292394) (lf 1116998268757737526) (lf 164933992292394) (lf 164933992292394)) (node (lf 9224371956933029675162) (lf 1130525562327777302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277119) (lf 85769021210652)) (node (node (lf 12685107373) (lf 9371927876426256826426) (lf 12685107373) (lf 12685107373)) (node (lf 7047274567) (lf 11812307080) (lf 7047274567) (lf 7047274567)) (lf 702645114081869848) (lf 125357211287616)))) (node (node (node (node (lf 1204363) (lf 13691076684) (lf 1204363) (lf 1204363)) (node (lf 864796144299262110) (lf 1116998268757917760) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136904835915977) (lf 13960151176) (lf 136904835915977) (lf 136904835915977)) (lf 1144000076588236828)) (node (node (lf 29139004497941) (lf 918828887621337132) (lf 29139004497941) (lf 29139004497941)) (node (lf 110514274869385) (lf 136347495612500) (lf 110514274869385) (lf 110514274869385)) (node (lf 958517) (lf 855785095679164458) (lf 958517) (lf 958517)) (lf 102263910203450)) (node (node (lf 1297089473536032792) (lf 126450682986548) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 6107619411) (lf 16845471880) (lf 6107619411) (lf 6107619411)) (lf 17249067257) (lf 1116976278525345816)) (node (node (lf 12819243183) (lf 139646433132598) (lf 12819243183) (lf 12819243183)) (node (lf 140202699612367) (lf 138000521838634) (lf 140202699612367) (lf 140202699612367)) (lf 3424597) (lf 125355869110316))) (node (node (node (lf 13221666949) (lf 16643981398) (lf 13221666949) (lf 13221666949)) (node (lf 4765294659) (lf 109956934828104) (lf 4765294659) (lf 4765294659)) (node (lf 7315742765) (lf 765693309909024788) (lf 7315742765) (lf 7315742765)) (lf 14630838362)) (node (node (lf 83573018345606) (lf 1116987273641639980) (lf 83573018345606) (lf 83573018345606)) (node (lf 113813212455107) (lf 136347495776340) (lf 113813212455107) (lf 113813212455107)) (lf 17114783975) (lf 9329000532)) (node (node (lf 55528894341157) (lf 1144034160575987764) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167561) (lf 134703463071814) (lf 5839167561) (lf 5839167561)) (lf 3293463) (lf 10469851164)) (node (node (lf 1387172460461703204) (lf 125351439925302) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140752589652176) (lf 13960085627) (lf 140752589652176) (lf 140752589652176)) (lf 3539307) (lf 868404))) (node (node (node (lf 112711552835717) (lf 139653278580836) (lf 112711552835717) (lf 112711552835717)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 24696946792) (lf 891797398010511386) (lf 24696946792) (lf 24696946792)) (lf 94567328825388)) (node (node (lf 1269787) (lf 9372062976718496792620) (lf 1269787) (lf 1269787)) (node (lf 121509793849541) (lf 139646433312854) (lf 121509793849541) (lf 121509793849541)) (lf 2089211) (lf 1144037459715145824)) (node (node (lf 58827831877675) (lf 981886979388424246) (lf 58827831877675) (lf 58827831877675)) (node (lf 8120967193) (lf 13959790715) (lf 8120967193) (lf 8120967193)) (lf 3375413) (lf 900805694495195164)) (node (node (lf 11585104751532957909018) (lf 981886979388637242) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076771388835266596) (lf 138002669551686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3219847) (lf 105565599039546))) (node (node (node (lf 1204243) (lf 837764092583657516) (lf 1204243) (lf 1204243)) (node (lf 1468229558448218178) (lf 981896876067078220) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2007251) (lf 882806691967041556) (lf 2007251) (lf 2007251)) (lf 136348502523956)) (node (node (lf 86322065875085) (lf 109956800512052) (lf 86322065875085) (lf 86322065875085)) (node (lf 14966989007) (lf 1035951066711900256) (lf 14966989007) (lf 14966989007)) (lf 1941725) (lf 125354526933016)) (node (node (lf 97318390292621) (lf 109956934729782) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101305051) (lf 138001058578458) (lf 15101305051) (lf 15101305051)) (lf 3440961) (lf 1008892085552283676)) (node (node (lf 12684992669) (lf 1144016568390074426) (lf 12684992669) (lf 12684992669)) (node (lf 1108013067185963206) (lf 855765302188163092) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 83572212285464) (lf 139650862661696)))) (node (node (node (node (lf 1597587) (lf 14630469716) (lf 1597587) (lf 1597587)) (node (lf 1144019871287591070) (lf 9150566950839874437184) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1117020816129425608) (lf 999906878543347780) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1138740)) (node (node (lf 86321931657349) (lf 9150503889449974857772) (lf 86321931657349) (lf 86321931657349)) (node (lf 128107132035269) (lf 119853881704532) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523817079) (lf 13960151216) (lf 8523817079) (lf 8523817079)) (lf 109960223178824)) (node (node (lf 11208532131) (lf 119852807929908) (lf 11208532131) (lf 11208532131)) (node (lf 14698569875) (lf 134700510281754) (lf 14698569875) (lf 14698569875)) (lf 17249018049) (lf 1116976278525362200)) (node (node (lf 106114751783085) (lf 136347495612470) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621479582) (lf 1130514568553513002) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391835) (lf 139649520484396))) (node (node (node (lf 1368199) (lf 126458467762266) (lf 1368199) (lf 1368199)) (node (lf 13624713411) (lf 109958277005384) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 882786900220870676) (lf 7315693645) (lf 7315693645)) (lf 15301927012)) (node (node (lf 1677910037) (lf 981879283881033772) (lf 1677910037) (lf 1677910037)) (node (lf 927853687049044106) (lf 1026940568519524438) (lf 927853687049044106) (lf 927853687049044106)) (lf 141303956300009) (lf 123154631229526)) (node (node (lf 94569074278532) (lf 1144037459110920244) (lf 94569074278532) (lf 94569074278532)) (node (lf 8120967255) (lf 134705073684574) (lf 8120967255) (lf 8120967255)) (lf 3211553) (lf 837755296490635292)) (node (node (lf 34638307581975) (lf 136347495776310) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 134703329247300) (lf 7181492323) (lf 7181492323)) (lf 3457393) (lf 12885426230))) (node (node (node (lf 918828891447050372) (lf 16643981418) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 125907571876035) (lf 9371981927318366765128) (lf 125907571876035) (lf 125907571876035)) (node (lf 974931) (lf 101166479409194) (lf 974931) (lf 974931)) (lf 1116987274916986924)) (node (node (lf 1270064576834265106) (lf 5771804724) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 130306155323589) (lf 9150593986731289870426) (lf 130306155323589) (lf 130306155323589)) (lf 208915397509228) (lf 136348770959466)) (node (node (lf 102816082665643) (lf 1116994970222805046) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033349713947) (lf 138001058529300) (lf 50033349713947) (lf 50033349713947)) (lf 3506485) (lf 1008892084881096732)) (node (node (lf 105015911211163) (lf 1144016568389894202) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 114362766237770) (lf 128108474179749) (lf 128108474179749)) (lf 3441021) (lf 125356808634426))) (node (node (node (lf 10134659219) (lf 94565113970732) (lf 10134659219) (lf 10134659219)) (node (lf 113812943986883) (lf 1026932872340865100) (lf 113812943986883) (lf 113812943986883)) (node (lf 2023635) (lf 8560172037099036901396) (lf 2023635) (lf 2023635)) (lf 9328820278)) (node (node (lf 990895282651873420) (lf 109958276907060) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 999913480378728646) (lf 9372063005305799114848) (lf 999913480378728646) (lf 999913480378728646)) (lf 2089087) (lf 139648178307096)) (node (node (lf 130304007577765) (lf 112155958018102) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101304989) (lf 96768030105636) (lf 15101304989) (lf 15101304989)) (lf 3178821) (lf 1144000075715657756)) (node (node (lf 69823350956087) (lf 918839882871832640) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108013067185733798) (lf 882790198487318554) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 83572212547608) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (node (lf 106115691405487) (lf 105560230494272) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274569) (lf 12349472904) (lf 7047274569) (lf 7047274569)) (lf 10470121500)) (node (node (lf 12013723795) (lf 864785693569187884) (lf 12013723795) (lf 12013723795)) (node (lf 1035941177416278150) (lf 1117004865827848268) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795)) (lf 123154362794038)) (node (node (lf 14966579355) (lf 112157300195380) (lf 14966579355) (lf 14966579355)) (node (lf 114912791199944) (lf 1117019159479009382) (lf 114912791199944) (lf 114912791199944)) (lf 141304358953151) (lf 1116976278525083672)) (node (node (lf 8707709976289488486564) (lf 1144026463994478646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 69825498701911) (lf 1130507971215212582) (lf 69825498701911) (lf 69825498701911)) (lf 3293511) (lf 105564659515436))) (node (node (node (lf 10000343173) (lf 16643981396) (lf 10000343173) (lf 10000343173)) (node (lf 141300197744825) (lf 1026926275271098432) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181262891) (lf 1044946173352017994) (lf 7181262891) (lf 7181262891)) (lf 12886040640)) (node (node (lf 85772108734596) (lf 1035922479140995116) (lf 85772108734596) (lf 85772108734596)) (node (lf 936859236700815496) (lf 1117015860944044116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800663) (lf 999903583229689918) (lf 8523800663) (lf 8523800663)) (lf 112159514853452)) (node (node (lf 12013854883) (lf 136347495612468) (lf 12013854883) (lf 12013854883)) (node (lf 12544308434414017740820) (lf 11812274299) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3318163) (lf 105563585773596)) (node (node (lf 1466419) (lf 119853881704502) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 12349472891) (lf 794719) (lf 794719)) (lf 3514795) (lf 13690830900))) (node (node (node (lf 900803497552822404) (lf 126458870415456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15235342531) (lf 109958277021768) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 1044916486806503444) (lf 15906480301) (lf 15906480301)) (lf 16644104312)) (node (node (lf 101715094462601) (lf 9150593961442522431532) (lf 101715094462601) (lf 101715094462601)) (node (lf 1495254455082893380) (lf 123152416637014) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 1121531563521933496) (lf 119856096428122)) (node (node (lf 161631833481250) (lf 139646433312820) (lf 161631833481250) (lf 161631833481250)) (node (lf 6510256201) (lf 137998776762390) (lf 6510256201) (lf 6510256201)) (lf 3260711) (lf 1116978477548355612)) (node (node (lf 16644571321) (lf 864793388808405050) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 138002669486142) (lf 15369789603) (lf 15369789603)) (lf 3252619) (lf 14630469686))) (node (node (node (lf 1302663) (lf 94563637559340) (lf 1302663) (lf 1302663)) (node (lf 125907840311429) (lf 112157300260940) (lf 125907840311429) (lf 125907840311429)) (node (lf 811091) (lf 1044942875085570116) (lf 811091) (lf 811091)) (lf 9328820276)) (node (node (lf 120409073885339) (lf 900825483422728244) (lf 120409073885339) (lf 120409073885339)) (node (lf 8117504253868195217548) (lf 9371981937213971415130) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105589) (lf 8412417942723020161048)) (node (node (lf 837765199679471754) (lf 981890277923356726) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122610245001371) (lf 1130512368188047382) (lf 122610245001371) (lf 122610245001371)) (lf 3391803) (lf 1144000075715477532)) (node (node (lf 9224218816401005428890) (lf 8265123232001670463546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041038983332) (lf 1103509466953613406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3383707) (lf 12885606464)))) (node (node (node (node (lf 1204359) (lf 123158993305676) (lf 1204359) (lf 1204359)) (node (lf 140200686117023) (lf 1008911876090413120) (lf 140200686117023) (lf 140200686117023)) (node (lf 8121032777) (lf 122057602957406) (lf 8121032777) (lf 8121032777)) (lf 85771235803164)) (node (node (lf 7748434236364146507923) (lf 900814489246040108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259987013) (lf 123151745466452) (lf 57729259987013) (lf 57729259987013)) (node (lf 991349) (lf 936856485638996004) (lf 991349) (lf 991349)) (lf 136348502523958)) (node (node (lf 999903581552459926) (lf 119852807913524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728595) (lf 138000118751274) (lf 1728595) (lf 1728595)) (lf 9445881521099733975230) (lf 1008889885857841176)) (node (node (lf 8707709976289488437388) (lf 125351037141046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123710025195679) (lf 1130525563401519142) (lf 123710025195679) (lf 123710025195679)) (lf 3457357) (lf 11543429164))) (node (node (node (lf 11074117765) (lf 15301640278) (lf 11074117765) (lf 11074117765)) (node (lf 1153027620231151800) (lf 1144019866924957760) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 893035) (lf 693635715870965780) (lf 893035) (lf 893035)) (lf 13691347020)) (node (node (lf 1252047979033067543) (lf 981879282807259180) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 58829040083011) (lf 1144039658134208596) (lf 58829040083011) (lf 58829040083011)) (lf 7986667575) (lf 9328836692)) (node (node (lf 1351717) (lf 1035947767908483124) (lf 1351717) (lf 1351717)) (node (lf 5839052823) (lf 138001461084222) (lf 5839052823) (lf 5839052823)) (lf 3383707) (lf 123155772080156)) (node (node (lf 12550824099) (lf 123152416636982) (lf 12550824099) (lf 12550824099)) (node (lf 140752589668572) (lf 138002266718282) (lf 140752589668572) (lf 140752589668572)) (lf 3457381) (lf 15033172020))) (node (node (node (lf 1400971) (lf 126459138850916) (lf 1400971) (lf 1400971)) (node (lf 1613893) (lf 9371927884122838220872) (lf 1613893) (lf 1613893)) (node (lf 1040487) (lf 101165405667354) (lf 1040487) (lf 1040487)) (lf 94567328546860)) (node (node (lf 828746454143238280) (lf 1035922479409578028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 114912724082885) (lf 1144039658134208598) (lf 114912724082885) (lf 114912724082885)) (lf 1007723) (lf 123154362876000)) (node (node (lf 126455045701766) (lf 918836583665713206) (lf 126455045701766) (lf 126455045701766)) (node (lf 5704851481) (lf 138000118939690) (lf 5704851481) (lf 5704851481)) (lf 3391789) (lf 837755299711893532)) (node (node (lf 34638576115739) (lf 9371846811632964010042) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 1103509465208782916) (lf 57731139018789) (lf 57731139018789)) (lf 3473785) (lf 868406))) (node (node (node (lf 1695903) (lf 94565113954348) (lf 1695903) (lf 1695903)) (node (lf 1026932878448541828) (lf 112157300277324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023669) (lf 936833394820726804) (lf 2023669) (lf 2023669)) (lf 123154631229492)) (node (node (lf 8043618172539877081226) (lf 105560230330420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8707854109071898083468) (lf 1026943867457142880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007277) (lf 10201235480)) (node (node (lf 1351139264859291684) (lf 1144019866924613686) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9224371956933029609626) (lf 1103509462121775126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935) (lf 1116978477548617756)) (node (node (lf 12685107357) (lf 1035930175990972474) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 108861047504966) (lf 7047274535) (lf 7047274535)) (lf 10201653272) (lf 126456722931776)))) (node (node (node (node (lf 1335435) (lf 136353133035596) (lf 1335435) (lf 1335435)) (node (lf 1144019871287689390) (lf 1144019866924793920) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 136904835899593) (lf 891820487486259268) (lf 136904835899593) (lf 136904835899593)) (lf 11543830572)) (node (node (lf 46731190542357) (lf 8265060173910305767468) (lf 46731190542357) (lf 46731190542357)) (node (lf 128107132035271) (lf 139646433149012) (lf 128107132035271) (lf 128107132035271)) (node (lf 2040053) (lf 114361558712362) (lf 2040053) (lf 2040053)) (lf 102263910219834)) (node (node (lf 2617548835) (lf 7114227764) (lf 2617548835) (lf 2617548835)) (node (lf 6107586627) (lf 134700107628564) (lf 6107586627) (lf 6107586627)) (lf 17249067233) (lf 1008889885857857560)) (node (node (lf 11745452199) (lf 123151745466422) (lf 11745452199) (lf 11745452199)) (node (lf 140202699612319) (lf 138001058709546) (lf 140202699612319) (lf 140202699612319)) (lf 3490133) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 17046683734) (lf 13221798021) (lf 13221798021)) (node (lf 5033730115) (lf 981894675970031688) (lf 5033730115) (lf 5033730115)) (node (lf 893029) (lf 96766956503060) (lf 893029) (lf 893029)) (lf 14630871130)) (node (node (lf 86871620378758) (lf 1144008871808516140) (lf 86871620378758) (lf 86871620378758)) (node (lf 120410416455883) (lf 139646433312852) (lf 120410416455883) (lf 120410416455883)) (lf 139654621749478) (lf 136348770959444)) (node (node (lf 10773348923200854310916) (lf 1035951066443415604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8120885333) (lf 138001997955142) (lf 8120885333) (lf 8120885333)) (lf 3326231) (lf 136349911810076)) (node (node (lf 1387172460461703188) (lf 1144039658134208566) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1859683) (lf 16846028976) (lf 1859683) (lf 1859683)) (lf 3285391) (lf 16643981364))) (node (node (node (lf 112711552966797) (lf 15435907174) (lf 112711552966797) (lf 112711552966797)) (node (lf 55531042086981) (lf 9150611991234194735176) (lf 55531042086981) (lf 55531042086981)) (node (lf 958563) (lf 909811796520026138) (lf 958563) (lf 958563)) (lf 1008900883859898412)) (node (node (lf 50031738724379) (lf 102258474139700) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713566560397) (lf 1144050653250650198) (lf 112713566560397) (lf 112713566560397)) (lf 2056411) (lf 1144037459983581280)) (node (node (lf 1342104577746755618) (lf 1026922976333217846) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 8120770585) (lf 138003608600670) (lf 8120770585) (lf 8120770585)) (lf 3391797) (lf 918820093004709916)) (node (node (lf 105016045559987) (lf 1008908577555513402) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304034852) (lf 1130525565549002822) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375485) (lf 12482936890))) (node (node (node (lf 1543675923) (lf 918828887084285996) (lf 1543675923) (lf 1543675923)) (node (lf 12027736550504451858498) (lf 9371927886321861476428) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2007219) (lf 891813891221798932) (lf 2007219) (lf 2007219)) (lf 139647037456436)) (node (node (lf 846763051944411276) (lf 109956934729780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (lf 1941693) (lf 126454038577176)) (node (node (lf 130304007577771) (lf 109958276907062) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832853197) (lf 1130514567479771162) (lf 14832853197) (lf 14832853197)) (lf 3473729) (lf 9150593952646429409308)) (node (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 1108013067185963174) (lf 101165137199126) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 83571944095768) (lf 112163608428616)))) (node (node (node (node (lf 1597603) (lf 15033172052) (lf 1597603) (lf 1597603)) (node (lf 1144019321196232862) (lf 9371927879724791709760) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136355080093896) (lf 1044942874817134660) (lf 136355080093896) (lf 136355080093896)) (lf 1105974)) (node (node (lf 702645114753925252) (lf 9371864818334892130348) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 114912455598217) (lf 1117012562409111636) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 127555698294888) (lf 8121147495) (lf 8121147495)) (lf 1035937874786959432)) (node (node (lf 11476967587) (lf 123151745466420) (lf 11476967587) (lf 11476967587)) (node (lf 119860928987282) (lf 137999045165082) (lf 119860928987282) (lf 119860928987282)) (lf 17248821441) (lf 9150593950447406153752)) (node (node (lf 11879694508) (lf 139646433148982) (lf 11879694508) (lf 11879694508)) (node (lf 9371954918371161129118) (lf 138002669322282) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440987) (lf 442420))) (node (node (node (lf 1630343) (lf 14630600794) (lf 1630343) (lf 1630343)) (node (lf 14161584323) (lf 1117002666804412488) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 891794099475628052) (lf 7315693613) (lf 7315693613)) (lf 15301959780)) (node (node (lf 204823) (lf 9150566939844758159404) (lf 204823) (lf 204823)) (node (lf 981897982156300426) (lf 119853881704534) (lf 981897982156300426) (lf 981897982156300426)) (lf 141303956185273) (lf 9329000534)) (node (node (lf 125355869642914) (lf 125351439925300) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510272537) (lf 138003608567902) (lf 6510272537) (lf 6510272537)) (lf 3244321) (lf 864776894657511452)) (node (node (lf 11437512784544503578662) (lf 139646433312822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459523) (lf 138003608961118) (lf 7181459523) (lf 7181459523)) (lf 3482023) (lf 13422362678))) (node (node (node (lf 7527046286980775231620) (lf 17046683754) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 125907840311491) (lf 1117002666804592712) (lf 125907840311491) (lf 125907840311491)) (node (lf 974899) (lf 111062486712394) (lf 974899) (lf 974899)) (lf 1144008872681259052)) (node (node (lf 102815008792731) (lf 119852807667764) (lf 102815008792731) (lf 102815008792731)) (node (lf 114912724033677) (lf 9371954915616207143002) (lf 114912724033677) (lf 114912724033677)) (lf 2105595) (lf 139647305891946)) (node (node (lf 102815948431523) (lf 1144016568389681206) (lf 102815948431523) (lf 102815948431523)) (node (lf 12765696389844703002698) (lf 1103509461987557396) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522869) (lf 1026906483659014172)) (node (node (lf 102816351084699) (lf 981886979388653626) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041039229124) (lf 138002669584458) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473789) (lf 12483117114))) (node (node (node (lf 10403094675) (lf 1116987273641377836) (lf 10403094675) (lf 10403094675)) (node (lf 127007486189767) (lf 9150611993433217990732) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023603) (lf 999913476418420756) (lf 2023603) (lf 2023603)) (lf 9060401206)) (node (node (lf 8117414155484147122316) (lf 1144024264971190324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912858317001) (lf 9150621013826612281444) (lf 114912858317001) (lf 114912858317001)) (lf 8523800639) (lf 83568521281560)) (node (node (lf 130304007577741) (lf 1026932871938015286) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738461) (lf 134702523777060) (lf 14832738461) (lf 14832738461)) (lf 3342661) (lf 9372062967922403770396)) (node (node (lf 69823216705591) (lf 9371864829330008408128) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108012517094375590) (lf 101166076723236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981868290979348504) (lf 125357748158536))))))
set_option maxRecDepth 524288 in
private def p22496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a6eecddd1be637d45ebcdef17ad37d65e382f3178537be26b84d509b237ba6f9cb9f05e62e6a6f8c4250846331a5ebc4d709b22f5c5d08d0703a236fc5f049ed84720aca4f3c4d709aa37c24efc4d709aa13644f689e7070e277a6f8cabf04f211445614def83a214044f64de9970e135c240847909aa09cc6f4458b8baa162a6f6c04f032201ca15fc051057d37ae2258ae6969b2e0c6d38b4c9bd30ffc1f98ae7089a2b926f3cb511b4e2e626f2c4d7058701441614de389aa13646ac844f13e937860de8ddf884e256a6eec2f505f62f526edc03d032601ca6e8cbdf084e37426ecc1d1084e13643ef4dd184e6120423c84d91ba22e326ebc071033d37561f689ee9ba72e3c240847909b22f5c6e8c3ff1b9f0fcc4f74da78322369a6e6c4af198d372e226844f1ab2035c3bc4dc9807a05424f8c48108f2135426c83ff17a627c26e3cb6d06b62da26e2c4d717862f24683835b178935c66b8835b1741370e036819e96ef2ddc28142b3884e0aca6e0c4d709aa2e645ce850106b62b9a6dfc42713d536f62138b988b87176c2e1846c939307ec3dd45b789ae135426c85b703f207f44f6496789ae135426c8967143e07fc4e44dbb847609aa6dcc44d137536de0e882009b6b138c26b84d509be36ce1da83988b6f135c26a84d9135607ec4aa456d8b6e15b26d8c42716c536be5d481bd16c936b626a84d9032a35ea6d5c96b139536a608f818a816b00ec05a45898ade16226d3c04b09b205d40b24da5972a07445d44d95809e36526d1c31507060d826d0c38315e5361e01e8d869b3f01b40d14d7f891e35fa6cecd2d00fe04026cdc19102cd365626c8d949a9b353429f4d9989c6135c26a84df07320e8c18183b49b2f00cc0514d61809605ec6b04d95824a065c0b34d93832605326c8c4bb09ba17242ed85d89b1f001c0128d8d820203b26c5c4e509be03241174d4f80ce353a6c3c1930b7935fe24e84ba8b9717a42cec5db0b39159e2e685ca8a0713643ef84d510be140c0ff87ce8a0713643ef84d7107e135442f84cb1066129c1c485030bd2176c2b38d7e8b27176c2c94ce1892a06ac0db496b844213644b58d8719c1362626c89cb12d713544b581f903fe28ba4b5c4d5137e07ec4b54d8783fa256a6c2c4a7070e140a6c1c1ab036903be03f80ee9a6f040c69b4d81809a135c26c807f01ea03b26bfc1d503561ed25bbcb71084e2dda6bec313198d0e761ce8b1e9af7041410f4d7980fe34fa6bbcb4501e62d226bac06f00e2087a6b9c10d074535c626b8b9d1a0e2e6a6b7c857089a216a6b6c0c7008535ae26b8b391a0e2cda2b2c5e70ac92f6e1f783f317b535a624a81b50aea12ea6b3c4d5137e359622789b897a72e2c1f98bd2998f11b426e8cc70b8114be29785029a53123c2978d289ac72f546ae8be29a7b11b469e85a89ac300bc02c4d5f823635540ac85430a9b17542a64d5d85f6354a6adc04b004a01626acc4d909aa27c422689ee9aaf13942718025004e03fa2d2c5c70b0515262a485a50b0d355608d814884f708e4198827a9aa7135c26a83a29a6f013469b4d51805233926a7c027008535362e385308feb13543f8844d0fe9352e14c83f49a93066c6a3c03d029914ee2db853a842f136426a8225042d351620981408a73175429c4d43831e047c0b34d4189b2135c075c04d01d534fe0828d2c8a6714cc2db85469a7b179c2e04d39809e34e2677c05119dd149e29385489a7700940214d3789b2135c69b4d398332059209fc13f0012050a0a3c11b028d34de04280ee9a6b136426a806700d2087a699c03d033616f608e814c808f00e4023452d8a5a16f2698c4e1090211c4014802b07c934be005801f027917960158cda8a5f179429785d78bae1372696c4d909ae34ae02680ee84330bec1d14217843201b410b4d1d9a3a1592694c49d1a4115d62e485578bb6155a295c5cb0a5615d41114d2782460082692c4a90a05348e2b885618bce1582690c4cd0a05347e2f28d1d8bce1552679c1b70ab3137467985589a3702a40e045c58b8a11b22cac5cd0b29346626a84b10a19166e2f3859a9a2f13640f181e5035e058a68ac5cd0ab1344e0f984fa9a23065c0b14d0f895207f40df41218242047c6824d0d83c63414027811f0332058a685c20b03c5342601c80429a0f014417b82430585079e26c81ed03cd341626c81e69a07135428c8d0183e213ea140c03f050133fe2c28cfd8b6e14ca67dc10b017133e6032806b004133de21b849107ae33d626e85ad19e717342ee41238242048c2464cf1807e0bdc1404cef85f20b0a676c03f098212cc1444ceb86f60baa264c51d0991131e25984c699d300740524ce786f60bba672c03905460112671c49709621312670c4d509b227d266fc0390089337601c82a100890eae1d583a909f50e7659c835b167d0e661ce806f073133561798cd499b700e414f804499b300e417982990505335e17982990501335614c830a99a7137411185d90bb615ca668c37f03ea13ea667c37f09f5333626882b10866332e1af8cc989ba166c663c5e70bad331624784bb07a617242d5c5db0b55330e2688441198305ac65fc4dd0aa216fc2ef4cbd888e0dec27d4cbb89a20ac41b24cb9860601ca65bc43b08a932d626981ad03f2074a659c4d107060c541af4cb188720b1a657c43b02d5) (q (ReplayFast.packedGroup 6 0xd7426584d509b2108c6c444ff89be139411884d91bfa36946d5442589be13940618231039d043e0618baf0186043a211c4250846252c27f896e821f137c272823109ae13540878bb907460bd45db4273809e139427084d91a86059210cc2990089073e5dc810f86b616da061c0c316ee369c5a440c3821e030c59781cf00ce086414c8b6d16a108665e3810f839e030c0368061090211e426c810f16722e2c10c8b69037a09cc5ce8167003e2c4c1fb8cd917bd09ce26a84d903a2257c226895a8433043c0e78d631671043e0e780c300da0184240847909b2043c6d38167003e08641398b1484331364061806d00c2043c0b384e31b4e11e410c81cf0902138459d82eb16260fdc5b5410f8186043c10c81cf00ce1d246da829916da1d2427284e309b203f45a781d1084e25ac3a789cb1aee362c6a7410f8432043a139cb1307ee336210cc1cf04e6030c036806109b2042c10c839d05321dec004802502ce1de23bdc06700891de65a78bd706b62d5a1cec39d167e37bc3a2cb251b4e2c5210cc0c3021601b403084e509be136459d82fd02ce086411781a285fb2e7c5f1835b1bdd073e06181cf178a0bf423c8b8717860fcc597848107fe139427184d912ce27bc06b8779177603ec0648d4e85fb109c6f341cf88f2030c24083ff09aa073c5c58bd312aa2f4c23c848107fe139427184d709aa042c5f0850113e22b9c0e880d7173a1dec6d380fc839f0bf4061847909020ffc03384e509c6073c4c081531b4e03f43a28b4d037a2d1a3a2c74512b22e2459183ed1a622e4a4acc745162a34c45ed474589ae13644ac89a501ae1d124c0c47909020ffc26c8749130234c44ef8b8917062e4c0e884271ba9073e061806d00c2139426f84d9021635746e981cf02ce08641178bbf0b6d0bf617e8bde92ab2da40de8db913710bf623c848107fe255417e8da713022e344efc1bd16ce07445b1498189b2277c0e88dde8e932c940e88b1a85fb11e424083ff171a138427182eb17361d2417e410f821e030a4aac0c300da018427284df09b2042c6ae8dd3039e059c10c822f0b6e0d6c5f141cf9b822e82061c0c31b4e2d2406181531bce1364061804f0322059c00880091b4e073c4aa8b3b161e01cc4c08bdf09c2138c1758b6b96d62e3c0de8b8c971f0bf42258d66962700440048a77853601124c0c27f008925561798072839f1364061804f0322059c0088b0f039e35b45ef84e109c6369c175847909020ffc0a9895517362d324aac15305fa1d245a642fd89ae0bf44d2474987e62f5217ec9b9056226020e7c479161e12041ff84d5039e2e2c5b48bd31bee2f820e7c4d90186013c0c8816700221d2423c848107fe01cc17e8d31161e002423884d70996135426f8b131ae2011465c82ff12aa13040e781ff15d62b9c5618a7715da2a8424f83bd0866123c1888cc6962711e424083ff09ae2c4c5c48b8f17260d6c1f689a49627135c5898bdb13492c4e26584d509b20d6c1ae8b1317b626e44ac89bb084a108c27fc1cf09fe331a3a4cb3b1ada357239fc4d509b21d2439e81fb0e7d35b617a8072961f1364061804f03222c3c0b34d5d88f212041ff84d709aa2c8c59b839d1bea2cfa587c01b002202e210cc011001235b2061c4d709aa030c5bb8b0f1aba08645e284271b320e8c5b8cb2f04e600fc26b8dc5178e0a640228027004a355c6bb87728433135c26a84d903a22dc45c58b69037a257c280821917c12dc60e884d709b236646df8b7109ae13541d18d709b330bec6ee4d7186b6371c0de8b8e96e307445b84d5d961e2ddc23c848109b20ffc6ae8b2f178a2e1c5e1803907e6109c4b389ef06b6035c5e487791aae36640224d5d88f212041ff8b0f16ee030c26c81d11aba2e2c5b48bd3037a25626aecb0f16ee030c6e98d5305ea35725b3c4d9037a2d9c6d88dce9abb07445b88b8d173706f45b54b7189b2377a58dc4d91646378458d4b0f96ee030c26b84d517322e745c18b63037a277c1398219161d2db60128044961f135c26a8ba11ae214044d549df961e135c24084790996135426c8b9b07fe37e44ac89a5137626e40e7835d09fe37c24aac4d709b225544ef8b8f037a2db2061cb7116ee37440618df31aba2f1c14c8e0116a135765bb8d5d1ac72f7c14c8e0116a535760e88d5d04e6135c26c842713d60d6c5ab8d6305323802061c47909020ffc6f9803b09ca138c26c8dff178a2e1c5e18de907e6109c4f780d70ef2355c0614dff89ae13540e88e0513e214046ff4e0589ae13541d18dd383a2135426c842713ea14046e94e03884e378a6e8cb711bba0bd41c08bc703a237446b14ddd9c0609cc1798bdf17c60d6c6ee4e039c062f145f081d10a0227c2701ce03179207442138dd29c070d6c6f7842712cd34c6151841b1a6201126f9c4d7090211e426c8b23165e2ce40e8842713d60e746ae83ff1b9e2cda6e0c48108f22e6c1ff8df91b812dc65c18b2516e200ec27284e309ae120423c84d51be62d3c5cf804b004a3804151829907ee2f6c6e08ba1073e0c1402d80c381f6030c0214e01804a00ec0224df3890211e45cf8df305ea0bcc6fc8ba107fe37025dfc35b177d37fe1d18be09bfb2ebc2138b949bf7109c5cf4df987e62e0a6fbc501037a26ea4b3cb8709ae120423c83ff17860fcc57245b78b6e259a6fac50107e6) (ReplayFast.packedGroup 6 0x88a0c1c58d06bd06060c1818109f5173619880b08b8f048409e45c5819234220c4c46d0aa906160c484f70309170667a83d48b7f166c1af45bd85be0172120c241047e12322dcc51519c516de2bf85288a93152413a45b3801633a2297c4cd0a5d16be2668d288b5b125c67645a789b234322d1c4cd1a49165e26c8d0a8b2300ec67d442b899e10aa1b1c4d106c50d7e268835e87ab12441ea41b9892a06e20dbc495036d06ee24a81ba864f124c19341b5892a06d225dc48f0975074e26981d286cb13441b2436189a20d820eac4d303a90f5e24883d687a312441e843d389220f4a2c7c5cd0b8915ee2e685ac8a4b176c292454f8bb6153a287c5d30a1d15e62bd85788ad315ec2b4455f8af6157a2a9c57b0aa516362d385a28b07169c2cb457f8b4e16422b7c5bf0b6515ae2df858e8aa316fc2d7446d8bce11b22a2c56f0b7115062b7857e8a6317542a044dd8bc61372294c5e109b914962ec84dc8a47177c26e45138bba1372236c5c108d9000629480008a231494000450f8a460002286c0251a11142e01e8d9289ff12546c144cb89a2368a264c4cd1b09131e0278d10898b125c26344c3892e1322260c03f19ad017e025805e80bb012c02e43e189320f8215ec05105790b0602882c0829f00f40a74167809e059a0b1c04f02c511c626a8512884b1354288442389aa14320f1c4d903c50f9e26a850a87cb135428743e3892e13021b6c4d706d90dbe26b836e86e3135c1b8436b89ae0daa141c03f050502e601d80b8809300e4024405b8096016a02cc04b00b10f7e24c83de873b12641f3437389320f8a1aec49907c90bf624b84c28513125c26241e989b207a20f2c4d903c9078626c81e081d3013407440ed809a03b2143c4d706e50a1601f828484e700fc14340ab855a02aa116c24319e1086628b84fa81f316fc2a840b7807602da07bc0f909f203da10bc0f31881054628f81f11979051e01f8288818736dc0618146829b07440a38205018715142e3856a8157010c6d68043032a139427184d509b2087c69a806102a2369c05580fd00122c5411680c30287050c28140c3808634d40ca84d509b2087c0a88061015600246d38b15045a135c0618043032a135426c821f021a085c0a641518432054426b883e845b120423c83f714ee0ffa0a8c2190a06010c0ca84d509b2054210cc043042e109c5cb4203870e22ba0a8c21f021a085c5df414d977e2dd20a1c4d709aa050c6f184d501ae372c3be414395d603be2278ae4818711346f5404580523422021c0451776030c0218045165a137c272822d029a34b4083814301dd053669b807f019a08620a1c4df09c60ebc26a84d917720cb41d38a0f13c207ec565412d807a006c0a640ef808603bc06140458186010c23c84df09ca08c4594812d007211c40228bb7054613040e340ef9a6e2d92021c0430186050c5e280d51b2a03ba0a1c043032600f406180d5090211e42818d9302a2002400f8143008a080c66b82a307e9080e0618043007a364c00d8d2d020e34dc06a850309b2138c26a84df0762080c5b48be1074e0cb44cb89e103fe2b2a101cd951bf5050e0218d951672109c592410f809a041c6b640ab89b2366a021c0c301562f14597812d0072013427284e309ae1364021810f1b4e06440b3801b01da04040648bba821f0354077cdbd0a0502ae061810f025a00e402684e509c6135c26c80430156369c0c88167003603b40808d8b034502ae061810f09ca137c055822f01de050a096c0270259050e01c8d3709ca13840d2818d1b020094066804281df013426b84d903460bf403680ee8157043c01c847108f2137c10c80c906ba04b402282a3098202ac0e3412d809a139427184d709b2363a055c10f04320884240848506ba050c09680bb019200e469b80d50a060134241839d004a011466d8299049a008403a820317162da40de80aa840736c413980ab815614c42e3856b089a080a1cec4e509c613840c68101033e01b46a04143821e08640648471090213840148d5119b60f7c02684e509c6135c26c81410286006c0bd8d8c86bb03542818dfb17bd0bf627284e303460694036817b02023502139c1bd084e2e0a10cc039009a139427184d709b2010c69d8007004e3632087c0d50a062ce421387448187030c6ca810f16ed073e01e85bc821f043c5d4810f175e043c061803d1652073c17e81d104e60864061810f1652073c17e81d104e6074401e848108f2011415183f51c050bf66ca8b94839f043c26f84e50462073c27184d709aa36ca139c4e309ae138426c8027004a355c0158d7705da1d343a782b10e95043e0618273021e2cba139c0c305fa2ce4087c10f1b6a09ca17ec27301860bf46da810f8326365427284e1033e361c087818c85fb36546ec8b2484e7030c6ca803d04e62cbc5e28b9917920d6c2138b71178627b42c685c70b062d44012804505160ca44f3427384e62f7c0618b39021e2d4a139c0c3073a064c6ca84e509c2361c17e810f031a067a087c193007a120423c8025008a0a8c14c83f502a1030e08780c316e5043e08780c31751059601c80290089043e0618baf021e01b403084df09ca030c11884d9084a0e0408584ff02ca09cc2db835d09aa13645c28b111b5e108c4b58ccd099611344af44cb8b6e135406b81fb0e7e015c4c344238b6e))) (q (ReplayFast.packedGroup 6 0x554028804d0d8e0dd41b8847d051117e60318061009e1a3464a45f383ee193c31f860a8383070404f865d0be6055436e45ed838217b432e8621035a134c35b84930bf2194c21d86dd0c1e2e5437081f717b61a1436c86a3896a108a344c41307bd1a1625683bd198d195e0fb84228ca70144026830f06262604364460f892618060d681ff172917e60328309013e07042f6865d009e1b740aa8c968bdb17b40f9851d013e018c03082890962194a2f6c6850c1e17b4342809f0c020194030804d0d720e6c34445ed813e195c2f685f88caf1a1432b84b10d721af41c286c08d1b338c10f46858d0a147403280610d1a12c4351839b07cd1a8e0f9804b009a0de407e468d83e6027c28e806300c2194a342c621013e01940318061009a18041cd86570962087c3468c87194e07fc34280d70c291a3634686c5070e1b2a346c38307121b5a344c0d7190d195e04f85f88c9f018c31dc0171a8d180628e809f0bda0a222fcc51d051117b6032806100a2013423e84b107420a1a0e0c1c1013e17b40aa85f38096013c62e45ed8c9e1b4435a81c10c9e027c2f6860100a2012c02686570d56110462785f30bf20dbc36f868d0c75195e28f834d0d46195618283b48ca7087c117416d89ba154c0b646018382193c2f6809f0096013c0268c5d0c02313a2f6c63f0bda1a222f8c37f05d517b60d6848f09a601940318061001a012c02680f7137202442f681b70abe137422085f08c9f0d2419e86ae8c770e042d74609873610920e0c09f0ca60704304804b002a001432780a5013630e20e0c63f0692195a04fcbe3013e19240e086230c76194c19b86548c7718ec310460b975e182a31dcba100c6005c6a382250096013431d80f70c16181a31dc091175e01940318061001a013431f89b9178e1aa431d460b8bea2e640e8860a974307c4025804f031606142228bc88d4f10242518cc48d030f4c33ec5510ab519be0d481b68cd7012c02680f683830704311463f83e62e7a306c4090c7d182e025804d17c22e62300c1550be60dd45d045ff8ab213fa0e0c09f0c9207045d786070bea055432245fd87760f4a2fcc051009a0e341b745f597aa012c02780f3186917ce5e286128be310d435541c183e601940318061001a012c0268b9f01ee26e404885ed19c2157c35384d3091e07022f6c66f0692199a04fc1c31896027a0e0c44109b902a6158835e813f070c054809f0bea19f419c8680815302a40e085f3013617e20e0c097012a199a054c5ed0c160264306409f8be200540e18005013e2f8c027804d0bf21a5433381ad036e15542b086af095e02a433581c08be3181c31180150386001404f8063002e351c5f185f10bfa06b4027804d0c0206dc2aa85ff0cd602a40de86b901ae31b2335cc6b03a231a2300c04d0cd619a406b80a918d117fe0d685610aca075406b86b9095e346a2fec1ad009a17cc2ff81b701ae15546348c6d0aca06f40ea45f1802a070c002809f00c634240308051009a18041b785fd071a087c2f883390d8207fc5fa460186ea17f62fe860106721af22fec333069617f22ccc55f0b31312e0258015000a013405180f69893001400b813c97c32f840de8c4897c7018400a80b897c3012c0268c4a97b7147428c8bda97bf257c0c64bdb8d2207fc3704bd78a4615441e84bd58096013c0268c4c8d1b1a340ff86de8d0b1b2c0ff868497a7062c03181a29793001400b8140978f10bc21c86aa978b035c3634bc389a614925dfc42f0876196a5cac4d317292e66025804d173231422e8c55f0ba12eee18582ea977306ac6794baf802a00140524ba9870a0d82354c1ad091e134c1a48cf30ccd1a9e35483490d4d2e8635a83490da12e7e025804d06fa03f25cec0f318b12e6e031819e8ba3174425d4b9981e630ea5cbc03100b92e5621a81550bae15940e94129825204ac2464b9389da139c26f81af091a04ac6824b8f80ba07d402d4b8d805a05d402e4b67886e2d9a5c5c31306c12e261dd83d48b9f14b42e74b87809e06640394b8580ee01ec617408b811634aa5c1c03707ba05025bbc51707cd2dd61ae8443088a017a5b9c103010a02e25b8c10503ba066410a4b6d86fe015c0804b6b8f6e10243d84b698466179c1da4b6787720f4a5b2c5ab07a52d8e1be83ae814f147427d40a1814e001c0504b5783320872138c1c3051109a6134800b04e12d4e291852d08a92d4611e826a969f06a42af81b4969b12241ae4b498b0614a25a3c5230ade10aa11fc48707c20f7c01b823f04d52c6e0fb81e296270de4073836c9623069c0db4b0f878e008253bc38506c5283e21c82c893e30f1c1e2802093df07b427d49ed877610aa4f3c31306c9277e0cc81dd1af5272e003813c93730dfc0f98073009603f24c0c37706e125be018805a92d70afc161823d19cd259e019814084f70cc413d8cff0161257e24c814092b70df40804959804a016a4aac04d07220e34039800f01d10ece22382ec875b0ecc27583ac915f00ac66e477d805a028a123c35907350916123824509191dee0ca8779844a068a141c2f305051d3e11484fa8e9b348c111474b800e34222e2c0270b891d2606380448e8b06540d1473f841201ca2f3c195021a35b22f1c07d0171178617d81468bbf0bec13945dd85f60a022edc1ab03a5176617982808bab06d42e9c5570ae6) (q (ReplayFast.packedGroup 6 0x16c624a8bb88b430c9c22cc5830b61115e680845708b210ac2d083649a03175c5a3859b1a01379e66489e6825712d41ff411f8256047c1f04de382ce007c1614de19b8e245a6efc337069a291a6eec3491bb30cdc5634dd584c2196a6e9c1fd11c1366e1058d9a9acf13346b34dd1866e1db26e7c5c90975372e5868ae9099a36fa6e3c44d123531a629285130b92345463484ba9b6f10441e18db69b8b0ee4201843717ad2d462088b509b832d241934dbf999236b26decab71b730ccc56a4db789660fd26dac44f145536ce2278ab09b6332cc5494daf867a0d4c51a4dad8626183a6d5cd53066a247a6d3cd150b3d369600581408bc7178c0684da3881233126cdc5190849029e24b80a69b3306a43424d9588962aca6c9c11f06b9363e1ff83f7082a0a026c6c0690041362e20a83f69b130d1c1998a469b0b098c1774d77892a2b3456a899b086e13346bb4d83928e13244924d8184ce04ec1ae4d7b891e124c48c4d778a2634543374d718812359e29285c91afd358e1998ad2968f133c5a3466184da198252fc3470692297a34dc26d0d3535762488d348d53102c3544a3b95220cec51d4d57947a0cec5494d53868e0ccc47b4d4f852e0ffc20c4d4389620f92524c34706920ccc5244d41978a1c54386c33d0e1934d626784311a6934ee23581b69a6b0eec5a34cad886e2c0263fcc7f074e32b2472c49d09462392698c3491a530ccc4934d25899a133c4a34c7f864a0e9c63f4d23886e10bc49f4be388062f8a360c37d0d81016626c80588dbb13bc36e4955820e255264bc431192d1aa621886a899ff0de467f439f820e0e7a628c37f18a12e262188b8896cf100c5b34d1b83fa168a2cbc1eb0b2d03b626b84d901da0074075806f058604140214bed8a2a2fb268cc02519bd344628a8d189a1b0174004800b02c601c415e4d0b89ea13a41f3842508fa07741b64d0188ce0d9267fc0e706dd33ee27b84f519e3039c1b6848b1a0933b60ee823099d31254269852282df04d40b74ce388220f8a66ec5230ad60b2266dc20b0845335e0c98dc8999f006c0038140829f04740a74cbd89120fea65ac23504ed178e05b85e301a5052e08d814a9963145c1f24ca78066029264bc257171132562178439086e29f2643c43b115131762058c5c95ff102c203840f15fd32166428a5d08962982642c44f089a2962636c7ff18bb103c4294a5b8806102c2048a5a94ab295c2028a5498530f2c010421f843e08740f58d04898f0494263439f85f20d9c1cf4c238e421cc409a87229447308c50183371445308e199833d14113076084821c981f0ce419f8345154d1aee21e83d08d5b1aec358833d0d591aee1a483370d7530360d48cc698170fcc0a44bfb86fe04025fbc13d06b90cc619880ac97df032c2f74bc783de03ea5a8c3c307bd1d3e115874e8aeb055465a432d8abe06ea16ec4bb0aea06da136c26d007e00ec01c82dd17f60cb431942dd865218ca136cbd5007e00e41368c2100720a2c1468c1b05ba147c5a88c0c85bb0ed4009800306f609aa136c03f007600e41368c1317ee034462e426d851601ac136830685b70a34605426d97aa0b6c13682dd007e00e459a828d16610b7616e8069007e00e45e38bef0756302c11481a297df00e401f82e117dd2f1e01d8039051a2f1c5fc4bed89620f8a16ec06b00ce354a136c28b04da0b7416f8bd505b600e4607803d075608a45f6403d807200f459445d18ba219ba607c06903460b7c01c8bec84db004c001849904d90b6e1458069007e00e4611828d1852307416d83af0a3e068c60742db8026000c16d826a98d701a40cf403d80d600f401c80131bca2ce60558b3898d3117c0db4c5d817e0cbc2fd4c59851e306a1fec3c307c10fe61fe847b07f131560798c5498a3111c02b82ee989f155c0da4beb97d203cc5f54c4d801e000c05d80a3175d2e860f78ba0975f00e45d74c4b888a340a5fac44509f517560d485d497e706240da4be396ce2f8633e81b497bf01ac03383a097b701ac20b830a97ab18cc31c83330c612f1e1978632978b02fc5fb4baf97e600ec01c80bd17ed17ae0078003014515e60fe85a3044615e42f54b6d83ea2db25d0c37901ce03ea5a8c069034526e60f582308ebf0de427d4739888a0e72370c03f007a1b7e1e183fa8dbb13cc5ef46d9822e0522023c025008d016602c805d0d9707bc667424b84961232364c08901711b16019835c8d8307d407e895b00fe34aa35fc2ad06dd16862b785a08d7b1af435f86e701321d7a35fc09501361c4235ec7030e72025c48946b9807600e406546b789b207ac27d46b5896a0f9a357c51f1a011aae01380468d530954346c3bb07a11a261be83b08cbf13dc27a80fd0cbb03ec016805c8cb70f0c34446598afe16c2329c3e107be00dc5a846158882184e291856b0599183e1c2835e8b6f16dc658460b83ea111c02b818a84cb0974132802080bf00c402f45ff892a17fa2fcc643089619122f9c4050c8517b625982fd8a3a0bf20e0c5131a2a06d206bc623013e18842f6851f0382035c144865b096612c432c84510cbd035e04f851f0c7e018c030804f01ae184c0aa82890962087c30a81ff1929035e04f851f00ca018402685f306b2035c14484b10746321c2fc81550d7e0e2436f45f9809e013464245f3813e147c5f185f30bf2) (ReplayFast.packedGroup 6 0x60c127844305aa09842958d8906a5160e1a38a6086a713643b18a3d06a62ad40888dca8a57125455288c515f61dd421d84cd0b050b5e0c1823d00a207bc16b8d9b14b2297c70582c1057a039c6788cfb00e2345c2638163023e38ac0fb8d01080214ac6ee885c8a57281c55a8e590a55297e24c844304c21b2c28a8a5f147a0d4c55a4a5996220b5e0c1823d0b2a110c1308e3305ae29646438df188760d1c4484a599a0e126422186cb04c229646f8851d14bd37c611e82c300e2341c24c84430d96098429081a11b6e37c26dfcdbf11a537c61678495055a37c45308b09176a38462038b529be313342eb859b1b5a0d1c5254a59956e28f41a98e4a85af060c11e8595092a2bec26682d68b2b0b041bc8d0d19e10b5e462843b154a07bc12782ad08860b5416b8e3315b60c4c28985d70b2a166c6f883268307060c52c8d9b1622337439a81110666284a6dcc111145933763b18111140d2c465528dd91c562be252cc183092a0ab45888a5915a236e43b6c89b092a0ab426685130a5234542bf876d01360b2433789828edb0ccc3b64ad191362adc53384cd19b929665888a59190e10ec19988b294b32c446de8b1114b238442218e2d16a20ccc2278ad09c23110c55b8ab516a236ca6e5ce1f140d2c460c18aa515f61dd424a88c5087613342898d150136233e33789ae830707bc0c188cf06f2039c1b684870916169c67d835c919f233c7158b11190e10ec1a488d0962338ac4678495055a2c4472b8ae896230d245884db18122035407d4b11892a0ab454e84d113cf175c2cd8db0919f366c0f7849500a20ab45528adb118a2884268843b0bae14942cd857313ce035446782bf00e2384468b48cf9b3612542898d15144207bc1bf8cd303ee03ec58881e28307060c152c37919e234342218e328307060c15288cf1136341c24a82ad1d4612547258dcb1b6e3a92725cab51b6e36ca467c18303de126426c844306fe13ec72588cf0a3a3aa621d88d0919f3a9c46785209d4f10ec46948cf96a210ec22788ce9c970ab4753851d1c962ad2753c495055a14845a88ea31d4b125426685d70b3636cc6d680ee854b060c7528d07057e226c1524ea594b20d246434a59892a29641a48ab694b3110c6b3840514b20d246ea8ab0854b0bc41524ea3956e291e5758313148d060e24a82ad15b6231421d81829d4307bc4d78e9f9cde03ea74ec4cd0b6d2d565aa85b694b31004207840507be0f0c52c418383062b1a1eac4d1092a291c2898467062a15ec56688b3026a0f5274dc1f70baa26ba44dc4390876226a0c1c31509a22bec2948389030538ae28a8e2a919710ec21b88ca9d33127425189be948f1344294858d1966183c56a42a5867a291c1528ad49d2f04d42ea4d7f9afe313e66285c908d2313a74ac45f17c1395e2688e569c3304d470c4e939cd626ba748c1f70a55395e2eb859b1cad291e19e8353148d3a3e18a835e9c030e147004e8d83fa1322745ccdf01a13a2609a87929d0f22fc71289a89d0b26a450e81fd15d93a0e1c28d1a9d0304d47354e7f826a1e6a73ec389070a2b2273dc4cf0a2539e668281e30332058a73bc47f03c539d60f28153168d39ce06a8e7183ee0792737c0910cdd2c460488b109cdb0cf45494e6b892a3862734c1fd19a5364e6c981629ccf0c54450452b8a5612ea732ccb31529398e09a8e6183fa175272fccb3152d397618a8a949cb732cc4864e59893e12845684e5795f22b4c6598ae89cab04d43c34e5399ea1a326dfc4cd092622f46df88c49ca313342498a791b7e29d2727c4cd09262b846df8aee9c9b0eec2678493181a21ea6c9c3c71b2539162af8e449c97124c1a48dca8d9713643654e49886a14a2723c3891589391622f81b49c871004704c1351c113906237847307e9342e074821d03c933ee6858cfa9c7f00242854e21899e388271ec1a9095a11b271dc431086a21b2587c39d07c2099c5874e399c46264271bcdf3154519f633e81ba9c6b0cf44864e3383de0ddc073836d090e122c2d3835d05ae03f2718c4890b4d38be19b834d1489386e26c81ef01ce386a716cd6315f124de22889369c5712c41f34e2997c20f52713c33713310a9624a84cd0a4a17246bf84010549389609a8e23835206d2710c2570866124c2db4cf186f207bc678424b8492092a196c32d09b9387e0f580a69c3b0cdc1a48ac4913310c444c4865886a10cc4324d0d9a1a07bc07380fc9c370db423a84fa9c332d3c26e4a7d94fa10fc21e889a94fb232c2208a7c913310d421988988eb70cf43ad4e178352383a70ac337123d160e04d852908c606dc2c18e1388d60c9a708c1f70445383e09781b49c1b11fc2cb455d85e20af2231c55d0abe160c26e8463064d34ee69d83269ba7374c4a34e0b84860bdc15e4769866e1da2704c4cf077610c467a83d2811b09240468cf9058527be26c89ee9c0f12cc1ff4e05894e0e242974e0385860bc41774e01870e2af24a0c48f092225026ffc5151a851a9613686a48d4309b43504dfd8322059a6f1c06d00de378a6fdc01d0016028a6fcc3110b1d37de1308c509ae313346b84def802637ba6fac4970a3613ea6f9c33d152127b621889ec9be3279c04880d501fd37be03582c29bd3145c35a4dcf8a320f9a68ec4cf077a127c2e18dce9a0312d41e183fe8bb734742ed4bb989a6)))) (q (q (ReplayFast.packedGroup 6 0x1004048886f0b4d03660f7844101b2202416588250562125426885130ace3454294858d0afe0c5c0d484a3036a12ec09785110802093c1b9839d08f61b1427480d506c60e041f343178562125426885290b1a32cc4c442cb901203642208825056220a424a81ef0855036622084d1092a0a2c07883cd039a22945528a63056214a4289857f0b1a34544c681a9094606dc0da8133026201e418b83190a1e15f412c82ca80f313442c78cbb077e01e406c4b8b832208c229dc38106bd144615882c681b3036429d851088832e2c220843311512e2e53384351129241e6648b8a90df13d407d486590ca241c4374ba9862632ea5a6c4d1099e2b6a2d3c6c50b4e0f821a9c4cf06a529e61898ba8912f29e42198435112d29e653c8441118929661e383c50e1504860f786c508860f7c1f0825f02421c2a528c42f190d292626884cf153928e61bf84430016014c1338cae8da736cc55b46cd8352128c0df46c589120f1c73c450783de078c0f28357035e141a175c37f0886126426c848d14b206c467c82c305d6012c68080670d0f01a410e450581462f1a08fcadd06262a9a067c46706fe110c0f780cf01ce19dc08f850903c6079424584890362013c1b8850500a6099c36280fe823f07bc06780e70cee1b0c1bf84430742019403582b705f61a1c4c0825f04c2099c23e848709160c740108d05098e047c1ff841e8d8701842ca468785ea0adc1724677888638cc67f4675809601440328bba819f033c130822686af01340068d76844f089c5248daf06ad19c601c80d08ccb047c28345f79a020782113c2271c5e17da283cd8d0e15089e5478aa7068228e20b0c04d002e39e2067c443044e2fdc06781610cda19d41a48664819f110c0678bf70a9e089c25b8bc50cee113c33840cf86fe110c28380ce844f119c1bf8443044e1464361854f17ee32bc0b08053001e1a1c36680a303922ebc2fd833d0c051b3601d8039038e0342361c22706fe110c283cd930a0d17de52883351591141e5fb816188ce0dfc22181ef195e2f14025805308fe141c0b081e0844f119c1bf8443019e153c2908bf7195e014c11384b7178a003c34380a303962ebc2fd83330bed089e2218bf706fe32bc025805302c239642a7846703de12dc5e28a59007200ec068822703c204f45a64687892a1b4c35886c30d9e1a1c36683130352101468e4bc586fe110c6578e590096014c52c870a86af2a5419d8a3e819f033c2218bf6819f0d5c06784670a420dfc22181ef195e012c029804702c2364c3858d010036078405a8227149235021abc44317ee033c233852106fe110c0f78caf0096014c02381611b261c2c680801b03c202d41ab8227178a1c7a6c9c06b1bde0c2c17241619b2601a40b0870a9cb307bc243848b063e0d7407185a6819f110c0678bf7803e002c1e28bf6819f119c290837f088607bc657804b00a63964172830b00d601c4037870b1a02364c00d83c703c2341405c83df06ba089c07a8d51019d3966221837f195e014c025846703de37bc161870b1a0201c4037801b1b2602e40f08d05044e03d468c80ce9caf251c1c289309ca3082c6884e4f857e392e17c8e2a9c63249419f87049c3f134426789309c17128c25088dc9c070e0c4934dd585f20e826e5cdcb126a0e0c4944dcb870e0e1448e4dbf927236e6226893c9b1b01a40b149078882241a6bbc1e303ca013c6804a4599e2125452289fc99bb013402781e4948b11ac0d48cdc8e1707bc680802101c639e21abc70b068a0d5c522470b8e160d0438b4d01835e06c40104cf383c611fc58d49fd892a33ca1b2c4d10bae166c265836513fa0ac45094cf189a2133c5744cdd935226744c289bd19830e0c6664caf9c060bb25c9c19102c52d5623f84229637146466d4b118942128c4cb450581ce07bc23382b90a0a14245c98d8d1a2d2b4628c820b07c929de11e82bc94bf0ac42154a59893213640d783c70919291e2178ea693cf10bc21d88bc919f10bc754489b913610cc21a889c913723442208a868eeb10bc44d476d870e28323aac0d503c5183e1ef8e3107391656036810d1a2d153e2218dd488cf126422186ca88bb04bc711899e8857133c2eb859b0a4615bc1c28a770c1e0354233845d085614bc0a98e7087ab048c09e4353899a134457542d5892a33020c1c52b036d017e02f818305aa0f542ca82491626017c46582ad06a6153c72782571ca1153e581825715110f561bf818300be0b540f783d501ce03ec04883331aed0f56156805f1196060c16a8dbf092a0f54523452b812203ea1eac495099a393c28985d7026a34542cd8dad1c46269a1a9c05f11960ab41a983d515d50d4e24a84cd0bae166c6d6883e85af122c58d84c885ab232c24a88a9156e2aac09a82d706f233c416a8d0c85af133415689e715390b561bf88a903de039c678836d1526054c24581e303ee13242f4854f195d060e02f88cb118a2bec57784cd026a3a4a02fc495055a060c127823d05ae017c6cd82d506a6226c15e8cdd00e20bc40d08e2b0a561d5c5da85b68a570d246dc43539b36093c1308cdd1be212541a9809b08c6026c337834712ed0d4e1a3875485ab093c24a8aa5118a1dd421d809b08c6233a02fc2d7030608f41278495055a0b5444d805f057a0bc41a98ad10eda2d54544435395f63a7453c42d585ae) (q (ReplayFast.packedGroup 6 0x39dc203445d8386130a175c51d08ce0bac28e84b307c50fae0c180ef0afa105c2088e5107d61134225885a87d71b4c1a38c8485d711342258a8481df060c0778bed0afa060c077851508ce105c200849505d6133c3ba8b5285d736246ab42c7806203fa133ca93067e1c4a11fc495099e044e68881f719a503be0f782eb01de0de407382a50d862f54090850509160dc4028865f047d03be175857d01de099c1f5844d10860f0c226849506a61dd4294858d09ba157c0f78113056216dc659824f08ba0dca089c987058e0354089426781de0d4c1758267089a36546f584950eea14a42c684dd0abe07bc2258a851376172c5d444ad84ca0f7a133c0ef05d615f40f784431472099c02680df095a09845fb83df0cca122452c868703c112b62178353092a160c2568a4f1c222b9a256c3531472099c217804d095a160c12f80e301be110c2d384891a020f84341812f1cd5169e1a98443147219940f781e1043a01a4587812f1cd611444d24583892a14942dd844d0b060c4c1a389791b3229722c1cab3115a171c52044ad94720dfc2218d9314b20f7a089c4cb14e62ea454b40ef86a60bac2be818301de0fac3ba84ad022628ba256c4950a52163429285e909660f0c2c180d5080f125426e855f03de101c27483e2880f169c1f081a71c1d0fae0c184b30dc20f0c221837f1472153c1f083df0cea097c385811d07ed03be1a98495080e1dd429284dd0a5216ec2af858d0da603bc5848aeb137e12b4189845507d63032077c1ef01de35942e5c0d50d8a0b1a203c4431472099c06a85cb009a19dc20345cb94a2291c4f3838514f2172c4324267888607bc13340ef94f203ba33bc26107be194e5ea8a58880f0d4c29285290b761634369867714f2298458484070ca519de5728a4b117a171e2038cb68b07160c53c8a1b134e3a3455f4583953a281c74189908a0f14142458dd506e10bae17587750b06133c20084950a4a16ec2268cb70f390bae0c1841703de110c1bf867505d6039c33b86c50d862f7c28385c706ba097c68085048a0f0dfc02980fc8a0b34145ab81e285d71b5c51c818308ce12fc25e837f082e110c33a81ef0d8a171c1ae825f0a0e14142458d0117b60baa282c37f03de341473c81990036307474585048daf15f40c185830822100406a842f099e125436b85290b1a21bc3ce8a790f2121be26784950dab149436a46d7889a36522c1c183034a104420b8401092a160c3ba830d0dae0a941c08bb510dd160e0c18411082e15f424a86d30dae19dc1c08583113610ec3cc4583899a160a44dc411080221be29285bb0bd2194c432cd651a3636d236bc57d030610443698417080212541a986d71be2149236bc5e90daa22f444388d31d0621f236ac5bb196d1ac600d801f063d194e65b88d28afb060c2be8bed0a2a119c44b8495080221242678b528afb21342268848858f06a471181b7025e024443783e0847f1b14163823e862f112c57b42678c1e048412f806700d20874283425d889e2bd2090c37f088607bc307826104ce19d40904183819e060c48c8d311275060e0678183044f0d2471a4183862e033e03c80e703de060c16580cf044e09746b1844d06662b5a1e0c44d1381097655a844d1571089e57c844d15f9033e03c8183019e09740f780e705961dd41bc8349092a089c26785131a2a113474f8994844f2adc4c884cd044d097603c81ef01ce060c12e82cb841633ca12ec1ef00f20de407380cf0eea097424a86c50782133c29285130b92345422689b30daa1b5c0d484a3059612ec0da834d035e06c4200812f14a609941b943c1892a2bec26685131a2a3a8212ec07901ce060c55280d9089a2aa20c1c0cf03de01e4073818311360f041bc825d0afa133c1998227133915f606781ef00f2039c0c183c106f2358c12ec89b156a09744c9452b843a345a287c4cd099e2c321e0c183019e226c24a807901ce0de40f78af9099e144c68a8e9f1361060e03c80cf03060d243ba80e706f207bc19e8a9304ba26220c1c0cf03de01e41bc877501ce060c19b8ac7132e0976267822783520f020c1c1ef00f2039c28783791622089c3588a03151e26340d48c0f0e1e14ac12e84e903062d540f1418381ce0de40f781f7044615cc2ab818284bb07bc24c84d909f603ec284809d1aee09745fb452b81ce0de40f7836d091633ec2d381e308023a42287c1ef00f20de4067849909b2148427d842b81ce197a1e0c52b13f90a960738379054a0dba195c4cf0a4908fe329823f06e101e603c832b1266243c19b891c865701e41958919019e242449d8d7b062625147018ccc8657033c03c8d7b062e387c1958349077f219448082b10a52163472d432b8692245a18bce1512210b1e2d3860f035e06c413240d99c1a2c6a03cc0cf01b22104678889b092a14a42bf83171c5a01e440b82b1058e0c945224133835227f203cccf1062e38b418984951136144c68a85290b1a03c40e68a7b118e33344d88e23035204cc09889fd15920cac03c431799e2125444d85290b1a2a9c55a8a690562399206cc0d9062e0d8e1a4881c862f2a6419b8aba81b3033c11380d906920c5a18cc3c306e50c5e6ec8897101e0cdc58888b1092a134419b85290b1a0c4c2898d1501e207344cb81a9198e06d44fe83c1026601e2165c1ef092a144c2b384bb13fa) (ReplayFast.packedGroup 6 0x4d409988808c1f1244196460992520ccc48d45fd870a1db202fc06b00be172e07381ef05ae122c68285cb0d8614122e5c37901ce34341b742d786f2039c0f78b1306e21b0c6ea405f80f2017c131c42f1195017e131806b02520b5c0f780e70916141407381ef0252122c68284c702a6058423e831b090e12541bc807900de16541b78d8f055a017c5a383bd109d171e24580ee8b4f10c446542d783de039c035812909160b5c28242d9899e394a16bc0e703de01ac094848b1a0a054c0b08263092a0de42ca836f055a34d402f426380d601e46928263127e244c71d84930a4a17a403c894301ce07bc49082d7025103fe04e805301fd098e035807903de348c2488d2501ce04a423e848709160c6c682850502a6131c0378d8f04c605b4199886884c7246c48b8451122903be1bc80e703de0584282859501dd04a607381ef13022c4c15b86c3074103be16c836e80d7394403c849702521454365806b0afa03bc21685a70fda098c28a84970d9610b424a81128b4f169c3c4833b0f1d169e09a84950b8e102c22a85a716a5171e2c18135092a13742af8e230f7d03be70f842d01de23b40898493122503be07784911c3e044a2bec515092e1b2c1bf81ef01ce15f22d3c5bb08c22d922c1c4d1099e292a203c1a905ff04d45f085fc84fb32dc203822284c713442678ae083b3076468840ef91ce0d1c474406b8252145424b86cb085a01e4077806b01ce03545f68401092a34440fb8263107e1344294858d099620ca131c495099e334c1318787099e12547048529142216342654263892a22147048a18849b1254669406b8962145424b806b0d9503be3da81290a2a125c365842d00f2093406a80e7099e34440fb80ef0926334c3d1425b9992132a077c913121e2434433849109961634077424d8a2a125c09486cb096201ae2c185a700d6018403285c680d714540f7806b049a01b4108839b1a85093668b82130b8d01ae0d881af1c9601ac12d826319f101ae17f806b0912122c1bf82e700a6340413e824c8b8f0e6c71545a783de033a2c1c37f03de15f6296848b0aef260416cc2d901f914b61bf852d03de058473c8d0503c600440cc821300e514b61ca82b706dd117617f807288b30c9c22c868c861304d40e0412988ba0c2409480791475141e0da84010d011176184812900f2048422e8a3d0afa15dc296846108ca299c129858300f2136428a849703de141a2c1c8bd026a38a2296c4910a5915de28a849700f215da2bec49109a2245c296c5131a2a22a409a8e3888bb0c2403c81210afa117412984cf0922144c2bd852c8afb04a4184849111ea2fb4721888c88bb133c24885131a2a24044bd8e2511290c26094807906120d1c3ff43098242125c28a81ef09b211741848507107d15de0f784d90a0e24c2184c347099e124c2898d150af60c2412b852d877e1a32283c37905d5117624984d108ba0d1c4bb88911c3223f222ec34709a2124c29485130afe345418482570a210c2644589711c4a23ca11fc099026504a672884970a2a01e40f784d917da100420a844909f60de411f883f0612243c4518129153510ae0d48be28613124c09087ad085620ec2678308847f2fb4200818388ba20940908183047e112c48a445d89a22fb4200812109262d4a215c78b1c122042184c49304ae394a175c44909f50a9618a8cc0830728144748883025312447044121913229f2067c4d91cf2341400d801f063e04a2053c0fb0efa03f203cc0cf00f2244403c80cf0306245c6e3890d0676130c47a407980f2039c06782a5030624e433682eb014e24f40908411126d0bae2618dab11f50a9606782a506662492152c07901ce033c2678183054a2f540908401082e0baa152c18300f2033c05384c31aa5029e0f780e706f20a94361850703060de426c81ef0856029a077c4cf1c9101e6077830908ce145403c44078a5a15da184c0ef019e1dd40c18e1f061224e4495890312220c4c2498e510a2a101c47543099ca2387c3ba8309122e124c5a983bf88022fb2184ce4f1c3e1174487890105620efc5ee8bad061201c40d0445d8a2a12c422e844b19c624ba22ec7a70626124c22e44c3882e2fb222ecccd070238aa203c525199a15cc1c0822303ee350a1f5c5190c11099e0fb8d1081df033c133893901de101c133807901de105c06787751cae245c1f5845d06961c121f5c0cf122e124c4a3835311de14942f48d1b11c1099e1f580cf04cd0fae1f580cf1b7d0fae07783eb080f098451c844300f207bc20b860f07be013432943eb889a033c48d80cf09260c4c4858dcb19990bf617882be85d70d1c2498863086a1b52133c44d126903be06780ef11f636ac48840ef81de0d1c6f040ef91fe113447e40cf83de033c07783eb0a3a119c13380e706f20a941758e79178e002400d845d01450bae1bc80e703de122c23f81b106e20bf417c81c3057a002c05180fa84cf033c0778e51019e03bc28e846707d615f41758775080e1174133440786a6147426183e3093612cc6de840703523592261c333157d0bae1a982eb0afa125421985d70b36130c40e82b1089a397a261c4c3056232cc6d688368987113442142eb819e03bc1f5857d1ca21474233835305d62a24533898314ea12a40d48775080f0e14189849503de331c29785d7076e07dc2cd8a7901aa))) (q (ReplayFast.packedGroup 6 0x7662488cc8838316641934129826a04a20b6c50717d904a60d483bb06220622035c5bf0b51017e035805f00f22112035c05f092201ac462843f127204d40ec89af035204a40b68b4d038105b628e849700f20de422486b68253017c0358939135e231409a843f02522d340d48491038104a602f806b154a01ac02f81d9135e07bc07382cb15f612a4266893903521b3c2488ac702520c44243848b03c634140fb8209098e2e1c15b8cff07020bec2d18e070bd205b457a41d980be01ac4628939144207641758afb15b604d456383890cda26ba175c05f00d628844628939026a26bc13385d483b3076424b85cb00f213641bc81ef0a2a0baa0ecc05f00d6039c51088c5127204d40f781d90252122c74d81e283b3017c03588c503de039c49c81350a5a26bc0ec8e710ba90d7e1338222855b04d4101c1a917e501ae02f806b0406133c1dd8e51089a124456f82ad1191080e02f820300d60d941af844d11910d7e1af844d0776133c24882ad93662b2c156893c86bf24ac4d0835f1d2d0d962268a2486bf26840fe8ade855b04d40d48315031312bc0c48e228407017c24884cf08620eec0358203055a21ac45c887b11620c4c18bc60f0a250ab602f8431099e12445f684011c12044c475420389222a644888a8f131a080c18a82a5895e06a40c4427180a62fea101c8a51c4a263207fc37901ce07bc15c80ff1a0101ae1bc80e700be125c03c81ef00d6147416586b705ae1124243848b02c2078c6828e790412081c263801100e60adc67f82fb1c0e05ba035c0e703de080c16b848b02c2078c682819900d614aa0b7c44d062d01ae07381ef05ae122c68284c702a605841bc806b0636121c23e805f086201bc2ca8d8f06de0ab44f685b50aa605bc46484511185080e1bc849700f207bc26c851509f615f4224406b80be36e4218849100be15f45f689111206100412b82d880bf017c28e806b092e01e40f7820304e20d941af849509922b8456682a50851132603c820300d611341b2435f8b4e380428e886d127e0d7c21a81c3045e244c0fb84930a5d0d965678333155d080e02f807906ca1824264851d092e113410182a5885a1b2c53e4203889a1334248851d03de149428985e91a2a194c1c282a503ee10a4549834b04061c6a214c4cd0a4a17a41c282a503ee175c2cd851d099610a406a804f1716345a329c9a71c4a22f2264c0e703de01ac16b848b1a0a054c0f181f700be125c28e83790d6e10b430484cd06ca124429285e90992113416a88b28c130d94035807904e20d4c1318dbd0922148c07c8513077618243298333116e04d40b84653952e265418a860f835212bc2c74609958626ac55085fd835212bc6fc45c383de029a1b2c05f00d601e41b285c31b96197c248851d03de098c29781f7089a080c71845c380be0d9432f806b00f207bc07382d70916078c6828e79002208240fb84970a3a0de435b842d092211245c382b719fe0e04297436580d618221afc921067e1c0a138c05f0a3a01ac16b847d063a09c40f780e706f2029a152c4c90b46266a101c1c3045d05b61dc85c280bf017c03c816d040604840358353054a0d942fe8e010c1e0d7c0f7852514be17a468d89b48c1f04845368905094e125429781fd12fd17f65408b03159e250c18a8383092a33321b2cae3157a3804253892d092a14bc0fe89a2854b289c2268a28840701e40b6812100d6017c1a9820306ca124415283850bfa113445984a70a5e07f443e45fd854a0e1424881ef089a14942eb85e90b36346c4c188e1026a330c0a9899b0853132c73984c8854b1244214889f11a60a9445b4429892213742af84290bfa251c09a8e23137d17f624885d70b360ac46598e21152d10a648581351c46261a1b2c07900d6017c0b6812106a60d9433a844d126204d4735866486cb10a44604203824207bc248860f0bfa080c248844d1426129c18a83650a5e03540fb844f03c6079419d8a2b08fe12242638d8b13f1183e4ff8a17143e0a94517416d80f2098c0b6442989220d4c49a813509ba2d3c4d5416d885201e402f806b06a605b406a860f0ca601e403583530cee1134566467789961634294835f892a0d7a329c079089a2b82307cacf15c6132c2c68529092a250a214c16d01aa01ac02f83530852194c3074675889a22f2329c49100d60d4c32985d70b36132c53c844d1525194e035849106a614942f486531a36199622689a68ca70e1c2268abe8c1f124410185d70b36132c53c8a00885312440b680d500d6017c1a98429116e096c460442989220d4c28985d71a2a166c2148935099624a2214c1351c4626ac265899e8407113450d416d80f2098c03c805f00d6080c0b68e0106be125421485a7089a14bc0fe89b48b4f129c254899888531134513435f889a24fa0b6c35312862c0c4668acf15c612541c183150bae166c1af89b7092a12bc606842902d9080e03c85a700d6017c329866503de0d4c10181f703ca054c30781fd05aa113443e460f85aa1134443420380d6017c32984910c1e017c101852f094e12a443c4203870a080a307c60f0cc919b668d8d1f1c45183e09a81ef06fe0d4c07d80910c1d1996332866d089a374a336c44d11dd199632f8dcb092214ba32fc4a709522372329c06b00be194c30442d5826a0b52329c1ef06fe0d4c07d80910c1e) (q (ReplayFast.packedGroup 6 0x12bc47b4129899e1244330826d0cf604a434e435f8776133c02f8bed080215c413184910d36033c24581a708da0bfc1af890e819f12c424b81ef023e13240674665889a22b232fc05f06fa07bc26c80e701de03f41d582d319fd194e09a8d7e8ca309b4328460981ce0dc22dac011170d0e264de8a2d161a07f44688945137a3a5c51641d983b20d820b1c05f0a3e07bc10582310596037c31f837d09b207840c88163002216d422484fb08de0e222dac63f04b515f6073857d0b6917f6188882a8af3251c2bc88e08b5313342678ab68a5b095c2964577943a22fc4d48e851d2d132e0f7857681ff06c424581ef01ce03fc1b842a589220a9416b8513198e34542d484cb11a903fe07f80a6855b143c4558ab5132628242b78ab907760ab2152cac106220a922b7ccf1152a22ac55a8993153e0c542b745d599e212444998945124e238c16b83bb1b99172e09a878c8b87281c55b88a9122e398c4c845bf8776133c248891d11be23e418884af1a7a1aa22b8c305098d11b61c68b1286bf243447488db062a12bc236857106bd06261dd84cf146a25cc18a81888aef039c2bb4507917e24cc4d48a4d026a06a412a85068b6b017c1be81ef1cf203f4004805c8b5f07bc06f86c28b53129c254899c8b4f0df40f780e71c36078c682838b071e2e1a2ccc4b30b31168e28d837d16c60e8c18083b48b33146c2cac41507c5163628d86548afb07bc07381e3040e08240f7816100be039c73c801100e60adc1c58cfe8993017c28b84b108460844264456f87760622297c1ef0426037c0f1418989220622296c25514650a9624889a9054a3a1a264c0df03de058412d805e898f145c214c37d07690e2610581e10a2e08c40c88ad11ada0ed218bc21108490c3e32a889286130c4c73342d78626397216ac2110845096e28b82030d120e440394203860201ca08fc05f0a2e0df41c68cfb1c3501e61c4830e80bf047c03c820300be0c5c578420380f2047c12d8e1d1be5047e08f88490406096c08f84c708620b54452887b1172128c1898e4c85ab10c426782d51d022632101c7af023f080c08f825b0692245c2148991156e22a42668e8084070b5c12d8203034e154c21884cf09220c22263c4c704050f2674a83d286c70f24614430f862a14a4702858d03ee1d541b042d58862133c24881350a2634542bd84c88407080c12d881f066e20b2101c1ef04b6080c16b833d06c60b541c288b3093a1344248843f061d0d8e12d82d7040607bc16a83850aa6127421884d109220c3e09a852f0a2614a40fb8d150b1a078c0da80d508d60d8216bc25b00be15ba101c25b06c6096c16a849d099a047c24881ef01ce0b5c0f18d05061e14b419e83490aa6262454981350776080a296c0e700f2098c0a9852c8adf0cf4698890c8a5b07dc1bc852c8aa70cf41a488a08a5b13f426684910a4a148c2d785e90ade0e046c186bf13d9141e5f08b88831304d40d48188864f26fc740894685ab096c1a4811f1051096e08f805f00f2096c582844d1601096e02f811f0a1e0c9c12d88c7127604d473589b084b7017c08f825b11aa1134468425b823e096c0d3805f064e124428782d50612017c226894485ab069c248850f0612252212dc25b00be0c9c248811f0a1e07bc16a85070a5a2ba41c285250bae17a42cd8a7901aa078c4de81f70b4514b602f8327089a141e248850f129204d426e855f1c46270216ac50f03de039c6828153064e0b5469444cb929238944e044c7823e122c16b4327887e10c4468425b80be047c287825b12310ab609a84911c4a06a4254866d0aaa11b41c0830f1625096e4558135085239ac4c9411f823e01e4156825b062f2a8c19b8ac4855b096c03c811f0692208212dc11f00f2017c429411f855a07bc19382cb01ce096c5a68491023e2c4418b8ac7123e265c55d843107760d960d48d7c862f0c9c12d81ef0596039c1568337023f2d34248805f00f22be4564893b023e26c413183bb062d0ab60f783270596039c12d8b4d0922017c5528aa7114a2a3c54c898d07762c4418a82ad1221096e1b2834906ca0c9c0f782cb01ce0354248805f00f233c4698826304b622d470c899c84b70c446788491098e0eec12d8ae8898f144c294860f0b1a132c4d44365864e07bc16580e7092210a41b28e35149210a419e8491114238644c4436583de0b2c0738a4900be0d9454a4327864e017c26385070a5a376426784310922144c19b8d15116238944cb452d864e017c2638e150a0f017c42544c7954a2a9c4528911151e10a4296432780f2098c1938349064e124402f84c719e234a42898d150af60ccc56988b5026a13265c483250375131e283832700be07bc0738d31098e03e64de88d1035204d42ea80f90369131e02f83271a62124426783bb0a2634542bd84c7026a22d42fe887e898f017c0738379064e325c71189850d221a3c26384c9091603fc1b84507864e0d24193849100be285451688f10622133c21883bb0a26183c4b64429887e10c4454432780be0c9c28384288a5b04d41dd840909423312283c491067a243454988a108123822264c0e706f2131c0d885c2898f039c2964429892207bc54a88ab156a246421f84cf026a05ac1b2c0d501ce096c54f416b9326175471180f983ee156c0f280f902a605aa193ca2314010bae1a883370e2d) (ReplayFast.packedGroup 6 0x6d623481b48dab1b5440d83250e0a2f3c2f28be48e0b206c192870305420a8c5e647038932125c21046a58aee08c21e4c437079110fe21f86a48e030b7c4b746ff87722f5a16cc43105b11b863bb809b154d1b5e3b280990e751b5624c8497106a1b4e204882e8d9f0d4438c46c5892e1bc440d835110691b0e192881a8d7f133c1dd857c8d5307e4353c4d319a51a9609a83c883cf057c0f346a189a2144a34ec44507c1058e08381628d3713d427b80fc8d23007c00b8011001207bc2fb468f823a259a0e9c37506fa03a2012c02500b901ae18983bb04ae1aec158806a835b07fc0d681d281530c54054439d88860e72346c4f309e203ea03bc32f00ed1a1e20482d88d0b03cc62946838016337a340cc3d186630fc08b8549846a0a342a442bd82160af400e80b88c7718ec429840310b116d64298e7f0f6d11562da84548c771024202884e87ab00a41ea40ad8c7601ca03dc07b0159036e03d80da8cf707cc07e467786b203a2076c0ed163d19d611c82748ce3128c25089748cdb01bc183466585e229da330c029028204f422283de8cbf146c1da4197878610441f04125824a065c6a340a3804e028a17bc2f70486051a329c375071a0db21e4c65308b60f22329cc4f097519462478d668c53146c1f146099002112c40145d5885e10e440a45cf83de078c23b81e5009e1b2c2238d168b8f10e42db45c3813619ba0eac1ab03a916fe01d86708b7b33d435d45b58b9e12ea05ecc0107e6304a03bc0bd00ed062602b81888b1b0dec2c645af8a3e1a222d3c4471b01168e218868c8b3f146c5b140e586f20392282c4450a0911b6266846c8b1f12544a0432789b20c9a2bec495181915e6267868485d312cc67142e785d213d4173454987e615246054577833a01ca2b8c20f041a01ca2b7c517041a108a297c42f08722a1a295c04b00a20bb21b8c04d00a20dc2047c47d08fe023a1abc1ef00c2018c10e83568a0f07cc4ad4505878e04e41f044cb820203f403f8d96861f0c3c51844c98042038c6bb446d89a6133c4fa4459809a013c682440d89da0402203cd2b01f908f6028823c82c704340f140e581ca058a1c4c4fb1b3a03f21b2c03707bd0d860828d2a86bf006c4e54353807a03f4080804d064e01fc6bc8035008608f611e802085830b041e2823d06b901de03b80ac82b3109c0ac4327803e006c26b8d2b1a7e01bc6f28042863b39f4560838715b90c5e24a8d7a861f27dc0fc89c0855b03841b641b983720ab2169c1fb12990ad615a89c90f790b460d58b94806300c42de42b583fa07fc3ea426d84da18a2156c9cd03fe25b2152c0570be1096e0fd81fd12a5081e01a80a283b327140ff8962837307f40fd895c81070df46fa40818102020c246418986fe0eca0b5cbb116a5058e18e836c82c31eac19b87a882531f9419b87e681ff1f1419b87c281f3081c39f40138006004c01c803f04de0a9a03cc31b0579016603c805f06fa147c1d785af076a0c040f7805900be147c1058b5502c501661d180e70afa03f423b805305c20162067cceb12d60ad4677407980f2098c067849101f203fc0948d7111a504a624884cf07761994226887311022304251836481ff033c07f40f980f2098c067805f01fe04a42e1834d02c203e40b588fd07020c141d640f99d32098c07c416b8af223ba0b0c353064d04a6067812902c210241a6844d11fe101c4bc4161889a20a207fc05f06fa07bc26c80e701fa03fc17082d30c1233fc23a83aa8253017c09480cf09720c1407f805f06fa19542748305075a16bc0f78b9f074601c417c852b19d62dcc07a80cd838e033207cc4090ca5033e02f851706fa19541d780ef01f20e3426780cf02c20d3419b89751d0223da0b0c161081a0d044868407131105860c488f48253058409483bb15260d143894129825224344c481350d4d058619b83510e361c043848409080d04a625083450dfe04d46d140f981f20d3419b888e81f322841a0888c81df377c51e83411525033e067834d066e290a067ca8d068228da03cc263019e03e402f81ef09b201e407784e909ce03fc1d5865f09162c4a077c07900be0df40f784d902520c1435280ef091611dc30482d109f503be02f80ef0b4d01e61c483bb0a1e12440f78161055a15dc15281a70352270403c899c82c3143c2488927126617544a481a700f103fe02f837d03de039c0b0850509161824028852b00d203fa0b0c05f03de1b0c1d641298852017a08fc25505b103e602f851b03de0df426c8df5019e2d8c2d785a30b8e132a067c05f019e03e428b88ab06fa22d419a830e81f3033c02f85710ca2017c28b81ef0251033e131849103de033c08f8945137a28b4712855f01f2039c67884dc823f017c1af830502d6145c1be81ef09b2047c24581a708ee11b42ea84fb0a0e04d417082d7075e03f4080838101aa02441b08da70371047e02f84cf06be0c14352830102d6145c0f78161023e14bc12d82030a0e035418b82d7070207621afc4c700bd096e0f18e790b6a34120b5c1ef1232282409a816b01ce15ba067c05f0a2e07bc2b880cf0d4204a65b18b9f0b5e096c1088d10819f017c28b8bed080215c40f7837d09b237d41318491099e0eec1af8129019e122c0d3846d05fe16fc18983af076a0e0417080fd02020354048836108b2167c12a858f11b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c461d8501007201846f68c351aaa152c2a28c4308a6109c2608c40816302bc623800d00c230dc0ca85f2802b30dc0578c47001a00e40308ded0be630d40ca8c3b002a06f461c8c2d018e02da00acd550a8e15b42a1858b002a018406180dd029a02c410240dd844235542a1854d023607ec0a840c3802a01840618201016330bc0e68d2b06b20d9c6208237056502be6218109186d02260d1874f088e067a03ac30706f60c2a00ac0dd188a00540388157029230cc06e8c45024e30fc0448c2d00ea310c61b8147032202c461a853507e602ba0abc127187e0224303415182ae05a40d24015801e0054030807305ea310a0a5cb7113be146435a40dd81ba052461940dd811230b406e81bd02a230ea06ecc37024e30fc1f980dd0295054661b8127187e0fcc06e8779187103760938c3f011230b403a8191032a30d461d81bd01ba17320a5c127187e02246168075001e0054030807318860bd41788c4504f631020a4c01b0a1630da0a3c089185a003c00a80610bce30ec6ed81bd1865049e093812d85e6310a093c01d050216dc5f440dd8a66052a05bc061016d02260448c370322064c61a8c3301ba150c09383e91aa9049e06e8543011230dc0c98c33032230d408d8127181630fa093c08900e200740a340dd810a30bc0448c37032a30ec0c88c3503a2064c619811b00e201d400e854d0a72056c06e8427024d022600a800f00c201cc09680850112310c17a82f1050e2fa46178c4305e2310417a8c4506b60bcc61b814902120fe20a4cc3318860bcc61f83f31079049e1ac82c3188104261518cdf001622bc61e8d511862042461981170a92176461f4109854608e2057c527029501866218be9066214dc0a48c2d015e30fc14c8060815f02fc0938c33015e04240f4414997d230e41f88151188e049c6198749018e30c46848117001617b40a443f18a960cc62c4806102a2311c5f4812718660a2c14c829f187e30f41f88cb506520cbc1988c448bdb0fa41f88cd9187d01865f48cdf0016001c0b28151188e179439d8c3d00ce0184336871305221ffa0a8cbe9168a2d0c61b82a300de01b40cf81a3061605443364331821630b20f4c1bd187504260848105021a30b45c283311889049e5f4812500da351c09385ed187e07a43088c2c83d330d40848103021630ec61781e9188a074419487d884f314dc2c482788c2301b46a3811d186200246e48be919be17b461f832f188617941518c3d0632311c1e7882e8c1b05cc0cf4607865e30b22fcc109017117d614c868319b117ce01c80728983090c26045ed8012337c2dbc299188508e671f8cde846f08e411b8c3f187a0a540a245b1859e1992244c4cf09110c3e0fd87d6837306e418742ad86f20ab2244c4d109a627aa057c32f015d116619783d6873b00d405242d387ae125c169881f066e212a169c49706660cf441342cb9042214c10fc337105d086e0fe82d2842f26544ee81f91415069e4f2899f03f2285a0d0c7a31caa1fb20a2c02b19bd018e04d8e1313f90036006860d042e0e7410d8bbf09a2003424780630802101432285250ac616dc0a281a1042e0b1410f85b1001a134424785131a2a101420082cb0786193c0d342cb8d661a2c2e18610834f134424785131a2a0d640d384b507ed087e0f78458834f018c0308019002a0014027804d06ae087468581e909ee069c70783fc828b013410f81eb0e3611fc24482cb03ee113434986790db61b340a283f68b6f086c1ce864500c6188c0cf85b702aa18622dbc217056201440278c9288b32e7c02f439d8436003400280170802103c202862f027a110c1ce83fd04c21a7a10dc00d08b2111410b84d1091e086c2a7865b049e18bc32282b1086616da2d8c051009619cc33182b118bd11662f6862a842f012c00a8005009a085c04880a50c6e0de407e81ef03ea2efc2f9800d08b216c434a83370d2d116622c86668be7134c26786988bdb103c00645618812387222cc3370cd1085e322804b009a03dc3038217084e17d2228c42f0743026c4fe421b8be6003210bc0510096013410b8c56842b0df410c400d8c9200340328019028e003403280190802085428e85ac842b1164259845100ca018c0308051009a10045f683e304360e84275836f04291166006840108b2019400c84ed0b591166259806500c600640278017009a34142448d471b1d11460068065003219241408599028d087e0f58458815b111c668409f8876334a006c649013e018c03086270c4202b4303800d077e087432681fd173102b6335800d81221884313800d00c2019403180ad080218740d481b70aaa2fb42b0864d1a1e0fbc1fc8642842b018c0d186270c9a0854311409f8802087c04f85ed0bf1087e006806100ca018c20080ad009e013438d820b043e1cfc322864d08a2190a1c2cc55187d08560fd844d19421b441c286c681af018c03080d704291cfe23f8cbc8e7730c41e78c3c8e37013c02687168e33013c02681ed03c91c5e0f581e48e27110c58741b3803e00740d9470b88860f7a384c4cf08661492352c1f50d49086626a8218856f0adc1c5836a8e0b07b4676818a8dab111c0ce857704060adc67545a384ae168a362c09b0e491a366ed83f687af1eac36280910daa032c1eb8b730d191966744884487af206c04d872a859b10f4166865907ad) (q (ReplayFast.packedGroup 6 0x12b2093c003024d0d8e00183628bd7000c36a45bf80061a922c9c00313e1162e00185f68aef000c2bb4571800615c2229c00308a508f6001823c81f3000c07c42038006080a22ec00308b9160e0018d008a5b000c389437780062e1a087c003021d0aae0018d6c80e7000c03942a9800632e2010c003004109b63fc87ff086e1fec3df88030f4a0c4425786be80f30e34329807906dd08ce33686888457111c681400f8702003a114c44700ae0632033c2570c4100f601e84cd100d00fe1bb82ea807b160c00887fd0ff20ccc3fd403b947e14b452b401186ea004201cc38d16ed00461c68606801f134466540038006019c00781c30c05003e62685bf0bdd000e00780030bd5003e00185ef175e072c001c6470c36000c31e803b0072187c06584a3035202442c940038006019c01e85bf045608a400782ab0c720df415c8c6a8007000c00882330c8e00fc01c86ad0d7209b430d861f05520c140d4862d0872162a2c9c40905b9162e127861b0122162c31842ab869218c2119c1cb189a17ba008c401007600e400880cb0c8e186c048861f0c3a1742008c01117aa019c009c1cb04650046323800f0c620d442f740038c36187c323826d007e00ec01c84a303520aac2e485570b260a9c127800304c218c431684390b1617ec0488bee8007181425182ab0b92155c00180110c7a050471286170b3e004a302c4a3055617242ab86050b8618c2155c03f007212ec20082aa8467147c0f9823280cf019c301c5ef0c620ce431945fb813234ea2dec44b0f69019e033826c8b3f07d402b8447031d020e0fa84450105019e007861f00ce00ec01c81c70c3606a45ea85990b3e19042c680cb089e18b4048864b08720e344fe84d10c69003e01d8039001e000c052c0a50195087621e83b90b79019e3188c4d00ce16fc19b85fa80cf019c626803b00720344301406989660a22033c5b90c96187c312806900ce08740d181fd19310b6e16d8c08858f00d416346218922371230ec4a1094619fa24fc49f09461f32213c427036e11942358dc08aa7154c45883371149186632c87ae81e703cc00a461186ea0c7a275c60f1781002666f800909d5183e307840918d9183e62e880489d7351c0388280810b00a40428cde87b707b40f0439b894213aa0a7c4390d4d04b60a3812c810b02140a74279889e0182042c08504f2053a132c265073509e601482788747145c3514085810a047401481410786198213cc11d1a8902160228085029d09961d185170845023e19b83491059021608e860f052a047415080390c3200341ed826507ea09e404280c90c2102161508085011d09e62f2874904f104a609487f2810b17940428d8718e518462f282799b0e3272042c085052a17941458d87029e0fa46408ca300ee0cbc13c40858c32003408e80290072021430846198bca361c652461184ca0502307c029028118360d180710615181e28b83ae873b329c1ce835c8beb00bc0a045f3899a134c4fb45ed892a026c19645e780de0c2a2e6ce4715e516de10581eb03c1162e21381b68b131f243e883490f850a9627a84e907690a1e15282868b0f146410580c28b0310e42eb456d84020ffa16cc49105b115362478c688a97086c4e7441388260ff205fc0bf17e115260258184895b1414256454791ae1cf404d89508a8b151436b8097012a24622a2c7150dd6026c3834537892612543d44535885e299a293c437085e149a299c4a3130d149e5778b0106922aaa275c4a3093a267a264c31d15d90d4e26c835280b30f3402c44c18a3e2d8a15bc375056d0d5e00c8356840b145c10244639a9e108222bc4d108ad114e0f784c8884f124c231435389ca0d4a17fc43505fd103624a860e86af00141ab436986f61952046c36901190fe60198d2687e3032435543e586ce33ba1e8cc21051a306a1c7c37b08860c1413082e48337066c6e4435b80be0cc622386ca824f147c1be81f316d2049a10cc37b04310bae22389ee857312645fa42b3882a1312156c13517c50a96226844f160d0a1e585844b161909ee1bb84430572097c1764171997e05c213ac67d16cd09162518239891e364211bc78d06661e3a117c4950a4613742a8855f036a0f4a08fc431023d081625a839107cd0806122828083f7147c35b41e9896a0f920dec1f903fe27ea016c0fd005a03ea0cfc51308c20f420adc02d00b5056612d896482af0c7457e40b195fe02c20a8c38f0559053612b86ba828f303c0a3835106aa2a3a0a3cc0f028e2b220a4c30519cd051e607834b152904b6096871f0e2a0ccc38e412d825a0bac387412d86921c32093c51f03e608ba08dc44506b904662af843b09b904262688493120d037622382a4818707cc11840b789d61032058ca5b14a902be06581c4802b00545f44075860e01d418584470d5d0186225885e805700ac6844015815e311c00a83e907da30fc2fa8c42802b005462185e500c202c43408c308163310c00a8c3f015e311c2f28c3d051e08d413a85870a4e01846198c370162355461a40b183221832030c06119ae30da030c015015e0fe40308d87186d0186057801507f204940578c47188617946188015187e30f4147823504ea16042a6800d00c230d461b81191bb6064c1788c41033e05a40ac4015825a02bc623800d00c200546198ddb186d005661b8015188a) (ReplayFast.packedGroup 6 0x10c433e40cd80020d1407782590cfa133c2188239019a162a22fc2390942117c3168e0b07422622066c239097203342968e0a8b1712842478671023e2622296c0910a990966077825885bb013c0258bd281df14b43da81a901de128c00082dd0b131cd404d88248af7134c12245619a32063a077c57b0946000425d85c9068a14b42ab856109720334077457b8af614b46ee457b8a5a20922b6c4d304710e3e2bd85a285ef1dd412241498886153c130838f060a052417b8d5b054d13b600084cf085e08e2066c37d019a2dcc07d80f709da0da41d7810b171e001c05c45619cde1ed22acc4cf086209122a0c43710a114b621784cf00020912293c18d1bfa063a256c0470d560402228cc51047a037221ac435086621da1fac49107e9110624a870881af082c06b4429878a14b2207c51f085110161be865e87fb133c3da435389c60d4a1e2c3c50c91067e248819e87eb10c434342bd85f20af21dbc4951c790dce26985fe864333742c542af996e21e2152c63506921d6a02ac47d0ad900d60058055006a32ba096c3b50259098e1cd8238844f03540738ba9107905861be850700fe19ea000c00101fd00c626787ce800300042048821066e00c203cc1ef020100c63698001881e10140188001011d00c621788570a9e1752000c001081e089c2a7803106fa1344267866d0c6620fc073820500f100c611380010802123c0b0855903520f0c0db8e23012204bc18c83fd0d3a00c2113c001080a215c26786370c7206a42518401091e1374099855f01220c847118cc7025e0edc34e83e100620dca0b8c17b00b901f6068807d0bf1018e25187c4800305840008637080a1ccc42b87cd0352133c228400182e2103c2a7808f0002123c2ea8063044e13742af8e23025e0a94209422789a2133c3198011107d018e20781710a9e175424784010e4a1f0c3e784cf1692018a10fc51f076905c6204882110a21cc43e5862b0136034e2678132801b147c1b44001881e12b40008405001a245419b8922801b1ed4267840f01a600343ba848f043e098c0978227066e05c4433422782e221a2000c405044e00043b083370ed5000620780d30002089c316800d0eea123c10f801104c604bc711855f09ba13442678772844f18f420780d3000200343ba821f0022098c097822709a2133c5248337157d089e24785130a5217b468a857f1c46089a131c3c3096a10041fa42278f9e25ec4c581318562283a031c5ed0cc2018a000c0010127089c3d74001801a034c131809300021ca2049c4cf1cda2a92000c40f080a1f0c20487750516123c2948133088215fc0118093025e149c4538ab114ca04c41648615055e0002293c401081e12d42b083c307eb0c6414983f484c700343ba8349066e098c31a809b02660962131c4cf158d096625c8588800300042a0825881a7034c2078263060a149a131c161080a00343ba80d30802098c3278655089a37443b146558ee20cdc3b3464f8c9e133426785a9066e2b52327c1a9091e13741d0855f1c4604bc32a844d1562299c32788a88cab22b45358ab30c9f195430a462d8e820cdc3a1426384c611344c883371335098e4cf83371329034e25c8b6b001a1024131848f0c6613742af864f0cf90036207800d01a607c4047851f060618b424c84450cce13542b883ab0849199e207862d011e111418285d50cce1ed422687b88ccf18cc07f840f091e137431e855f1c2e104a316c40f011e0c1406984b9001a18b431d83030ae20e8a316cc95097218cc5b5840910421cc433387ca895b0c1425685278a9e18b2256c4b90812149c25684b9091e19e42898d150c9e2daa33ece27131d19e64d68349131d19a625084a3133112b6267866881a718f41a2840f0972071c0068401043e0f0c22284ad07be179403ec0d300fa034210fc409043e20822e6ce010b9919ce1a48e6c8cdb134c26787de8cd7387471b466995560d2457744419c46157c247844109b918ce26686328ccf06a41d046658a3e12d466d461f98b23082207c40f0c3d198e24c8443043100c627b82a50062256a330c12f0cab093c18c4653885e10ec448436386c60fda327c8210b861cc2326c1f50571192e2f083e68c93097c3854535887214d2323c02f00660402322c37d0a3e344a321c4450d5d19062178439150518f62028823066e20c21a2c63d10360d14377463d866e0d443784639880a1eca31bc405104518ce267885e8c5b10143198846811f023c316433d93a60cf44eb4295852a021436f4441912e0d2422046358ed21d72319c34910450e2e1c586cf15210dd61ba84fa8b9b173456c4631805a017433d462f96722ca22b0c5610c5b206c19e881e8beb061c2fa818a8c3f1fec19b87f88abb0bcc10042a98a2e187c15483b487170d1419b871085770e4c15442b787160dac15b85af05761572315c42f10a1189e26788508c4b0dec1da462383ea152e02b837f01f9086e28f80c2824f18fc09384c0837b086c4b0821b037a270a10dc54b03f2086c4bc461f87260eba30ec4b506c6123206bc0d70ae1186e1c984248c2f0d84695839319611816695867a8c070e441c9820d00e508a60fa82288bf706cc100456d890e122c2b645f78bee1fe22dbc47f0b6d17de40283370ff50aae26084c707260aaa2f7c38d1b350fe625082388007000c1fc44ad8006))) (q (ReplayFast.packedGroup 6 0xb9a139c04f0a9109c604980cc846709b41a0834d1035035e02b81f506fe2db406b80fc80a70dfc0298d84833307d426540938812024a06bc07f040d000e1298002819f37ec1038cae818702741384093811e07ac04980cf007207ac31f84b9079a01640cc838d07220e4c07f80d700e6187c20c800d018609b41398d1905c20b8c21a41998c7e147c2d7830107dd033e0f5863f0a3e024c1bf823300ae111c33d84c1020e066436080cf0e0a0674101419986fe015c33d8107088e18fc2f583670c16086c0cc85ec8467024c0f583cd081e0c14136834d046610fc45684370ca108ce21b86511235024e00d812f04660f240494233852a07ac1e6820f007308cc0ce8038852b006c097829505420aac21b8cc5093a14ca155c43d07363312150c45b08d235a214ac01b025e10dc4728cc507761ed2129c01f1b4908ce31f84c10c06086a0eacce11b620752117c1810995089e0838232841f04fc00d420d87720eda0f5c40903d6083410785590862133c22087c2841f07ac2ac8724841b07ac21884cf08a907ae3da87cf094616242e841a7803a03a20a8c2571049053600d80cc82430f3412940a989be138c26a84d707320ed418282fd00860c0c6b9406385420a5201cc63f0555006e03180ef056e0004054820b003632540a6401b856e02a40778001003608341058039192a0caa01cc03908fa0542054c0ef192a048415b800100361464211849b034e02a4244823881530adc000801b024214640d384250702108c25a849b08fe165c25d85c90b3a186c054844b044e204a0d3c519084611f42128379072e0e541b885be824303bc15b80010036069c22480c30416083c09081ea841f0adc07780010036069c22480c30416083c11780fe818707cc28c80c30846370c6eb846f042a0faa117c05d0582001c1b041a781de0adc000801b0a3211240d3846f0072023a090c09302420fd42a682ff08d9006e077801b045d0cae19e832a845f325411787cf099e0cae0318238845f325425184bb0b92123c195846c81b310dc117401b80360adc0778c9509420364336848f048a144c3e787c1071e1f0a250cc950f960364251856d0fb90366250820b0e36146421285ff072215da00dc0d90036024c21f855280370364077801b024214d421f854d8f0a15ec3c1453581de048400d87a10af61e7a1fac1a903561eea00dc01b056d036607780d90cd507ae09083f481b303bc15b812107ea006e0f5820b0bde03642508dc301d2006c003801d17260c82250c20b03d6146411843f58fba134c3348238856f000415b84a1103220a442f825707e90ade25080ef10a9054631f837d056e0542250c0ef192a1942236c6731091094e129826c869306cc12541a783e6069a131c1f504c50bd617a83370a690d161a283b485ef13342678ad485eb10bc21c8a6e85830df40f9863085530b0402140ff86fa058430240ef81fe023c077849906fa0aa422280cd0d5e1304207848105ea046c34e829d060d0aa607780010692033423682a909120bda236c0010692128c25d8567091e1dd4328862c869303bc00080cd06921534008846d05ed0aa615484a08a9b017c1be81f301ce13b632e869a855318fc1be8587055215bc0c885b689430df428f84ec86931264322848106ba2e5c1a940ef80020d2407780310a9a08e425089888a9b00c407787250002110422ace0b0471110604d854c81df10bc0774349819a000424784a3097617242b38349088214d42898bc3099e29242d485ef13b1110600084a3097617242ab86370b86110431b8001094612ec2e485570b86159c2478e7b0e690d2600084a3069214d422a4441885e10e43ab43498002128c25d85c90692110231bc7b5085e000425183fd0471070604d81c10b850cf6269833c88831ebc4078441109118d627c818e8c5b1a8442143758a3e0dd22a0c42f0a81187626a861c8c57335c06141718cae2e52017c02f02e102a640d8825101202a440e461f8a32083435140638942018a30dc825066e20ca2fec3130bf9087612b821c8b57023c42588350666209a264c0b90195053625d82390b92134423084d3099216ac4ea814d13a118563bb876506661dba2ffc519041e186a2f6c20319d5179e2178cac8b83092c17642178b363a3a01dc217007516ee24885c088af0ac422b45a39a72108a19ec33d066e0d244f045a1887a13722c5c4910dfd14b612b85a1029905460a8807283b307840828d0482b307640ac833703710c3e14e83b484a3094412dc44d1b65069e26b875e82b3069c0ac81ff04b6271a128cd95156d085e29682511559076610b830f03b10e0e1c18ab484a3094412a8a7e8a5b094c12a8a6886eb135c1ba44c989a2134c4f4438384ae2a1a18ecda115c5055e18e815709920e0c56b440786fe0b7c2f3840689db0ed41d782f5060d0056342801487df15c421240698a3a01a21f6c3ef07da300a24fc50b1a9208c222fc203089110d630f8c2a868b0bd41d742af8bbe38aa08fc491023d098e26b8379057103be21c8982819b03bc06687ce84b30c146fb40cd84b2033407784ed0942127c4c4854f069a19c212cc0cd04b2133c077800104c6117c077843312fa0cdc4bd4263899e098c21a848f0a4a08e42dd82ae84c71264267844503ea08542178262855f128415740cd800203bc26780cd08be) (q (ReplayFast.packedGroup 6 0xb6437c418b88022fb437e81910376062a0c8c4b3032106e60d786f5037209c437d41bb880218a20d9c37d0c9906be37881af0df60cdc37741af835e1bf426181b28373062c2c681b3807a1bc419a86ee835f062c37886ef066a00f42cc8191889e1bda0c6c3350079062e37986ef06661bc20c4c7ef02221cca02ac47500a9018e031841282f3004430b417387860c720b7c10503b50156241805482db10cc28841678386049a01ec5f704da00f43044095891e08e201ec411012a065c22187f707861a7418c824f0ca600f43d284950c25025620881cf078a0254697401f89be007a0a5c1af0be9050e24c8c4a80c3020c03041398a8a07ac35e411b826626c2081c2fb1b9d03b61bd82ea81c3151c0dd40dd86ca0f8206bc209137103463cf8783026a1f2a05ec4990c8502562228b51032e36dc01b8dba811b00041fc408b834a022c0e38c068117022c21081a50546071c64e408b811606940e38c9e811700040d2813f0b6a071c644408988ca05b2041c44f089a215a001cbc9000501fe5b08b5f09f501d624b851506b501be0fc843480cb1ca43d480950ddd010e1bb8264803f12042d38445003e1a741ef826119be010c1678b3a8087010c699862e803f138c222801f00ca05cc1ee817900fe0bba032c485090211e4241822f115e2c5416f8b3a803f12042d384e5009a111400f818d16ea0b7c4578b3a803f139427184d7090211e4026844507ba14ac00f806503160ecc1778d0705e2354459b80731bb603b4592819516460ffc59783f303a23562032c04d00ca35845db40659ac201fa00fc44509c60f7402684d700de007c00e8caf0586358403f82e4803f111427183dd0a56120402684e509aa0fbc0328d6100fe01d4118810d003e0ec42a7839d04a2050c63f816e80ff354459440759ac213545948d190a9e105c066828680cb0f74271844505de354458a404d893207d402b80650a96013419880ad068e0c9c0368167070901365b681f50a9601fc026806500ae01d404482290c1604ec09c83ef0b2611446cf83b7078a097c13d8ddb1aa2062468383ff019a020c3068417038e02f442c408380ca137c044860b04520edc0fa854b009a367c09d8b6d00fe376c03a859307de097c0c4805704f6341c1ff83c504b2020c20f408980ea137c5b681f50a9601fc0268057093202241f7825f04f6062412581df1bc6022a044c59f032201940d1407596da07d42a5807f009a019402b849908fa11fc23d85a700ea02242cf84290236064425e826104be00840af808d01a20f9420f861d029603340dc81c718c103461bf80dd021e0daa046c07503ea152c0268b6d00fe11ec2d380890236097c010815f0b3e01946cf8d2a811301d45b681f50a9601fc026805707de097c13d81890112378c695408996da07d42a5807f009a0fbc1e284bd00ae09ec09c807508f6169c23f847d00ca12640ae80df04061094290861d083d01d623f8b6d03ea152c03f804d00ca015c114860b07de367c13d81a3073634aa032c0d703ea2db42a5807f1b2e035c0328b6d03ea152c03f83ef06160f74628818905e21264044841700e9022602b80d700ca2db40fa854b00fe0fbc13d813b02720c2c1ee8189011a03546288d5105e20f641bf849904560b042a78259073e03840ce8577020603440448b3f0a060e9c0b740e196da07d42a5807f06fe08ac30580e1096e12340ef81b28583062462882f100e9038626c8de31a5901d600f807481af0c2c032837f0932015c0fa84450452167c5b6854b00fe035c160859306ba098412f88af06a60084322874f02be038469584071bc617c2070c0e10bc5035e5b681f50a9601fc02b837f088a035c067837101ce0e32185c38900cb0144032863f06150e261e281f507122db403f854a861703740c482610615075624a84d30872160426e856503a910d65b680910ba63382213c493084d07562af81d4884b111c22e805308a10f2618a840c84871334734423d908a20bc1998820845f12641ae84e10919029e6678647045e029c0a0422f845e04fa0e4c3c90e8d06f621084ea812712e404981c8815704fc2da8b80803f090c0de800b19be007400f8425167202ac11e44258016337c594423d847a35ac1468b328487002c66f801f0a162ca20dec00b19be139426a84df09b2007c1218d49165e127c0de4243890211e426a8c8507fe090c317420382ba057c51c820308a108e626e8e45047110262ed8ce0839f0f0c20884b307ee073c03882811b6d0fd624a8bc287df04ec09c8020854b0a9430a4101820203f403f80a2816b1d2c05a406380c6196a18ec4110d39055e0ab8093063a173456743eb825e0dca1edc5fb05010f2604d8992865b125419641db83b6022a1e3c6b102450c762e6831c817f030405f433f86720cfc40f43b780e2068a1cdc19507b50cf6248833c87330654688438f8bbe0f9a168c49505a10e160d1860a81e703cc5ce8c6e802b00541468384871b111429343898a0a008409d842886e311141e3813906b90d8624b84d50a2a02b20b5cbb502d5029e19380a6868f0dfc2218388868310ec2178798867b124c24a89128657026c413430186660d1c3fd42ff894a129c41842e78f6a04d43cc42e38dda095c377421d89220872160c1f301850ade545825715710aae22687b48543057c348429599aa) (ReplayFast.packedGroup 6 0x1f400b849908e611bc24b809305460a645e08103002e024c1518bc1053e2ef4042807b16fd024e24c8497037901f627884e70769013e04680d68057126424b808d0b69005e0028bb3009e005c015800516f62eac03dc3cf0932125c1654069864a2ee200bc04f002e0a4c200810a802f005c027cb41093211cc237849708c6013c0158b21000a1264279849709de099c1828b2b024a061c03e81c6809f126424b8421168100ae0158b2b0156013c04880cb00d1013e0278499092e18ec027840108e611bc1fb800509321a3c5ac4069965601ec03480c1162d01a624c806880f7126424b86fb01260e2a027c04f00f60a5c5a040ab8932333c00284f309ce125c0e385f9046101ee027828b1656126424b8b3516622d0411a8ccf08320fa403d8b1901562c5c1eb83290b222cf2055c499018a01a203dc499199e04fc00284f309de0cbc1eb8277162e16140348967194e33f405d818f00f603d458e404f807a1c0c027849905e6094c140402b806e001424c84f309de04fc129895f04de0b7c0c7400990a6209c12b8816800b001401e8499092e002420e80b11682051466f8bcf00160a141468bd8801300ac004407d841e16d2004c005093211cc237849707ee3904004860f1681002666f800b0011013e5a08b35051e2cc2015c0050e05005e24c84970c1d00160158005009e005c02586dd173500ae0158101015613c424b807d0546087c2d5407d88de139c24b807d08460416046885d089a2182080c1010326068a080c46f08e6367c055802b0932125c20c83ff0536071c2f140ab89e213cc0558101092e072c59540ab814213c427984e7092e13bc05581cb038502ae24c8497027100ae04680ab020a367c136814700562caa0a3c49703950416055810500e6125c37d84f109ce0d140a3410588e611bc038868d04c9040e1fd863a815704140ab808d0156067408181631c8237220b1c08d02062f64239846f092e0fec5c883f310b1055e081810b8932125c720863a820b02340ca4103811a0654278849908ee13cc27384970bce09b40ce810300e6041410f83af0532042c0b180cb0122055c5b58bb90fc1055e14c8b40820711bc13f810304c104160ca826d033a09c40828499092e2dac138826d033a01cc2f3847308de11dc27983f7024a07643f082d31771041603984f108e611bc23a823f07ee0744086810517ce0db40ab41d1892e11dc2798bcb024a07645d1827b03a22de40838be70a02218213dc9f7089a27ca11fc46f09ce08fa138c46f09ce08fc130426d893211cc23784971b86375c055868d0c75099e24b85aa832b0edc6cf847308de139c03981950d1a108c13041578932125c0ab426588de139c24b819508460a1a055c499092e02aa130c497050d07ae133809e805f1254121401f803e147c13181b3043600bc0f5403f904a00fc0cfc08d10b900fe1df8437011a38b428a8497092209842ad855f1a2a154426e819f09a211842698257023e0f4c17387df007e2052130c7b504c2026c39a42618f6a19bc3e7425f811a1eda12cc08d04b212c442e4259896212d4225885884a3112c3e7424b811a209a03ec22500f9090612085c0848b13541a482c2847f15c421142399c4613fc4a7420987da0822117c411096618a200fc37b003e02f2115c3910085089e030841883d7111400f82a8823f13f408f418b820a041c6ff417187260eb2029c05310560cd440e411f903a014c205811f107d022626d8088813306ac0b84053811a210c029884080cb07ac22940538f5a00f428a8bed0986025c200881d10761f1c41e843703520ab43c88053043a0e8440683610e59014e267883e809334646324045851a00f2015c04900c2062c1158045044e00ac684802716d6014c11c8099045e2db4032423998e231d41e7885300360d541a88305103d014e63c818b0132014c117c01b104d014e223805300c908ae0c58d09004e030463d4227808a00ac39c4209980a0fcc61240d786561eda036c1f300da082406f80d701f603f42e78b8d0e2d069e07580e9000e069a07fc37d0a3e19ec11380fe8407015c28341e7892216820dac1b50f5d046e08d87ae834f0c840d381e4831f36a40c740218042160c0f341f993fa06ac3f041eb8542017a0edc5e70a5e013446741c396b62d7427d41bb80c2072a0dcc5dd05f6178420a85ac812b0404050406180c2070c0c5809506860ce401e833f0b32066e411844b1049053625584af0f9904062868100812b01840e1818b103606ec04a881b0b1a066a04ac0610f56070c0c5881b0f8a202c0dc882f0872025441b84c3029906ee1a5882c83730184405881b0f56070c0c5851d037220c425983e3082a05320dcc09908060ee4227852d069620dc2fe80111059066e03081c3031605361a7803c812b133411f408f833618aa034cccf1b2d01862dc806900c201a42dc8d6e811b023404781bb029a04bc17a8001091e14942e484bb012a382a047c08f09a2133c17b80110371023619b808f03b606ec17a808c83b716a40088a48837706ec19b8825037610bc267808c837700040dd8a93099e10bc12289888377023c1a687fb001a03320dccabf066e2a720dacce10fb506be2ee8e2a832313742dd855f0369025e259859480cb019404b80990e45062e377818b0df60cdc378418b837206bc37a82e30316)))) (q (q (ReplayFast.packedGroup 6 0x2d40bf817d00c200d400080150a0e05841038bff0012304200ac001037500460308035000207cc1be851f014e006c13484ad0c1e108401d8c1e8003059c0008011006a0054119803a802b0044000803504d2059c307842118ce346460f40118002147c1be8445017a050c0268263019a03fc00f8d191aea0c1c59d400186fa130400c816706fa087c181800d00220054000803902d218ec5b588530fc20fa440b87d100fa2182008c63f0a3e0df403680f900210056260837d002a006605480bc802b0054006803902ce023400c4009825e006c004401990a60adc2268382802b03c405d83a50442045429e85390a7e1694260812706fa087c006828b003a005400c8c1f017a089c14b83e9182e19d460c82fd057a0d641b38bf901b62ff200ec28b0a3e0df42f285b1061e0a4c6128c270cea0fa40478208803302ec2e28041018e0a646728c7d190632ac03b8d4d022900565998bd100823392008c51f06fa086c1a2857680172e8400b40039a2207dc00c800300162fb414e84050a36025c20b824f0022005c00a8061067a005c268809f0051006668881f717da10040308003007a006413e87e7066a1f9200cc78f066a1e3200ac7810f061c843c683090381002e2dc802b002a2fb4258851b0032025c019829702e21014325801d001602e405240338a36006404b800300c22fb420b80150802004400b80a1060a060a014c1a10f7a1fb43d1842b0fdd0066688802900660bcc00184b109aa146c715838f0bb2047c081839305d200640eb821108be024a019c5b90ef600f400a82da805300540b883ad080a028409c801d025a132200ac02917da16e400180110962135428d8015053634641f8838f1a22081417481af01ae002c0b78ce5098e03cc6118c5a802b16e45f6801100660a8c67283f1007a3464003800b002a00dc07b80030022146c0a28345060e01543318c230085015627b8cae8087000c030803d00522fb4200851b068a0c1c331841b0d4607dc390827d00aa1f9412a8750806f0044258818b03a605e403c80e8802b03c400a818b01d100ce2dc8061038a146c312865f09f20df41d6801100660e4400180250b7205c425880c901e6010c07581a68067000c01b8c23098600cc01e4037800601845f68029006e00f420b81a51846323202ac1a5191500de647828d192100ce39483350e5500a65f68003096213541af8d2f027e0f74014810b01420314308865e8053000c5f6813f098600f403081a507ba146c1748d2f1aa20a0c16d400389aa146c02d803700060514055400380b616e45f6806b199e38ac688810d002200dc5e484d5096200a4699838107220ea412980b919de030400182bb04221b040308ca7015d000e66782530802005c02a803301960c7c0cc80e9000501560a0809500aa106a060ce2b00b62fb40358253027200dc1d48d111a66111c2c682ed08362e0c1e5812a80d700dc71583a907222fb402d80110962146c22283dd018201ac01b8e2b09860e44183406b82460bb2001cccf0006032c0354037806e016c08582531c5604e628d81b88217146c17484c3055d00de01480a100b600dc5f683dd0282004425884d5021502861e882a7007900a602d801109621354014810b0282130c0b2405b80b60e6403081a280b7016c09c84b1030a181c0088393045501ae0508beb017e1ba437386e500d61b8a02dc05b09ea13e40c3814502e2051c1c883ac828f0ddc6884145875238aa02dc0110962181c1c983910086016c11481450b320c1c20241458a36181c1c8839300b600442588043045213540d9838117da100419e8c95002e13440a28315028e204c2258814828f1344666861302a221420a2c831105e202c10e881a80b709cc258860707260e44039851b05aa051401e858d02b60e4c2dc806112b2016c00380b9015d051628d81450e020ed20a2c4b10516181c1c884d50206346416d413989ea18d2096c5b3035d03ae086801101d608444aa41258022005a002c0050481048e0028244814f0014053411f800a1572085c005078d040e00283da800700140014101800a085207ac0050c8903b6002821881af001410040cd800a07ea062c00507a902b600280ac8103001404040c1800a27ba05ac0050d5d02c600286b6815700140c04095800a048a049c005075501fe002848c806b00141be851f03e2111c03d8203015a015c3118375006a0c9c0a08526805701840e24017802e01843f487ad0f8e00ac08f884300a710dc017402b8f8e014c41d81fd099a125400b802b005e027c2168e61087204bc0cb807f009a203203fc44f117501f625481a9099a10f41fa81ff03ce158c0df8569089a357c0d6402b8f8e01fc02987ad005e00ac03e80930a362102049c017012610dc41d409385d220f42278052810b095401e402b8056033203fc02b0fd101f641c802b00fa1f941998a0c80fb0444396407b800a03b2015c061002f02344204005802e00ac27884f3012a00142738497025900ae00b807b09e2139c064807d000b00ac002801709e2126427984e7092e13bc15182991c8218ec5ec8b6f08b201fa015c005002e13c4273802b054601f61da82668057005c05a8005002e1264239846f092e031c5e082670c76352c03e4005802e001427984ef010a1584015408582ca005a015c0171a3200ac5a5407b84ce) (q (ReplayFast.packedGroup 6 0x140cf802d0896033418b825f07861114269852307d615ac036835c800f001c04a8005033e00b40078009015233a42b58131024900260078517033e001400482d0801f02740cf80050072145c2698317013e00260fb8008800f001c04a4009889601442114007800e067c12f800502aa000420481f708960e8c0664007800a00e400380a8800b001402a804300ba00b40048011002e13a40cf8125099e097c094803b092a334c18a8ccd03ee0e0422581e9019900260d2802d038e2e9c5d284dd0abe097c0258034800b015402e802d033e00242678005024a035c12f849509ba157c007804f000a0a92007c25f001e0ccc33780ba801f19bc04b400984be00140cf84cf001e002415880588013001412f802d099e07b400482cb00b2133c00280d70052133c12f84950a5215fc180806900db093c0b64069888a03a2004c259079a35740a9800903ee07840f284710362041c33b400f800a097c24a819f099e00b402c82b1001d0166016804101dd003e28b825907ce0304007402b8a2e09641f380c10a75006e12f819f0056006c023c42f033d006e05e801a80571f940368097085e00ba00dc00504be00ac04d801b13f900ae023802b005e0162020c0af01360282003c125000e000403480cd1bd20e8c1c081f7033e0ac40d58409036e05542aa82170081001e09282c50a2e12540e6819f0562112c06684b51bd20e8c2d1800703ee06940a78c9302aa023a034c44b033d014625a80cc80970094337402180420dfc016c4390085008612580f30042097c18b84f50022134402a80690c2500861bf8042803b07bc0028011003e13d42768011062e067c00f842d01aa039c02182b1099e379c125401189b2004407a85aa802304a400e843b006a092c24982430022024a00fc4e9000a007a00ec005006d006612b8114802f001402f4011800a07bc080805e800b0414002820b0422004400b81dd0709005e3118011820a00141058011042608440fb801d033e097c0f7800901ce03cc07c80fd009601ca008c105000a082c0fb819f04be00740f7800901ce03cc00b80c5003203dc028802d004100261658043099e124415880090fca095c2e340098862133c1264005800a041428c80a2800b0074165819f086201c40a9815d02be00140bb8175001202940088381016e0354073810908ae02ba05bc1ef00e200140bb815d02ea057c004801d0596067c1dd8431092202dc05f8e74816f03cc07e40a580e205740af800502ee05d4004810503de00740cf825f08fe078c05280e6802311c40824009820a096423884d9015a188c05b80e3021e0044004400580e2037c2cf81ef020a13641bf8057088e057c38c86230c8e077c22982590009037e038815d0e32067c082825f003a07bc05280e701e6078c245801701f203fc03940a585960eec21884cf0922096406084710702144c66680ab07920292038c01d020a07bc0f0847f00e2108c27480e480e307bc0f0847f020a01c4274842280e304140f7810103c211fc0f280e701be068c038824708e1006e0d4801a819311340cf401d833e113404980c9033e038415884cf003a0b242b580ea81d3196c22580cc819307bc26c80e701e60ae406480f901fe142438c81e502ba01ca064c0f301ce07bc0628019002e014424382490191038602680428193111401083ef058e0d72062c0e701e6040a05fc2b1008502e605c80bf03e203a406240bf819a0b2c000825f019209d205cc2cb0c7603341dc800100860314092824b062614b2051c2590845021e063807902b2027a03fc08700fd000600080610049017612c8b1a804b013c051400189820244000400785f2042a000c507081e0df403081f301f6041c000811b060a009402e8007017202fc06580e08237141c207851f06fa0d14093806103e603ec68c81cb060e032c1708d3701e904562488190807b0a4401e410d867600f2085c359057d005e1b6801682070dbc00b40ff872e005a07cc395002d039e073801681ef0c6c00b40f386f2005a03ac00300e9035e06b808d0f5d03be09980aa81db1f0c19987c881d70c5c291406b835606a40354099813200da074c44701d900a640f87e5022200a2072c1ed0295023604686e081c3023437d40db811a07e206bc08d0235033e04681c8819b023442c40c9811a39fa063c08d0be5031604682868183023416b40bd811a143a05dc08d133902d604689e2815f023453440ab811a2612054c08d1139029e0468908814b023453840a3811a1cda050c08d0eb1027604688f0812f02344c94095811a212a049c08d10c1023e046888880fb023446a4079811a28c203bc08d151501b60468ab880d702344ae405b811a276a02cc08d0ea5015604687e0808f02343bf4043811a205a020c08d116900ee0468834807302344384037811a1e6a01ac08d0fa100ce046876e805702343a34029811a1d9200fc08d00b2119c429401d811a076a00dc08d078226f200cc0e5002d005671184ff01c1004e71184ff10e9004604e845080130dfc07180e7019d00061be8009017a111402680110002033428f826301fe011c00f8b2d044a2ca2008c009009a0df40a1844500c2004420980ef050d0046004837d017a00040cc850d02f62ca2004c001001214340b080a30a0d002600480610002004a004c011001202a4260400986fa) (ReplayFast.packedGroup 6 0xc04029804301422f8c398402d805a006c0198333101500ce21c81110e460054267873480631ec40218300805b007c00280030802175401287a90f4e1ed401387b100aa112c3d9402784ae0b32012ce6b09aa00742688461099e0224079864d10a1007e00085370006013c00f82370f25007e0548b7d027e010c0b28b26800b00c4002401380b602b402e4005800a1e7a004ccf70f66014c042400580061004002805504a21f32002c0d90f95000e01e84cd000604bc0208009000a005421b843b003e1f2c0098782803f00f42668003025e01040028015086e002473080190026019a002c041007a000c09780051cc2012200cc495007604647114005800a00b402f80410f8600140f7807900fe0024016803d000604bc266801300661f2c64a80190f81005600d849509ba0cb42af8e230049004e00281ed008900160208495007a000c09784cd000a13741b9855f1c461eea002c041007a000c0978437085e001400f8e6100d500160098027002a07d42168093087201940208003025e013400280630471007e21b801300ca0054020801f00a210d44ab4005809a0012009c065005a010401e8003025e133403c813f06be312402b80390876004c031806d0786037409e811d06c500e624a84dd06e6157c7118013013e00e202bc495099a10b427485250bd2029402b4065811e00f200ac03d011e000c0978041002a00f426684950abe137421785570ae6088c02c4063807a133402084950abe137421785570ae6088c03d4057889e0bfc41880af1a4101160018027088a01f4046809304760114002c13b088a01f4046823b04d600141f740458a9e0262001c003005b028c036800980f20022001c03d000600b4022804100ae0274026844f0c8200bc226806880af00b4020803d0a8200bc024c44d00b1011601e82ab068212540168003007a00bc02f803b00b2180401b402d806a00f2001c02d007a1f24397881f0f5e026c2668133085a10dc217800301160972016c01b008200b4022804906661d0a024c03d005e10bc39a404580b600b6088833300590106155803d80f20082019c02704a6111c5b680570186259c0328033031d00161e180a509be01b40408063019602cc0024035889a1f3a00ec0710039009e01a801c804b1b143cf401d804e01b40398053008201bc00e80950049009e0418086803b01b40398053008201bc0588c071a3202d401e8027003900f61168294804f011464d401d980e02d4654803d004a0124672802718ee007436140b58bca0092058c30d004902be0108387108d021e0438020815701843e186a90fad00760c6801c802f1f040698814801f10e44074007802e003a001c017000d00060018000815307ac00040a782260002044c089000102961748000814718a400040a1802e062203ac075000102760b980008133073c000409786c2000204ac0170c19024e00b82dc811f005c15a408d9b6e0002045c1970001021e2dc800080ff005c1ab407d96a2000203dc0171b6901e65f6800080ef005c3fa4073898a0002038c4bf000101be28d800080db12cc000406b802e289a034c0171455019e00b87ec80c3005c3f2405d802e1f8a02dc0170e4d016600b87f080ab10440004053882a0002028c01712d1013e00b81a48097005c3f54047802e1fba021c4170001010614480008077005c3c34039802e252a01bc0170fa900d600b81c48067005c3a2401b80361ca2016c0170fcd00ae22787b28053005c3d14025800200942dc80210566020a012cc151a32318a010c829106e0084199884c804318cc00080211032009442a80290b32216c0338828805320a40c68836804b000401088190a360ba442d8439105220dc3e9814d062218cc42f83bd0afa1ee2010c001105220dc2c6818c803f10e421b897e8037006c00b87e50222207a00ec10d103d006e000800310521ea400d8001104208bc12d401b802e1f9402987c2802f018400040118f0a04d43ee400f8fca1f9c19987ea801b03b43e24009810609e442d40078e621fb40888844800b1b2403f400184be092c01d800106660252000c001001e001c0028009001a016c0c680b48003024c266800f0002011c0998034800f004426980470356001a008c495001e005c26a800504b21464056819f0132005c002801100a9005e00e8017001e00042d54017818e011c06d400f84be006c023819f099e003c2348006801f092c0cf84cf008e003c235831113fa006c04d8032801f006c007809b062e011c0cf84cf0a2600cc20680ce801f0c5c023819f099e13742af866f0176041418b8047033e133c00d84dd0abe0014199818d002e003c28b8368802f011c00d819f099e04140c6833301ae001400b81490115004600f801080370074023825f00aa006c010803500d605640128495005e021c03e4025892a023c5ca819e8043006c01080c900f1008600d815900aa097c0108025005210d4055402983ea00840ea402583ea011c037802f03aa01da00dc12904be1254023805509a6175c2b2819f003600d42ba80368037097c002806f0069005e00d851700f5003e04681b4801300141bd85170162199422180b8800b00141d285aa800f00944fe4005800e02540cf80090b1e001402181250562134c2c0859b0055002628b8005005a13540d98009014e01045dc4009824a))) (q (ReplayFast.packedGroup 4 0x6c41080ad1012209420082d90896048402988228017002c00680010006003c04b872f0e6a112c18080530e65003e00184010f82204400b880f102a06a418082d900a60c8c2bc88128017000c00680010802003c12b842705b2024400987351092002c10e830100a6215a005c4d10015004e33680a6801f000411e400d813600343e5862702650036000800d0002026c0788133099e00fa003c0090002001a004c00900920082004c005001200d40104009804214dc0fe81a9099a027c017844f00121d346874009886e07f408b86d90446150c2b985310aae04dc011866e800b00140078021002639840078021099a000c20087a9002a1ec42278008802b003c010800300aa00aa009c02900c2003c01084cd000a06a4009801f0741004e03b800f00421334002801900c2000c00e84010026009c01c8002801f0014001801d09aa003c00a805b005a00a41b9803700ea017403084010072009e013806680730154023844b00b100b601484db0872004c00c4015801e000c00a801f885e016200ac061005203c4000804b002a118418080890086019a007c001000a000c00f802d0f5e003c01c8025885e2122007c0010f5e025c007802480730054019c4cf109100b600f802d012e00cc08887228067007c01680970036001400181a90222) (q (ReplayFast.packedGroup 3 0x2621b80010f5e1ea4200830100a61ecc1fe858a800f0aac002c003001200040028437000e010c11e4007800a15040018009000200140068301004900160038009000214dc00280030016003c009801500a6010c0688659002e134c00880750222308a00bc0a90bae04cc3cb87950c420c8c10640158a6e004c000853706021e4c01980a88027006c03a80aa801f14dc00480070016013c00080050006100400980150b96003c4104015800200140018301008608dc09a823c8027013c002800308021864007c043061a05aa005c0010006002c0218055001a0c04423844b1091003602a819a80171354001801d0016) (ReplayFast.packedGroup 0 0x3000a1ea4003802100021ebc01887a90012021402985bd0f65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22496 : (runProg 6 (evenMask 217) (s22496,get4 s22496 0) p22496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u16 (R u8 (R u7 Z336 7) 8) 16)
  have u4 := (R u16 (R u8 (R u7 Z339 7) 8) 16)
  have u24 := (R u16 (R u8 (R u7 Z342 7) 8) 16)
  have u40 := (R u16 (R u8 (R u7 Z343 7) 8) 16)
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22496 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5133 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5608 u106 106) u107 107),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2666,(R (R Z6808 u4 4) u28 28),Z2666,Z2666⟩,Z4024⟩,⟨⟨(R u65 Z421 65),(R Z5221 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1813 u107 107),Z5742,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2958 121),(R (R Z7243 u24 24) u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R Z704 u80 80),(R (R Z5363 u90 90) u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z2058,(R Z5858 u117 117),Z2058,Z2058⟩,(R u55 Z3231 55),(R (R Z4790 u90 90) u107 107)⟩,⟨⟨Z1119,(R Z5459 u91 91),Z1119,Z1119⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,Z3644,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1606,(R Z5634 u117 117),Z1606,Z1606⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6864 u4 4) u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z5268 u106 106) u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1860,(R Z5767 u106 106),Z1860,Z1860⟩,⟨(R u57 Z3021 57),(R Z7702 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4498 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z5384 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z2140 44),(R Z5974 u4 4),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3315 u120 120),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),(R Z5481 u91 91),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R Z2452 u107 107),Z6484,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3738,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z182,(R (R Z5170 u20 20) u84 84),Z182,Z182⟩,⟨(R u65 Z1695 65),(R Z5671 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2792 62),(R Z6895 u6 6),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u44 (R u16 Z559 16) 44),Z5291,(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,⟨(R Z1922 u117 117),(R Z5794 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z3118 u108 108),(R Z4620 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5406 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 Z2250 44),(R Z6022 u4 4),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3489,(R (R Z4956 u91 91) u106 106)⟩,⟨⟨(R Z1364 u28 28),(R Z5508 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2525 57),(R Z6562 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3833,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5192 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1750,(R Z5704 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2942 57),(R (R Z6992 u6 6) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4266 u90 90)⟩,⟨⟨Z629,(R (R (R Z5323 u90 90) u91 91) u117 117),Z629,Z629⟩,⟨Z1966,(R Z5824 u117 117),Z1966,Z1966⟩,(R u126 Z3197 126),Z4732⟩,⟨⟨Z1060,(R Z5431 u91 91),Z1060,Z1060⟩,⟨(R Z2318 u46 46),Z6164,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3572,(R Z5016 u106 106)⟩,⟨⟨Z1495,(R Z5552 u107 107),Z1495,Z1495⟩,⟨Z2608,Z6664,Z2608,Z2608⟩,Z3878,(R (R Z5113 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1582,(R Z5615 u106 106),Z1582,Z1582⟩,⟨(R u56 Z2677 56),(R (R Z6831 u4 4) u24 24),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4056⟩,⟨⟨(R u65 Z428 65),Z5245,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1817 u107 107),(R Z5749 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R (R Z7512 u24 24) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4344 u91 91)⟩,⟨⟨(R u71 Z748 71),(R Z5371 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5865 u117 117),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3247,(R (R Z4804 u91 91) u107 107)⟩,⟨⟨Z1125,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1125,Z1125⟩,⟨Z2413,Z6424,Z2413,Z2413⟩,Z3651,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1643,Z5642,Z1643,Z1643⟩,⟨Z2738,(R (R Z6875 u4 4) u40 40),Z2738,Z2738⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z503,(R (R Z5273 u106 106) u117 117),Z503,Z503⟩,⟨(R Z1868 u108 108),(R Z5773 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3031 57),(R Z7741 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4528⟩,⟨⟨(R u65 Z854 65),(R (R Z5389 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z2194 44),(R (R Z5988 u4 4) u24 24),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3327,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R u57 Z1239 57),(R Z5486 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2482,(R Z6500 u24 24),Z2482,Z2482⟩,Z3775,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u65 Z1703 65),(R Z5678 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6901 u6 6),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z586,Z5297,Z586,Z586⟩,⟨(R (R (R Z1948 u6 6) u40 40) u46 46),(R Z5800 u107 107),(R (R (R Z1948 u6 6) u40 40) u46 46),(R (R (R Z1948 u6 6) u40 40) u46 46)⟩,(R Z3123 u108 108),Z4644⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5417 u90 90),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u44 Z2254 44),(R Z6040 u6 6),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3505,(R Z4965 u91 91)⟩,⟨⟨(R (R Z1443 u90 90) u91 91),Z5513,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5199 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1759 u106 106),(R Z5715 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z2946 57),Z7037,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z647,(R (R Z5342 u90 90) u106 106),Z647,Z647⟩,⟨Z1973,(R Z5833 u117 117),Z1973,Z1973⟩,(R u126 Z3201 126),(R Z4747 u117 117)⟩,⟨⟨Z1076,(R Z5437 u91 91),Z1076,Z1076⟩,⟨Z2339,Z6212,Z2339,Z2339⟩,Z3596,(R Z5022 u107 107)⟩,⟨⟨Z1499,Z5560,Z1499,Z1499⟩,⟨Z2613,(R (R Z6713 u4 4) u6 6),Z2613,Z2613⟩,Z3882,(R (R Z5119 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5142 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1594,(R Z5619 u107 107),Z1594,Z1594⟩,⟨Z2694,(R (R Z6840 u4 4) u28 28),Z2694,Z2694⟩,Z4104⟩,⟨⟨Z440,(R Z5254 u117 117),Z440,Z440⟩,⟨(R u44 Z1832 44),(R (R Z5755 u106 106) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7547 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4364 u91 91)⟩,⟨⟨(R u16 Z774 16),(R (R Z5375 u90 90) u106 106),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u57 Z2086 57),(R Z5910 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3261 u119 119),(R Z4862 u106 106)⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2435,Z6442,Z2435,Z2435⟩,Z3677,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1656 u80 80),Z5652,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 Z2777 62),(R Z6887 u6 6),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5278 u107 107),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1879,(R (R Z5779 u106 106) u117 117),Z1879,Z1879⟩,(R u121 Z3045 121),(R Z4562 u106 106)⟩,⟨⟨Z869,(R (R Z5393 u90 90) u117 117),Z869,Z869⟩,⟨Z2207,(R Z5998 u4 4),Z2207,Z2207⟩,Z3425,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u121 Z1280 121),(R Z5492 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2504 u80 80),(R (R Z6513 u24 24) u40 40),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3782,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨(R u55 Z2836 55),(R Z6923 u6 6),(R u55 Z2836 55),(R u55 Z2836 55)⟩,Z4206⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5308 u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1953,(R (R Z5807 u107 107) u117 117),Z1953,Z1953⟩,(R u62 (R u57 Z3130 57) 62),(R Z4660 u117 117)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5421 u91 91) u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u44 Z2258 44),(R Z6068 u6 6),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3531,Z4985⟩,⟨⟨Z1461,Z5534,Z1461,Z1461⟩,⟨Z2581,Z6624,Z2581,Z2581⟩,Z3864,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5206 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1764 u106 106),(R Z5723 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2950 121),(R Z7085 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4294 u90 90)⟩,⟨⟨Z652,(R Z5350 u90 90),Z652,Z652⟩,⟨(R u71 Z2007 71),Z5841,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3205 126),(R (R (R Z4759 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R Z5443 u91 91),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨Z2346,Z6248,Z2346,Z2346⟩,Z3614,(R Z5028 u107 107)⟩,⟨⟨(R u126 Z1541 126),Z5580,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,(R Z6731 u4 4),Z2623,Z2623⟩,(R (R Z3980 u20 20) u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5147 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1602 u91 91),Z5626,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6857 u4 4),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z456,Z5262,Z456,Z456⟩,⟨Z1851,(R Z5761 u106 106),Z1851,Z1851⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7688 u24 24) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R Z5380 u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2102 57),(R Z5962 u4 4),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3294 126),(R Z4870 u107 107)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5475 u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2448 u107 107),Z6460,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3715,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5165 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z1672 1),(R Z5665 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6891 u6 6) u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5285,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1902,(R Z5788 u106 106),Z1902,Z1902⟩,Z3071,(R Z4592 u107 107)⟩,⟨⟨Z897,(R (R Z5399 u90 90) u117 117),Z897,Z897⟩,⟨(R u44 Z2246 44),(R Z6008 u4 4),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3443,(R Z4946 u90 90)⟩,⟨⟨(R Z1312 u28 28),(R (R Z5499 u91 91) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6524 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3825,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5185 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1736,(R Z5698 u117 117),Z1736,Z1736⟩,⟨(R u57 Z2936 57),(R (R Z6927 u6 6) u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4236⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5315 u90 90) u91 91),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1960,Z5817,Z1960,Z1960⟩,(R u126 (R u121 Z3157 121) 126),Z4704⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5426 u91 91),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2295,(R Z6126 u24 24),Z2295,Z2295⟩,Z3566,Z5010⟩,⟨⟨Z1484,(R (R Z5547 u106 106) u117 117),Z1484,Z1484⟩,⟨Z2590,Z6646,Z2590,Z2590⟩,Z3874,(R (R (R Z5106 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5213 u91 91) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5734 u117 117),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2954 121),(R (R Z7132 u28 28) u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4312 u90 90)⟩,⟨⟨(R Z700 u80 80),(R Z5355 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u71 Z2018 71),(R Z5848 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z1108,(R Z5453 u91 91),Z1108,Z1108⟩,⟨(R u126 Z2384 126),Z6286,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619,(R Z5047 u117 117)⟩,⟨⟨Z1554,(R Z5594 u117 117),Z1554,Z1554⟩,⟨(R Z2662 u119 119),(R Z6756 u4 4),(R Z2662 u119 119),(R Z2662 u119 119)⟩,(R Z4012 u106 106),(R (R (R Z5128 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5610 u106 106),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u56 Z2667 56),(R Z6811 u4 4),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4042⟩,⟨⟨(R u65 Z422 65),(R Z5237 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1814,(R Z5743 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2959 121),Z7270,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4338 u91 91)⟩,⟨⟨(R u71 Z742 71),(R Z5366 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2061,(R Z5859 u117 117),Z2061,Z2061⟩,(R Z3234 u64 64),(R Z4793 u90 90)⟩,⟨⟨Z1121,(R (R Z5460 u91 91) u117 117),Z1121,Z1121⟩,⟨Z2402,Z6404,Z2402,Z2402⟩,Z3645,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5636,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u55 Z2722 55),(R Z6866 u4 4),(R u55 Z2722 55),(R u55 Z2722 55)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5269 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1863,(R Z5768 u106 106),Z1863,Z1863⟩,⟨(R u57 Z3022 57),(R (R Z7713 u24 24) u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4500 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5385 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2145,(R Z5980 u4 4),Z2145,Z2145⟩,Z3317,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5482 u91 91),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2453 u107 107),Z6486,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3739,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5171 u20 20) u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u65 Z1698 65),(R Z5672 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),(R (R Z6896 u6 6) u40 40),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z574,Z5293,Z574,Z574⟩,⟨(R Z1923 u117 117),(R Z5795 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3119,Z4622⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5407 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u44 Z2251 44),(R Z6030 u6 6),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3500,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z1439,Z5509,Z1439,Z1439⟩,⟨(R u121 Z2535 121),Z6576,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5196 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1751,(R Z5710 u106 106),Z1751,Z1751⟩,⟨(R u57 Z2943 57),(R (R (R Z6996 u6 6) u28 28) u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4272 u90 90)⟩,⟨⟨Z631,(R (R Z5325 u90 90) u91 91),Z631,Z631⟩,⟨Z1969,Z5827,Z1969,Z1969⟩,(R u126 Z3198 126),Z4740⟩,⟨⟨(R Z1072 u117 117),(R (R Z5433 u91 91) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2319 u46 46),Z6188,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3574,(R (R Z5017 u106 106) u117 117)⟩,⟨⟨Z1496,(R Z5557 u107 107),Z1496,Z1496⟩,⟨Z2610,(R Z6680 u40 40),Z2610,Z2610⟩,Z3879,(R (R Z5116 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1583,(R Z5616 u106 106),Z1583,Z1583⟩,⟨(R u56 Z2678 56),(R (R Z6832 u4 4) u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u65 Z430 65),Z5247,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨(R u121 Z2963 121),(R Z7514 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4352 u91 91)⟩,⟨⟨(R u71 Z749 71),(R Z5372 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5868,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R Z3258 u119 119),Z4842⟩,⟨⟨Z1126,(R (R Z5465 u91 91) u106 106),Z1126,Z1126⟩,⟨Z2429,Z6428,Z2429,Z2429⟩,Z3663,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1650,(R Z5643 u117 117),Z1650,Z1650⟩,⟨Z2744,(R (R Z6876 u4 4) u40 40),Z2744,Z2744⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5275 u106 106),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1869 u108 108),(R (R Z5775 u106 106) u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3032 57),Z7801,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4540 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5390 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z2195 44),(R (R Z5990 u4 4) u28 28),(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3333,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R u57 Z1242 57),(R Z5487 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2488,(R Z6502 u24 24),Z2488,Z2488⟩,Z3776,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5176 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1704 65),(R Z5683 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u55 Z2826 55) 56),(R Z6919 u6 6),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,(R (R Z4186 u20 20) u84 84)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5299 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1949 u6 6) u46 46),(R Z5801 u107 107),(R (R Z1949 u6 6) u46 46),(R (R Z1949 u6 6) u46 46)⟩,Z3124,Z4648⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5418 u91 91),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u44 Z2255 44),(R Z6046 u6 6),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3506,Z4968⟩,⟨⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5517 u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2548 121),Z6594,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3860,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5201 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1760 u106 106),(R Z5716 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z2947 57),Z7041,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4284 u90 90)⟩,⟨⟨Z649,(R Z5345 u90 90),Z649,Z649⟩,⟨Z1974,(R Z5834 u117 117),Z1974,Z1974⟩,(R u126 Z3202 126),Z4749⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z5439 u91 91) u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2342,(R Z6216 u40 40),Z2342,Z2342⟩,Z3609,(R Z5024 u107 107)⟩,⟨⟨(R u126 Z1530 126),(R Z5562 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u55 Z2614 55),(R (R Z6715 u4 4) u6 6),(R u55 Z2614 55),(R u55 Z2614 55)⟩,Z3886,(R (R Z5120 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5143 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1595,(R (R Z5621 u107 107) u117 117),Z1595,Z1595⟩,⟨Z2695,(R (R Z6841 u4 4) u28 28),Z2695,Z2695⟩,(R Z4108 u117 117)⟩,⟨⟨Z446,Z5256,Z446,Z446⟩,⟨Z1845,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1845,Z1845⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7637 u24 24),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4368 u91 91)⟩,⟨⟨(R u16 (R u8 Z778 8) 16),(R (R Z5376 u90 90) u106 106),(R u16 (R u8 Z778 8) 16),(R u16 (R u8 Z778 8) 16)⟩,⟨(R u57 Z2089 57),Z5942,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3263 u119 119),(R (R Z4864 u106 106) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5471 u91 91) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2437,Z6444,Z2437,Z2437⟩,Z3708,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1658 u80 80),Z5661,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u62 Z2780 62),(R Z6888 u6 6),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z520,(R (R Z5281 u107 107) u117 117),Z520,Z520⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5782 u106 106),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u121 Z3046 121),(R Z4572 u106 106)⟩,⟨⟨Z881,(R Z5395 u90 90),Z881,Z881⟩,⟨(R u44 Z2243 44),(R Z6000 u4 4),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3427,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R Z5493 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6514 u24 24) u40 40),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3806,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z291,(R (R Z5181 u20 20) u84 84),Z291,Z291⟩,⟨Z1724,Z5692,Z1724,Z1724⟩,⟨(R u55 (R (R Z2851 u23 23) u39 39) 55),(R Z6924 u6 6),(R u55 (R (R Z2851 u23 23) u39 39) 55),(R u55 (R (R Z2851 u23 23) u39 39) 55)⟩,(R Z4216 u106 106)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5309 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1954,(R (R Z5812 u107 107) u117 117),Z1954,Z1954⟩,(R u62 (R u57 Z3131 57) 62),Z4666⟩,⟨⟨Z1023,(R (R Z5422 u91 91) u107 107),Z1023,Z1023⟩,⟨(R u44 Z2259 44),(R Z6080 u6 6),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3534,Z4989⟩,⟨⟨(R Z1469 u30 30),(R (R Z5542 u106 106) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2582,Z6632,Z2582,Z2582⟩,Z3866,(R (R (R Z5101 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5207 u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1765,(R Z5724 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2951 121),(R (R Z7123 u24 24) u40 40),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u16 Z653 16),(R Z5352 u90 90),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u71 Z2010 71),Z5842,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3206 126),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z1103,(R (R Z5444 u91 91) u106 106),Z1103,Z1103⟩,⟨Z2347,(R Z6252 u24 24),Z2347,Z2347⟩,Z3615,(R Z5032 u117 117)⟩,⟨⟨(R u126 Z1542 126),(R Z5582 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u55 Z2632 55),(R (R Z6738 u4 4) u28 28),(R u55 Z2632 55),(R u55 Z2632 55)⟩,(R Z3988 u90 90),(R (R Z5125 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1603,(R Z5628 u117 117),Z1603,Z1603⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6858 u4 4) u40 40),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z459,(R Z5264 u117 117),Z459,Z459⟩,⟨Z1854,(R Z5762 u106 106),Z1854,Z1854⟩,⟨Z3018,(R (R Z7689 u24 24) u28 28),Z3018,Z3018⟩,(R Z4474 u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5381 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2126 121),(R Z5964 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3302 126),(R (R Z4872 u107 107) u117 117)⟩,⟨⟨(R u71 Z1172 71),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2449 u107 107),Z6468,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3733,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5166 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1689 65),(R Z5666 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6892 u6 6),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨Z546,Z5287,Z546,Z546⟩,⟨Z1908,(R Z5789 u107 107),Z1908,Z1908⟩,(R (R Z3093 u28 28) u64 64),(R Z4594 u107 107)⟩,⟨⟨Z909,(R Z5401 u90 90),Z909,Z909⟩,⟨(R u44 Z2247 44),(R (R Z6012 u4 4) u40 40),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3446,(R Z4950 u90 90)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z5502 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R Z6536 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3827,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z5186 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1739,Z5700,Z1739,Z1739⟩,⟨(R u57 Z2939 57),(R (R Z6954 u6 6) u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1961,(R Z5819 u117 117),Z1961,Z1961⟩,(R u62 Z3181 62),Z4708⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5427 u91 91) u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2310,(R Z6130 u28 28),Z2310,Z2310⟩,Z3568,(R (R Z5012 u106 106) u107 107)⟩,⟨⟨Z1485,(R Z5549 u106 106),Z1485,Z1485⟩,⟨Z2596,Z6648,Z2596,Z2596⟩,Z3875,(R (R Z5108 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5215 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5736,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2955 121),(R Z7135 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4322 u91 91)⟩,⟨⟨(R Z701 u80 80),(R Z5356 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u71 Z2021 71),(R Z5849 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3210 126),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z5454 u91 91) u106 106),Z1114,Z1114⟩,⟨(R u126 Z2388 126),(R Z6358 u24 24),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620,Z5050⟩,⟨⟨Z1557,Z5597,Z1557,Z1557⟩,⟨Z2663,(R Z6757 u4 4),Z2663,Z2663⟩,(R Z4014 u107 107),(R (R (R Z5129 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5136 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5611 u106 106),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u56 Z2671 56),(R Z6816 u4 4),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),Z5239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1815 u107 107),Z5746,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2960 121),(R Z7333 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4340 u91 91)⟩,⟨⟨(R u71 Z745 71),(R Z5367 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,Z3243,(R (R Z4795 u90 90) u117 117)⟩,⟨⟨Z1123,(R Z5462 u91 91),Z1123,Z1123⟩,⟨Z2404,(R Z6408 u24 24),Z2404,Z2404⟩,Z3647,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1637,Z5637,Z1637,Z1637⟩,⟨(R u55 Z2731 55),(R Z6867 u4 4),(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5270 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1865 u108 108),(R (R Z5770 u106 106) u117 117),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3029 57),(R (R Z7725 u24 24) u40 40),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4506⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z2151 44),(R Z5984 u4 4),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3323,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5483 u91 91),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2454,(R (R Z6493 u24 24) u28 28),Z2454,Z2454⟩,Z3756,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5172 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u65 Z1700 65),(R Z5673 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),(R Z6898 u6 6),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z575,(R Z5294 u117 117),Z575,Z575⟩,⟨Z1924,(R Z5796 u107 107),Z1924,Z1924⟩,(R Z3120 u108 108),Z4624⟩,⟨⟨Z917,(R (R Z5413 u90 90) u117 117),Z917,Z917⟩,⟨(R u44 Z2252 44),(R Z6032 u6 6),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3501,(R Z4961 u91 91)⟩,⟨⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5511 u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3837,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5197 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1754,(R Z5712 u106 106),Z1754,Z1754⟩,⟨(R u57 Z2944 57),(R (R Z6999 u6 6) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z632,(R (R Z5326 u90 90) u91 91),Z632,Z632⟩,⟨Z1971,(R Z5828 u117 117),Z1971,Z1971⟩,(R u126 Z3199 126),(R Z4741 u106 106)⟩,⟨⟨(R Z1073 u117 117),(R (R Z5434 u91 91) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2320 u46 46),(R Z6192 u24 24),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3589,(R Z5019 u106 106)⟩,⟨⟨Z1497,(R Z5558 u107 107),Z1497,Z1497⟩,⟨Z2611,(R Z6682 u40 40),Z2611,Z2611⟩,Z3880,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5140 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1588,(R Z5617 u107 107),Z1588,Z1588⟩,⟨Z2680,(R (R (R Z6834 u4 4) u24 24) u40 40),Z2680,Z2680⟩,(R Z4084 u106 106)⟩,⟨⟨(R u65 Z431 65),(R Z5248 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u44 Z1820 44),(R (R Z5753 u106 106) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2964 121),(R (R Z7517 u24 24) u40 40),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5871 u117 117),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R Z3259 u119 119),(R (R Z4859 u106 106) u107 107)⟩,⟨⟨Z1127,(R (R Z5466 u91 91) u106 106),Z1127,Z1127⟩,⟨Z2430,(R Z6432 u40 40),Z2430,Z2430⟩,Z3665,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1654,(R Z5648 u117 117),Z1654,Z1654⟩,⟨Z2772,(R Z6884 u6 6),Z2772,Z2772⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5276 u106 106),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1871,(R Z5777 u106 106),Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z7809 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z859,(R Z5391 u90 90),Z859,Z859⟩,⟨(R u44 Z2196 44),(R (R Z5992 u4 4) u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3335,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z5488 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6509 u24 24),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3778,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5177 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1706,Z5685,Z1706,Z1706⟩,⟨(R u56 (R u55 Z2827 55) 56),(R Z6920 u6 6),(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5302,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1950 u6 6) u40 40) u46 46),(R (R Z5803 u107 107) u117 117),(R (R (R Z1950 u6 6) u40 40) u46 46),(R (R (R Z1950 u6 6) u40 40) u46 46)⟩,(R u62 (R u57 Z3125 57) 62),Z4654⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5419 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z2256 44),(R Z6052 u6 6),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3519,Z4971⟩,⟨⟨Z1447,Z5519,Z1447,Z1447⟩,⟨Z2560,(R Z6610 u40 40),Z2560,Z2560⟩,Z3861,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5202 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1762 u106 106),(R Z5719 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2948 57),Z7055,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4286 u90 90)⟩,⟨⟨Z650,(R Z5346 u90 90),Z650,Z650⟩,⟨Z1975,Z5837,Z1975,Z1975⟩,(R u126 Z3203 126),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R Z5441 u91 91),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2344,Z6224,Z2344,Z2344⟩,Z3610,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u126 Z1535 126),Z5565,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u55 Z2619 55),(R (R (R Z6720 u4 4) u6 6) u24 24),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3976,(R (R Z5121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1600 u91 91),(R Z5623 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2700,(R (R (R Z6843 u4 4) u28 28) u40 40),Z2700,Z2700⟩,Z4120⟩,⟨⟨Z452,(R Z5258 u106 106),Z452,Z452⟩,⟨Z1848,(R (R Z5759 u106 106) u107 107),Z1848,Z1848⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4384 u106 106)⟩,⟨⟨(R u16 (R Z781 u15 15) 16),(R (R Z5377 u90 90) u106 106),(R u16 (R Z781 u15 15) 16),(R u16 (R Z781 u15 15) 16)⟩,⟨(R u57 Z2095 57),(R (R Z5956 u4 4) u6 6),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3291 126),(R Z4866 u106 106)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5472 u91 91) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2441,(R Z6452 u24 24),Z2441,Z2441⟩,Z3710,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1663 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2781 62),(R Z6889 u6 6),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5283 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1898,(R (R Z5784 u106 106) u117 117),Z1898,Z1898⟩,(R u121 Z3055 121),(R (R Z4576 u106 106) u117 117)⟩,⟨⟨Z882,(R Z5396 u90 90),Z882,Z882⟩,⟨(R u44 Z2244 44),(R Z6002 u4 4),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3428,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z5495 u91 91) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6515 u24 24) u40 40),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3809,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨Z292,(R (R Z5182 u20 20) u84 84),Z292,Z292⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R Z6925 u6 6),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64)⟩,(R Z4220 u107 107)⟩,⟨⟨Z599,Z5312,Z599,Z599⟩,⟨Z1955,(R (R Z5813 u107 107) u117 117),Z1955,Z1955⟩,(R u126 (R u121 Z3151 121) 126),Z4670⟩,⟨⟨Z1032,(R Z5423 u91 91),Z1032,Z1032⟩,⟨(R u44 Z2261 44),(R (R Z6083 u6 6) u40 40),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3563,(R Z4998 u117 117)⟩,⟨⟨(R Z1470 u30 30),(R Z5543 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2585,(R Z6636 u40 40),Z2585,Z2585⟩,Z3868,(R (R Z5102 u20 20) u84 84)⟩⟩,⟨⟨⟨Z387,(R Z5208 u91 91),Z387,Z387⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5728 u117 117),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2952 121),(R Z7129 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4306 u90 90)⟩,⟨⟨Z683,(R (R Z5353 u90 90) u106 106),Z683,Z683⟩,⟨(R u71 Z2012 71),(R Z5843 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3207 126),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨Z1105,(R (R Z5445 u91 91) u107 107),Z1105,Z1105⟩,⟨(R u126 Z2377 126),(R Z6256 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3616,(R Z5038 u117 117)⟩,⟨⟨(R u126 Z1546 126),(R Z5583 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2660 u119 119),(R Z6739 u4 4),(R Z2660 u119 119),(R Z2660 u119 119)⟩,(R Z3992 u91 91),(R (R Z5126 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1604 u91 91),Z5630,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2716 u84 84),(R Z6860 u4 4),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z477,Z5266,Z477,Z477⟩,⟨Z1856,(R (R Z5764 u106 106) u117 117),Z1856,Z1856⟩,⟨(R u57 Z3019 57),(R (R (R Z7692 u24 24) u28 28) u40 40),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5382 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2128 121),(R Z5966 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3303 126),(R Z4874 u107 107)⟩,⟨⟨Z1210,(R (R Z5479 u91 91) u107 107),Z1210,Z1210⟩,⟨(R Z2450 u107 107),Z6472,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3735,(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5167 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1692 65),(R (R Z5668 u106 106) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2789 62),(R Z6893 u6 6),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u16 Z547 16),(R Z5288 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1920 u117 117),(R Z5790 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3102,(R Z4596 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5402 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z2248 44),(R Z6018 u4 4),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3470,(R Z4952 u91 91)⟩,⟨⟨Z1358,(R (R Z5504 u91 91) u117 117),Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R Z6538 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3829,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1741,Z5701,Z1741,Z1741⟩,⟨(R u57 Z2940 57),(R (R Z6972 u6 6) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4248⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4716 u117 117)⟩,⟨⟨Z1051,(R Z5429 u91 91),Z1051,Z1051⟩,⟨Z2313,(R Z6132 u28 28),Z2313,Z2313⟩,Z3569,(R Z5014 u106 106)⟩,⟨⟨Z1487,(R Z5550 u106 106),Z1487,Z1487⟩,⟨Z2602,(R Z6653 u40 40),Z2602,Z2602⟩,Z3876,(R (R Z5109 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5218 u91 91) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1792,(R Z5739 u117 117),Z1792,Z1792⟩,⟨(R u121 Z2956 121),Z7150,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R Z702 u80 80),(R (R Z5359 u90 90) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z2024 u119 119),Z5852,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3211,(R (R Z4767 u20 20) u84 84)⟩,⟨⟨Z1115,(R (R Z5455 u91 91) u107 107),Z1115,Z1115⟩,⟨(R u126 Z2390 126),(R Z6359 u24 24),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3632,(R Z5053 u117 117)⟩,⟨⟨Z1560,(R Z5599 u107 107),Z1560,Z1560⟩,⟨(R Z2664 u119 119),(R Z6771 u4 4),(R Z2664 u119 119),(R Z2664 u119 119)⟩,(R Z4016 u107 107),(R (R Z5131 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5137 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1581,(R (R Z5613 u106 106) u117 117),Z1581,Z1581⟩,⟨(R u56 Z2672 56),(R (R (R Z6829 u4 4) u24 24) u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5243 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1816 u107 107),(R Z5748 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4342 u91 91)⟩,⟨⟨(R u71 Z746 71),(R (R Z5369 u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5864 u117 117),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3244,(R Z4797 u90 90)⟩,⟨⟨Z1124,(R Z5463 u91 91),Z1124,Z1124⟩,⟨Z2407,Z6416,Z2407,Z2407⟩,Z3649,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1639,(R Z5639 u117 117),Z1639,Z1639⟩,⟨(R u55 Z2735 55),(R Z6872 u4 4),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z5272 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1866 u108 108),(R Z5772 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3030 57),(R Z7738 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4516 u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5388 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2161 u46 46),(R (R Z5987 u4 4) u24 24),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3326,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z1235,(R (R Z5484 u91 91) u117 117),Z1235,Z1235⟩,⟨(R u44 (R u16 Z2461 16) 44),(R (R Z6495 u24 24) u28 28),(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,Z3763,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5173 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u65 Z1701 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),(R Z6899 u6 6),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z580,Z5296,Z580,Z580⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5798 u107 107) u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R Z3121 u108 108),(R Z4636 u117 117)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5414 u90 90) u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u44 Z2253 44),(R Z6036 u6 6),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3503,(R Z4964 u91 91)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5512 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2542 121),(R Z6584 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854,(R (R (R Z5094 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5198 u90 90) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1757,(R (R Z5713 u106 106) u117 117),Z1757,Z1757⟩,⟨(R u57 Z2945 57),(R Z7014 u6 6),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z635,(R Z5340 u90 90),Z635,Z635⟩,⟨Z1972,Z5831,Z1972,Z1972⟩,(R u126 Z3200 126),Z4745⟩,⟨⟨(R Z1075 u117 117),(R Z5435 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2336,Z6208,Z2336,Z2336⟩,Z3591,(R Z5020 u106 106)⟩,⟨⟨Z1498,Z5559,Z1498,Z1498⟩,⟨Z2612,Z6702,Z2612,Z2612⟩,Z3881,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5141 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1589,(R Z5618 u107 107),Z1589,Z1589⟩,⟨(R u56 Z2683 56),(R (R Z6836 u4 4) u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4088 u107 107)⟩,⟨⟨Z436,(R Z5249 u107 107),Z436,Z436⟩,⟨Z1821,(R (R Z5754 u106 106) u107 107),Z1821,Z1821⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7541 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4362 u91 91)⟩,⟨⟨(R Z754 u80 80),(R (R Z5374 u90 90) u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z2083,Z5906,Z2083,Z2083⟩,Z3260,(R Z4861 u106 106)⟩,⟨⟨Z1128,(R (R Z5467 u91 91) u106 106),Z1128,Z1128⟩,⟨Z2431,Z6440,Z2431,Z2431⟩,Z3675,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1655 u80 80),(R Z5649 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6885 u6 6),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z5277 u107 107),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1877,(R Z5778 u106 106),Z1877,Z1877⟩,(R u57 Z3034 57),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨Z864,(R Z5392 u90 90),Z864,Z864⟩,⟨(R u44 Z2198 44),(R Z5996 u4 4),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3341,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u121 Z1279 121),(R (R Z5490 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6512 u24 24),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3780,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5178 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨(R u56 (R u55 Z2830 55) 56),(R (R Z6922 u6 6) u28 28),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z596 u108 108),(R Z5303 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1951,(R Z5806 u107 107),Z1951,Z1951⟩,(R u62 (R u57 Z3129 57) 62),(R Z4658 u117 117)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5420 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z2257 44),(R Z6056 u6 6),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3528,(R Z4975 u117 117)⟩,⟨⟨Z1459,Z5531,Z1459,Z1459⟩,⟨Z2576,Z6622,Z2576,Z2576⟩,Z3862,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5204 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1763 u106 106),(R (R Z5721 u107 107) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2949 121),(R Z7063 u40 40),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4288 u90 90)⟩,⟨⟨Z651,(R (R Z5348 u90 90) u117 117),Z651,Z651⟩,⟨Z1976,(R Z5839 u117 117),Z1976,Z1976⟩,(R u126 Z3204 126),(R (R (R Z4758 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z1101 u6 6) u30 30),(R Z5442 u91 91),(R (R Z1101 u6 6) u30 30),(R (R Z1101 u6 6) u30 30)⟩,⟨Z2345,Z6226,Z2345,Z2345⟩,Z3613,(R Z5027 u107 107)⟩,⟨⟨(R u126 Z1536 126),(R Z5577 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u55 Z2620 55),(R (R Z6724 u4 4) u6 6),(R u55 Z2620 55),(R u55 Z2620 55)⟩,(R (R Z3978 u20 20) u84 84),(R (R Z5122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5146 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1601 u91 91),(R Z5624 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2706,(R Z6856 u4 4),Z2706,Z2706⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z453,Z5261,Z453,Z453⟩,⟨Z1850,(R (R Z5760 u106 106) u107 107),Z1850,Z1850⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7647 u28 28) u40 40),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4388 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2100 57),(R Z5958 u4 4),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3293 126),(R Z4869 u107 107)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5474 u91 91) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2443,(R Z6456 u28 28),Z2443,Z2443⟩,Z3713,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1666 1),(R Z5664 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6890 u6 6) u24 24),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5284 u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1899,(R (R Z5785 u106 106) u117 117),Z1899,Z1899⟩,(R (R Z3069 u91 91) u107 107),(R Z4584 u106 106)⟩,⟨⟨(R Z887 u20 20),(R Z5398 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z2245 44),(R Z6004 u4 4),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3430,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5498 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2507,(R (R Z6516 u24 24) u40 40),Z2507,Z2507⟩,Z3823,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5183 u20 20) u84 84) u117 117),Z293,Z293⟩,⟨Z1729,Z5696,Z1729,Z1729⟩,⟨(R u57 Z2935 57),(R Z6926 u6 6),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4228⟩,⟨⟨Z609,(R (R Z5313 u90 90) u91 91),Z609,Z609⟩,⟨Z1957,(R Z5816 u107 107),Z1957,Z1957⟩,(R u126 (R u121 Z3156 121) 126),Z4672⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5425 u91 91),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u44 Z2262 44),(R Z6092 u6 6),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3564,(R Z5008 u117 117)⟩,⟨⟨Z1474,(R Z5544 u106 106),Z1474,Z1474⟩,⟨Z2586,Z6644,Z2586,Z2586⟩,Z3873,(R (R (R Z5105 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5211 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1789 u3 3),Z5731,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u121 Z2953 121),(R Z7130 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4310 u90 90)⟩,⟨⟨(R Z699 u80 80),(R (R Z5354 u90 90) u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3208 126),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z1106,(R (R Z5450 u91 91) u117 117),Z1106,Z1106⟩,⟨(R u126 Z2382 126),Z6272,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3617,Z5040⟩,⟨⟨Z1553,Z5586,Z1553,Z1553⟩,⟨(R Z2661 u119 119),(R (R Z6754 u4 4) u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,(R Z4010 u106 106),(R (R Z5127 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1605 u91 91),Z5631,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6861 u4 4),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z487 u90 90),Z5267,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1857,(R Z5766 u106 106),Z1857,Z1857⟩,⟨(R u57 Z3020 57),(R (R Z7695 u24 24) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4496⟩,⟨⟨(R u65 Z843 65),(R (R Z5383 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5968 u4 4),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u126 Z3306 126),Z4887⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5480 u91 91) u107 107),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2451,(R Z6476 u40 40),Z2451,Z2451⟩,Z3737,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1694 65),(R Z5670 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2790 62),(R Z6894 u6 6),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u44 (R u16 Z553 16) 44),Z5290,(R u44 (R u16 Z553 16) 44),(R u44 (R u16 Z553 16) 44)⟩,⟨(R Z1921 u117 117),(R (R Z5792 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3115,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u44 Z2249 44),(R Z6020 u4 4),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3471,(R Z4953 u91 91)⟩,⟨⟨(R Z1363 u28 28),(R (R Z5505 u91 91) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2524 57),(R Z6560 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3830,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z298,(R (R (R Z5189 u20 20) u84 84) u117 117),Z298,Z298⟩,⟨Z1744,(R Z5703 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2941 57),(R (R Z6986 u6 6) u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4252⟩,⟨⟨Z628,(R (R Z5319 u90 90) u91 91),Z628,Z628⟩,⟨Z1963,Z5822,Z1963,Z1963⟩,(R u126 Z3195 126),(R Z4720 u117 117)⟩,⟨⟨Z1054,(R Z5430 u91 91),Z1054,Z1054⟩,⟨(R Z2316 u46 46),Z6162,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3570,(R Z5015 u106 106)⟩,⟨⟨Z1490,(R Z5551 u107 107),Z1490,Z1490⟩,⟨Z2607,(R Z6656 u40 40),Z2607,Z2607⟩,Z3877,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5220 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨(R u121 Z2957 121),(R Z7164 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z703,(R Z5362 u90 90),Z703,Z703⟩,⟨Z2057,Z5855,Z2057,Z2057⟩,(R u55 Z3229 55),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨Z1118,(R Z5458 u91 91),Z1118,Z1118⟩,⟨(R u126 Z2394 126),(R Z6362 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641,Z5056⟩,⟨⟨Z1566,Z5607,Z1566,Z1566⟩,⟨(R Z2665 u119 119),(R (R Z6796 u4 4) u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4020,(R (R Z5132 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22496 ok22496)
