import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568469331996) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 954873079279550536) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 127557845057544) (lf 44535388872717) (lf 44535388872717)) (lf 909419)) (node (node (lf 81000834017453136196747268) (lf 14227947604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362477613) (lf 8412724223781565628506) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 1044926384021225508) (lf 117112149942421) (lf 117112149942421)) (lf 7986864223)) (node (node (lf 7748434236364146507923) (lf 1008892084881113116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1130496975293464602) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 1044943978355015748) (lf 15101305037) (lf 15101305037)) (lf 3440941)) (node (node (lf 2214846491) (lf 1035922479409578028) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 138003608961118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108474425509) (lf 3391851))) (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 8486457149184428113996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097415308) (lf 8191020978444014092300) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1657385143260282928)) (node (node (lf 647199) (lf 15301689444) (lf 647199) (lf 647199)) (node (lf 1532083) (lf 137999044263944) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 909828290939273254) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 7822257251347178405932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 860289795624386718) (lf 999887086058979360) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195679) (lf 1071984269159415896) (lf 123710025195679) (lf 123710025195679)) (lf 3227973)) (node (node (lf 8191210140627843104918) (lf 954865383637680186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 1130534361642156102) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 128108608643239) (lf 3449251))) (node (node (node (lf 4630618117) (lf 123157785346106) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1026932872340865100) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1044926382947483668) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 1695919) (lf 774704905868115996) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 1130491476795719692) (lf 1499191) (lf 1499191)) (node (lf 15034163400) (lf 127555698294832) (lf 15034163400) (lf 15034163400)) (lf 3244303)) (node (node (lf 102814874558611) (lf 7822320301741961707564) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 138001058676774) (lf 15235326147) (lf 15235326147)) (lf 12986944727638820388896) (lf 3260753)) (node (node (lf 2885984291) (lf 1026932871938015296) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906181) (lf 127554086502408) (lf 128107668906181) (lf 128107668906181)) (lf 9076843046387410583718) (lf 3441023))) (node (node (node (lf 4899086345) (lf 123158724870216) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 1026937271326900308) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 6125057710773940551712) (lf 14295916739) (lf 14295916739)) (lf 206716307161204)) (node (node (lf 96767761850508) (lf 8265042150715703230492) (lf 96767761850508) (lf 96767761850508)) (node (lf 9076653869361651925158) (lf 1130491477466808342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 108863999836230) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 33537319477269) (lf 954857687056285740) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907571876035) (lf 138004279935018) (lf 125907571876035) (lf 125907571876035)) (lf 6778806307) (lf 3490139)) (node (node (lf 15369281699) (lf 1026940568519524416) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 111063023042568) (lf 120410416455883) (lf 120410416455883)) (lf 893035) (lf 981879282806915079)))) (node (node (node (node (lf 548871) (lf 112160655638556) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 8265123239698251857992) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 5903624713299868942348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909359)) (node (node (lf 112710479093893) (lf 15301640278) (lf 112710479093893) (lf 112710479093893)) (node (lf 532529) (lf 1035947768177016922) (lf 532529) (lf 532529)) (node (lf 990910679573217428) (lf 7969786163542802956324) (lf 990910679573217428) (lf 990910679573217428)) (lf 25636487262)) (node (node (lf 1243039678052057092) (lf 8412697168098940895260) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4094124077) (lf 1130511268944838682) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1071984267817238596) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 6375596059) (lf 954865381221597242) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 138001998397510) (lf 1630279) (lf 1630279)) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 1335435) (lf 126455380754476) (lf 1335435) (lf 1335435)) (node (lf 33538393350187) (lf 1026932871938097228) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 828753600296828940) (lf 6376005711) (lf 6376005711)) (lf 974899)) (node (node (lf 1187975) (lf 983146) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 138000520839176) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 127555698212902) (lf 66526963769431) (lf 66526963769431)) (lf 3211529)) (node (node (lf 86871553228934) (lf 837764095804915756) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187618913386528) (lf 1130496975964553252) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1008928926708908190) (lf 3260743)) (node (node (lf 10625756950164884652048) (lf 1008908578226700346) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 138003608223824) (lf 40136939708425) (lf 40136939708425)) (lf 135805324288199) (lf 3187075))) (node (node (node (lf 11074117765) (lf 13422362688) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 981901273039814740) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 909808493958610964) (lf 5436448841) (lf 5436448841)) (lf 958549)) (node (node (lf 2214731789) (lf 8412553052910864777244) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1130500272888872972) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 7969876242132420296752) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 7822338316140471222316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 1130514568285077542) (lf 14161633475) (lf 14161633475)) (lf 141302345490593) (lf 3424597)) (node (node (lf 12013838499) (lf 981901273039798336) (lf 12013838499) (lf 12013838499)) (node (lf 127557845983428) (lf 101166210138120) (lf 127557845983428) (lf 127557845983428)) (lf 128108541542600) (lf 12482723847))) (node (node (node (lf 221195) (lf 116561923440716) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 1035947767908483158) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 747685504442744864) (lf 981901281160872082) (lf 981901281160872082)) (lf 2056379)) (node (node (lf 3422724115) (lf 918820091662532636) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1130500273559961622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 127556906319946) (lf 6241869853) (lf 6241869853)) (lf 3277089)) (node (node (lf 33537050976269) (lf 94565114232876) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111747322053) (lf 1130511270421233712) (lf 117111747322053) (lf 117111747322053)) (lf 15369789603) (lf 3408225)) (node (node (lf 15369281669) (lf 123153356161088) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 130854232637448) (lf 981897982156300426) (lf 981897982156300426)) (lf 893029) (lf 102263910498362)))) (node (node (node (node (lf 286739) (lf 125354795368476) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1008916275747618888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 6493920523659648335884) (lf 121509793849485) (lf 121509793849485)) (lf 131407076245678)) (node (node (lf 7526974222789667537028) (lf 123159932829786) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1035951066711900256) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 1071984265669754916) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 10537312389) (lf 8486511165991677591580) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 1130534358689366042) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 1044953874094030918) (lf 6510338139) (lf 6510338139)) (lf 3375425)) (node (node (lf 12819112095) (lf 1035930175722225722) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 16846225598) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1062975421309026468) (lf 3457393))) (node (node (node (lf 1597603) (lf 109963377180726) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 8265123241897275113548) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 972878683977744396) (lf 7449731147) (lf 7449731147)) (lf 2023651)) (node (node (lf 1302667) (lf 7527046286976412385308) (lf 1302667) (lf 1302667)) (node (lf 12416606373) (lf 138002265882632) (lf 12416606373) (lf 12416606373)) (node (lf 66526426865737) (lf 1044953871946547238) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 50029725442067) (lf 94563771875372) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 1130511269615927332) (lf 5033730115) (lf 5033730115)) (lf 53332690051105) (lf 3162443)) (node (node (lf 88521290514576) (lf 954873077803057216) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852101) (lf 138004683096174) (lf 48933703852101) (lf 48933703852101)) (lf 131407143526567) (lf 3416479))) (node (node (node (lf 13221798021) (lf 15301640256) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 116556286312532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 972878684648833046) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147479)) (node (node (lf 3288473609) (lf 954848888547180572) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 999876090942701580) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 972874282441506864) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 8043618172539877081226) (lf 918828889097732140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 1130500274902138922) (lf 46734412161093) (lf 46734412161093)) (lf 1013431976714764448) (lf 3490135)) (node (node (lf 15235080355) (lf 116555346772032) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 101166881308680) (lf 50032947060803) (lf 50032947060803)) (lf 15638249672) (lf 1138774))) (node (node (node (lf 1269899) (lf 125358016593996) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1035951066443415638) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 972878685319921696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711431637323710524)) (node (node (lf 10403094675) (lf 918820093004709916) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1130512368188047382) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 130857454469230) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 86322065875085) (lf 8486484153190006341676) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 999895882152001584) (lf 117111478853765) (lf 117111478853765)) (lf 1876069) (lf 3375461)) (node (node (lf 6912663591) (lf 126450951569472) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921925) (lf 972885277557686280) (lf 44535388921925) (lf 44535388921925)) (lf 7315693613) (lf 981896878281670732)))) (node (node (node (node (lf 1138821) (lf 102266124582956) (lf 1138821) (lf 1138821)) (node (lf 102816082649251) (lf 109959216709704) (lf 102816082649251) (lf 102816082649251)) (node (lf 990904631520952460) (lf 7305577262904345001996) (lf 990904631520952460) (lf 990904631520952460)) (lf 7449976913)) (node (node (lf 647185) (lf 125359358771296) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 126451891126374) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1044931881713664038) (lf 52232641372183) (lf 52232641372183)) (lf 3285391)) (node (node (lf 954848892909928580) (lf 1026906484061798428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015844192430) (lf 1130500274231050272) (lf 105015844192430) (lf 105015844192430)) (node (lf 6376054863) (lf 999917870841004112) (lf 6376054863) (lf 6376054863)) (lf 3522881)) (node (node (lf 14966579355) (lf 918836585679126586) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 1130514570432561222) (lf 927851487757353094) (lf 927851487757353094)) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 8412724216084984234060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 127552744718348) (lf 13893198023) (lf 13893198023)) (lf 2056403)) (node (node (lf 1433735) (lf 8264916049926136627228) (lf 1433735) (lf 1433735)) (node (lf 12349489316) (lf 16846225416) (lf 12349489316) (lf 12349489316)) (node (lf 123709622493385) (lf 1044931881982099498) (lf 123709622493385) (lf 123709622493385)) (lf 3293453)) (node (node (lf 85232590831888008332066826) (lf 1035922479140831276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 1130534359360454692) (lf 6644392003) (lf 6644392003)) (lf 53332555735073) (lf 3391821)) (node (node (lf 123156108132496) (lf 109959216431168) (lf 123156108132496) (lf 123156108132496)) (node (lf 12101460473106039095364) (lf 738678302235164680) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 135805189808295) (lf 3539325))) (node (node (node (lf 581639) (lf 112163608428616) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 8486511196778003169364) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1071984264730230806) (lf 5704933395) (lf 5704933395)) (lf 974903)) (node (node (lf 5436219409) (lf 1026906483658850332) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 138001461182484) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675162) (lf 891820490707484740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326231)) (node (node (lf 33537319477275) (lf 8265096202707324796972) (lf 33537319477275) (lf 33537319477275)) (node (lf 97926090784102505085681668) (lf 1130512369530224682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1859683) (lf 3359067)) (node (node (lf 1351717) (lf 125351037157440) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 972874282441244680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355938164705535475754) (lf 1138794))) (node (node (node (lf 42334217805837) (lf 119860995244116) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 125352379449430) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 127554086895648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105581)) (node (node (lf 12013723795) (lf 8486457122796149047324) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1130534358420930582) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 127557845893208) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 990879889489084556) (lf 1008900881645305900) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 16845881528) (lf 125907840311429) (lf 125907840311429)) (lf 13134604253569890156580) (lf 3506533)) (node (node (lf 819750800901554310) (lf 918844282260521032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 127556636950536) (lf 51132458688581) (lf 51132458688581)) (lf 15906480301) (lf 9329000534))))) (node (node (node (node (node (lf 90117) (lf 100066027552796) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 954873080219074632) (lf 2617548809) (lf 2617548809)) (node (lf 51132727140365) (lf 130857453862920) (lf 51132727140365) (lf 51132727140365)) (lf 909415)) (node (node (lf 95118293082253) (lf 14228062292) (lf 95118293082253) (lf 95118293082253)) (node (lf 401453) (lf 8486511200076538052698) (lf 401453) (lf 401453)) (node (lf 119311307415701) (lf 1044928583044513828) (lf 119311307415701) (lf 119311307415701)) (lf 210014640652382)) (node (node (lf 1220629) (lf 1026906483659030556) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1130500273828397082) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304989) (lf 972885277557784644) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 2214846487) (lf 1035922480349102124) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 16846225592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 125909316706469) (lf 3441003))) (node (node (node (lf 1335431) (lf 11543429164) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 954875278302806092) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1044916486805815308) (lf 1695823) (lf 1695823)) (lf 202317387923504)) (node (node (lf 647215) (lf 15301804132) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 137999446966280) (lf 1466531) (lf 1466531)) (node (lf 48934106603593) (lf 101166210482214) (lf 48934106603593) (lf 48934106603593)) (lf 3514795)) (node (node (lf 10256777044239291965446) (lf 8043618180232095678508) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738221944865) (lf 1130525562998865952) (lf 35738221944865) (lf 35738221944865)) (lf 123160269373646) (lf 3162439)) (node (node (lf 1318945) (lf 981886979388653626) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 138002265931850) (lf 1646665) (lf 1646665)) (lf 135805726957799) (lf 3473785))) (node (node (node (lf 4630683653) (lf 125356808634426) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1026932873280389196) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 1044931880505704468) (lf 16040845519) (lf 16040845519)) (lf 1126035161941164210)) (node (node (lf 7600842271574581133446) (lf 837755296893321244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396180759362289702) (lf 1130493675819008012) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1794139) (lf 1071957878195994672) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 120407060603027) (lf 8043681230626878980140) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 138001461329958) (lf 13624729795) (lf 13624729795)) (lf 123710025212121) (lf 3342673)) (node (node (lf 2886000675) (lf 112157300195392) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303684) (lf 101166075904008) (lf 118760746303684) (lf 118760746303684)) (lf 9076870068535266164902) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 125357748158536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 1035944469642133588) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 6493992592248802672672) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583256)) (node (node (lf 1204243) (lf 8486403079600620503068) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1130493676490096662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 972886383511928902) (lf 6510321755) (lf 6510321755)) (lf 3178785)) (node (node (lf 51129505521685) (lf 981879282807259180) (lf 51129505521685) (lf 51129505521685)) (node (lf 117111747289283) (lf 1130534359763107882) (lf 117111747289283) (lf 117111747289283)) (lf 7181492323) (lf 3318163)) (node (node (lf 11611185285) (lf 119853881704512) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 12348686344) (lf 120410282221763) (lf 120410282221763)) (lf 7315742821) (lf 981879286095626284)))) (node (node (node (node (lf 155659) (lf 116558702215196) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 981894677043822664) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 6051198665889813790732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449960551)) (node (node (lf 112711552835717) (lf 15435874390) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 1035947769116541018) (lf 97318457409680) (lf 97318457409680)) (node (lf 972894631594852500) (lf 1044931881579446308) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105568)) (node (node (lf 10537312403) (lf 8486484144393913319452) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 1130512368456482842) (lf 4094124061) (lf 4094124061)) (node (lf 8265136760400524181660) (lf 972886377069412422) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391803)) (node (node (lf 6375596055) (lf 102260353269818) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 138002266832970) (lf 56630687899719) (lf 56630687899719)) (lf 1062977070778040516) (lf 3375473))) (node (node (node (lf 1597579) (lf 11543593004) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1035940071327055948) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1044926382410612748) (lf 7449747535) (lf 7449747535)) (lf 811091)) (node (node (lf 1302673) (lf 6862963500321660567580) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 16845832200) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 1071957877524906022) (lf 66526426882121) (lf 66526426882121)) (lf 3227913)) (node (node (lf 100066162565254) (lf 900814488306450476) (lf 100066162565254) (lf 100066162565254)) (node (lf 1441187618913386528) (lf 1130500274499485732) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 123160269275294) (lf 3293511)) (node (node (lf 10625756967207516225552) (lf 1008908579166224442) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852103) (lf 138004682096720) (lf 48933703852103) (lf 48933703852103)) (lf 135805324288167) (lf 3219847))) (node (node (node (lf 13221601413) (lf 13690830912) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 1008922871206690900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223437) (lf 127553281589268) (lf 6510223437) (lf 6510223437)) (lf 2023543)) (node (node (lf 3288473613) (lf 837755299711893532) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 138001461116940) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625000986) (lf 1044942877501194288) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195157)) (node (node (lf 8043492070650799079562) (lf 8043699245025388494892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 137999850012710) (lf 15235375299) (lf 15235375299)) (lf 123709890961569) (lf 3473749)) (node (node (lf 15235063971) (lf 1008922871206674496) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 972868784883023880) (lf 1663051) (lf 1663051)) (lf 15638249700) (lf 13422911560))) (node (node (node (lf 352267) (lf 13690912844) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 119853881704534) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8191102054232423186464) (lf 1744981) (lf 1744981)) (lf 893021)) (node (node (lf 5570207763) (lf 8043699236229295472668) (lf 5570207763) (lf 5570207763)) (node (lf 1515702) (lf 138001058545686) (lf 1515702) (lf 1515702)) (node (lf 6510321749) (lf 118759604551760) (lf 6510321749) (lf 6510321749)) (lf 3326241)) (node (node (lf 51129237020685) (lf 94566053756972) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840344261) (lf 1130512369932877872) (lf 125907840344261) (lf 125907840344261)) (lf 15504007363) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 1035953265466703936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 15570812936) (lf 981896882577490058) (lf 981896882577490058)) (lf 893005) (lf 112159514787904)))) (node (node (node (node (lf 548883) (lf 126454307012636) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 1026930674257133640) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 828743704692031500) (lf 130305886871693) (lf 130305886871693)) (lf 16040706222)) (node (node (lf 7527046280383705464964) (lf 125358956118106) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879694480) (lf 1035951067651424352) (lf 11879694480) (lf 11879694480)) (node (lf 52232775720983) (lf 828755801064947750) (lf 52232775720983) (lf 52232775720983)) (lf 3219847)) (node (node (lf 117108525670533) (lf 1008892085552283676) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911309487) (lf 1130493677161185312) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338135) (lf 1071984267951456326) (lf 6510338135) (lf 6510338135)) (lf 3408193)) (node (node (lf 14966595743) (lf 102261695447098) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 138004682752110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1062977070777794724) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 116560447045686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8412697194487219961932) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 127555697999884) (lf 6375989319) (lf 6375989319)) (lf 2023635)) (node (node (lf 1433739) (lf 7822194192156302082076) (lf 1433739) (lf 1433739)) (node (lf 12416606357) (lf 16844980232) (lf 12416606357) (lf 12416606357)) (node (lf 66526963769417) (lf 1071984265803972646) (lf 66526963769417) (lf 66526963769417)) (lf 3195149)) (node (node (lf 50031738724379) (lf 981879282807078956) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1130512369127571492) (lf 5033746499) (lf 5033746499)) (lf 53332690018385) (lf 3195211)) (node (node (lf 1008894837821505680) (lf 109956934729792) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 666609712007053320) (lf 44535120437257) (lf 44535120437257)) (lf 127008828350631) (lf 3441021))) (node (node (node (lf 73735) (lf 15435874368) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 8265123246295321624660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 127555698081814) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 5435957257) (lf 85767678853148) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 1130534357749841932) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1044953872617635888) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 1286173) (lf 918828890037256236) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 138001058709546) (lf 55530505183301) (lf 55530505183301)) (lf 1153045214564941984) (lf 3178841)) (node (node (lf 12013887651) (lf 116556286296128) (lf 12013887651) (lf 12013887651)) (node (lf 58829040083011) (lf 882802288551657480) (lf 58829040083011) (lf 58829040083011)) (lf 15638233288) (lf 868359))) (node (node (node (lf 1400971) (lf 13691076684) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 123152416637014) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 999900283084193824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105595)) (node (node (lf 12013707411) (lf 918820093944234012) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272303001642) (lf 1130514567211335702) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241820701) (lf 127556503715908) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 88521223348365) (lf 981879283881033772) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 1130525564072607792) (lf 125907571875973) (lf 125907571875973)) (lf 59930162274341) (lf 3391845)) (node (node (lf 88859811120685952352403462) (lf 8053932096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140427) (lf 127556502716424) (lf 51132727140427) (lf 51132727140427)) (lf 7315497005) (lf 1008918476045942860)))) (node (node (node (node (lf 1204357) (lf 11543248940) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 8043735291414593568844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 7453151215494289850380) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7449747505)) (node (node (lf 253963) (lf 126458870415456) (lf 253963) (lf 253963)) (node (lf 3959840803) (lf 16845283336) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 104465954029606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163)) (node (node (lf 1237015) (lf 1035913683316555804) (lf 1237015) (lf 1237015)) (node (lf 105015844192414) (lf 138001461280800) (lf 105015844192414) (lf 105015844192414)) (node (lf 6376054815) (lf 127557845057616) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 12819095703) (lf 8043735281518988918842) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 138001997496390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13208400242012121219110) (lf 3375481))) (node (node (node (lf 4630585349) (lf 12214681654) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 8486511192379956658252) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1044953870201716748) (lf 14966972619) (lf 14966972619)) (lf 2056371)) (node (node (lf 1695879) (lf 8412490002516081475612) (lf 1695879) (lf 1695879)) (node (lf 12349489300) (lf 138004682096648) (lf 12349489300) (lf 12349489300)) (node (lf 123159866671304) (lf 127555698245674) (lf 123159866671304) (lf 123159866671304)) (lf 3326221)) (node (node (lf 85232590957989897477251082) (lf 94565114052652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 1130496976098770982) (lf 13356277955) (lf 13356277955)) (lf 53332287299617) (lf 3178833)) (node (node (lf 123156108116112) (lf 954875276826345536) (lf 123156108116112) (lf 123156108116112)) (node (lf 119310502125765) (lf 747685501624123400) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266394310) (lf 3359103))) (node (node (node (lf 1237127) (lf 116561655005256) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1008922871877861460) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 828753601236353050) (lf 6107619411) (lf 6107619411)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1035913683047809052) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 999880488989212692) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 107764488208452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162395)) (node (node (lf 51129505521691) (lf 8412670155297269645356) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926681079912863791333380) (lf 1130514568553513002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6913040483) (lf 3391835)) (node (node (lf 6778363941) (lf 7114244160) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 127555160375304) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13355938164705535279146) (lf 1106040))) (node (node (node (lf 80999653353768227677749252) (lf 123159530176596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477615) (lf 126450951569494) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530437) (lf 1071984265401319456) (lf 119311307530437) (lf 119311307530437)) (lf 2105565)) (node (node (lf 14161207443) (lf 954848890023739420) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 1130491477735243802) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 127558248546398) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 990878240020267148) (lf 1008900882584829996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 138001998348358) (lf 125908377182341) (lf 125908377182341)) (lf 107598678076771388835266596) (lf 3539301)) (node (node (lf 1035923583015338118) (lf 918844283200045128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 972888576092618760) (lf 42336231399437) (lf 42336231399437)) (lf 130307430383788) (lf 1008926172627337306))))) (node (node (node (node (node (lf 155653) (lf 10469507100) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 1008916274136924232) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162573) (lf 5534689831825006821388) (lf 59928820162573) (lf 59928820162573)) (lf 7449927727)) (node (node (lf 112710479126669) (lf 14630469718) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477613) (lf 1008926170412744794) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 828759099465662500) (lf 121510330671253) (lf 121510330671253)) (lf 25636552814)) (node (node (lf 1243008891726479364) (lf 85769021210652) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1126002723126591642) (lf 138001058578458) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 127556502814788) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 6375612447) (lf 94566053920812) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 138004682702958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307766132901) (lf 3457387))) (node (node (node (lf 1597575) (lf 119858310889516) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 954875279242330188) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8781316788803793485836) (lf 5436465227) (lf 5436465227)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 15435907174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 137999715434504) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 972878685722574886) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 8264979109117012951084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223011888) (lf 1130534359092019232) (lf 175926223011888) (lf 175926223011888)) (lf 1008928926708908190) (lf 3211591)) (node (node (lf 53330676293661) (lf 8265123232001670463546) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 1130525565817438282) (lf 44535120453701) (lf 44535120453701)) (lf 131407277777095) (lf 3506553))) (node (node (node (lf 4630814725) (lf 12483117114) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1035940071595622476) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 7453367392674450538516) (lf 6510223439) (lf 6510223439)) (lf 991349)) (node (node (lf 1187857) (lf 7822257242551085383708) (lf 1187857) (lf 1187857)) (node (lf 1396180759362289686) (lf 1130494775330652172) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52233044189259) (lf 7305793455477668479024) (lf 52233044189259) (lf 52233044189259)) (lf 3293455)) (node (node (lf 120409073885339) (lf 8265042159511796252716) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 1130511269750145062) (lf 14161600707) (lf 14161600707)) (lf 141302345490649) (lf 3375445)) (node (node (lf 11208532131) (lf 112158239719488) (lf 11208532131) (lf 11208532131)) (node (lf 127556839325892) (lf 972867685371379720) (lf 127556839325892) (lf 127556839325892)) (lf 9076870067985174806694) (lf 3506559))) (node (node (node (lf 1138699) (lf 13422641224) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 116556286476372) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 6494001599448057430048) (lf 14698569923) (lf 14698569923)) (lf 206716307144792)) (node (node (lf 1543675923) (lf 900805694495195164) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1130494776001740822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 127556637884486) (lf 6241869909) (lf 6241869909)) (lf 3211553)) (node (node (lf 33537319477261) (lf 1008900880974135340) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907840311491) (lf 138001058758704) (lf 125907840311491) (lf 125907840311491)) (lf 15504023779) (lf 3342687)) (node (node (lf 15369347237) (lf 119854821228608) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 118759604551688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315742797) (lf 94567328989228)))) (node (node (node (node (lf 286731) (lf 10469687324) (lf 286731) (lf 286731)) (node (lf 58827831894059) (lf 981894677983346760) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114897932) (lf 6124985642184786214924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040902862)) (node (node (lf 112711552966797) (lf 868438) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 119854821359706) (lf 11879694508) (lf 11879694508)) (node (lf 990909030104334484) (lf 1044942876695887908) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162371)) (node (node (lf 117108525670547) (lf 981870487788011548) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 1130514567479771162) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 127556637032518) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 10805829787) (lf 1008908577555349562) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 16845881424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1062977070778040484) (lf 3408241))) (node (node (node (lf 1335443) (lf 11543707692) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 112157300277324) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 1044928581433901068) (lf 5302214727) (lf 5302214727)) (lf 13651122103079349665842)) (node (node (lf 1433745) (lf 774704902110019612) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 16845881352) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 7969903258232626429990) (lf 53332287332425) (lf 53332287332425)) (lf 3260681)) (node (node (lf 819742003734659206) (lf 918828887084367916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 138001058660388) (lf 1597507) (lf 1597507)) (lf 122610177917086) (lf 3342663)) (node (node (lf 123705863954589) (lf 1035930175990972474) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453641) (lf 138004280361054) (lf 44535120453641) (lf 44535120453641)) (lf 128108608413863) (lf 3375485))) (node (node (node (lf 11074183301) (lf 14227767360) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 1026937269984608340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223433) (lf 1071984264596013076) (lf 6510223433) (lf 6510223433)) (lf 991351)) (node (node (lf 5435957261) (lf 900805692213428252) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1130512367516958732) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 891809488611885104) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227925)) (node (node (lf 8043618172539944263818) (lf 8265060173910305767468) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8338874188302428700867) (lf 1130525563401519142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 141302345441441) (lf 3490133)) (node (node (lf 11476983971) (lf 1026937269984591936) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 127554489204744) (lf 50033081294923) (lf 50033081294923)) (lf 128108541542600) (lf 704519))) (node (node (node (lf 614411) (lf 119860458373196) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 119854821228630) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 1044926383752790048) (lf 51133264076869) (lf 51133264076869)) (lf 892989)) (node (node (lf 1812127763) (lf 8412634117704157593628) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 138001461198870) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 15570763856) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 88521223397525) (lf 8265123224305089069100) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713432342661) (lf 1130514568956166192) (lf 112713432342661) (lf 112713432342661)) (lf 15504007331) (lf 3490145)) (node (node (lf 3691307043) (lf 125351439925312) (lf 3691307043) (lf 3691307043)) (node (lf 981897982089117834) (lf 891820483057057800) (lf 981897982089117834) (lf 981897982089117834)) (lf 892973) (lf 9329115200)))) (node (node (node (node (lf 548899) (lf 10469851164) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 1035937872572366920) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 855765302456254476) (lf 121509793800333) (lf 121509793800333)) (lf 131407076245678)) (node (node (lf 7527046286980775231620) (lf 14630600794) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879678096) (lf 123153356243040) (lf 11879678096) (lf 11879678096)) (node (lf 48934106488855) (lf 828759099599880230) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 14295474325) (lf 1008892086491807772) (lf 14295474325) (lf 14295474325)) (node (lf 105015911309471) (lf 1130494776672829472) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690001951) (lf 999910174259544138) (lf 53332690001951) (lf 53332690001951)) (lf 3440961)) (node (node (lf 10671579287) (lf 7822338323837052616762) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 1130512371275055172) (lf 127007083520195) (lf 127007083520195)) (lf 1892455) (lf 3359091))) (node (node (node (lf 872488965) (lf 12214517814) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 981896876067078220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 1044942875085275148) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 1695883) (lf 774704903586414620) (lf 1695883) (lf 1695883)) (node (lf 12013838485) (lf 138003205521416) (lf 12013838485) (lf 12013838485)) (node (lf 12691792317210438565960) (lf 828759099868315690) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244301)) (node (node (lf 50031738740763) (lf 1008900880973955116) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 1130514568150859812) (lf 6644359235) (lf 6644359235)) (lf 53332690018337) (lf 3244363)) (node (node (lf 123156108132508) (lf 981894675969933376) (lf 123156108132508) (lf 123156108132508)) (node (lf 48933166948361) (lf 127552744161288) (lf 48933166948361) (lf 48933166948361)) (lf 135805726941383) (lf 3473789))) (node (node (node (lf 188423) (lf 868416) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 981901274113589332) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1044942875756363798) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 3288604689) (lf 981870486714056732) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 1130485979774369812) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1071984266475061296) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 18143888236565) (lf 954857684774584364) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 138001461362730) (lf 55531042054213) (lf 55531042054213)) (lf 1153045214564909216) (lf 3277145)) (node (node (lf 15235113123) (lf 119852807929920) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 891809487940616200) (lf 58829979623499) (lf 58829979623499)) (lf 61030076604459) (lf 1106026))) (node (node (node (lf 1663115) (lf 13691191372) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 123153356161110) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 127555698163744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056429)) (node (node (lf 14161191059) (lf 8043735265026314502172) (lf 14161191059) (lf 14161191059)) (node (lf 1414163272303001626) (lf 137998776270870) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6241755165) (lf 127556637933638) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 121506840682637) (lf 981879284820557868) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 138004279984176) (lf 125908377247941) (lf 125908377247941)) (lf 13134604257418382426180) (lf 3424613)) (node (node (lf 127005875298467) (lf 7822338331533634011208) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162635) (lf 108857020432392) (lf 59928820162635) (lf 59928820162635)) (lf 15906676941) (lf 1008922871206674443)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 8265096220299510841420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464460) (lf 666609716033650700) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 202317522370640)) (node (node (lf 385035) (lf 15033253984) (lf 385035) (lf 385035)) (node (lf 3959840787) (lf 137998776573974) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 882806693175001126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 47830836371475) (lf 837764092986343468) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015844126878) (lf 1130512368859136032) (lf 105015844126878) (lf 105015844126878)) (node (lf 105784551419033653416149022) (lf 130857453862992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 14966579351) (lf 8265096210403906191418) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 1130525565549002822) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407277777123) (lf 3408249))) (node (node (node (lf 1409392645) (lf 12214796342) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1008918473831350348) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1071984264059142156) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 11946721428) (lf 1130484879725854732) (lf 11946721428) (lf 11946721428)) (node (lf 15034163412) (lf 909828291610361904) (lf 15034163412) (lf 15034163412)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 94566053576748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1130500274633703462) (lf 13624713411) (lf 13624713411)) (lf 12986944728738600517712) (lf 3211601)) (node (node (lf 1335331) (lf 981896874993221696) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 792721498568917000) (lf 128106595147973) (lf 128106595147973)) (lf 9076870068535266394278) (lf 3383707))) (node (node (node (lf 1368199) (lf 13422477384) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1008922872817385556) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 972878684917268506) (lf 5839151123) (lf 5839151123)) (lf 16577781943)) (node (node (lf 11879456909) (lf 85769021030428) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 1130534358286712852) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 972885284000301124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 15944730714125) (lf 8486457131592242069548) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 138000118448170) (lf 112713432342723) (lf 112713432342723)) (lf 7181475939) (lf 3440987)) (node (node (lf 11611185315) (lf 8053768256) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 107764488110088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13355929156955920744490) (lf 1138808))) (node (node (node (lf 81000833945388945089052676) (lf 125358553464916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401455) (lf 126451891093590) (lf 401455) (lf 401455)) (node (lf 119311307530389) (lf 828753601907441700) (lf 119311307530389) (lf 119311307530389)) (lf 1941725)) (node (node (lf 12013756563) (lf 954848890963263516) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1130493676758532122) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 891820483728162884) (lf 14832853149) (lf 14832853149)) (lf 3375405)) (node (node (lf 990879889489035404) (lf 1026915280154820652) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 138002266783818) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13134604257418382180388) (lf 3457383)) (node (node (lf 1035927981061849222) (lf 954873077937373256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 118753162035208) (lf 51132727140421) (lf 51132727140421)) (lf 1957999) (lf 1026940571136852058))))) (node (node (node (node (node (lf 548869) (lf 109961632350236) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 109958277021768) (lf 3288637449) (lf 3288637449)) (node (lf 51132458639373) (lf 5682263784414951669772) (lf 51132458639373) (lf 51132458639373)) (lf 909391)) (node (node (lf 112711552868493) (lf 15033172054) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 1008926171352268890) (lf 4362477585) (lf 4362477585)) (node (lf 990910679573217476) (lf 7231916400593078714404) (lf 990910679573217476) (lf 990910679573217476)) (lf 25636552798)) (node (node (lf 10182981046450943836164) (lf 8265123215508996046876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 138001461231642) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 1044953873959813188) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 2080595991) (lf 918836583665762362) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 138001864179780) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 128108474179749) (lf 3506539))) (node (node (node (lf 1204363) (lf 123156845821996) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 981896874993303628) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1044925282898968588) (lf 5436465223) (lf 5436465223)) (lf 974931)) (node (node (lf 1187979) (lf 15436021862) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 137999849668616) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 999900283486847014) (lf 53332287348809) (lf 53332287348809)) (lf 3178761)) (node (node (lf 819742003734659206) (lf 8486340038001930223660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223011872) (lf 1130494776941264932) (lf 175926223011872) (lf 175926223011872)) (lf 123160269373598) (lf 3227975)) (node (node (lf 10625612834976808796176) (lf 981886980462428218) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 1130534361910591562) (lf 48933166964805) (lf 48933166964805)) (lf 131407277777063) (lf 3539321))) (node (node (node (lf 10000375941) (lf 12483231802) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 112158239965260) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 882786896194338836) (lf 53331750395977) (lf 53331750395977)) (lf 958565)) (node (node (lf 1140957193) (lf 8043618171436002656284) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1130496974353940492) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 882802289357127728) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 120409073868947) (lf 900814491527741484) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 1130512369261789222) (lf 15235342531) (lf 15235342531)) (lf 123710025179297) (lf 3391829)) (node (node (lf 11476967587) (lf 116554004594752) (lf 11476967587) (lf 11476967587)) (node (lf 127557845983430) (lf 127554354970632) (lf 127557845983430) (lf 127557845983430)) (lf 128108608659657) (lf 3539327))) (node (node (node (lf 106507) (lf 13422755912) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1026940568519524438) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 828753601639006240) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 1812111379) (lf 7822338307344378200092) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1130496975025029142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 972888582535184458) (lf 6241869901) (lf 6241869901)) (lf 3244321)) (node (node (lf 51129505521677) (lf 1026915279752052780) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377182403) (lf 138001461411888) (lf 125908377182403) (lf 125908377182403)) (lf 15369789635) (lf 3375457)) (node (node (lf 125905692565637) (lf 123152416636992) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 15570763784) (lf 927853687049044106) (lf 927853687049044106)) (lf 7315742765) (lf 94567329103916)))) (node (node (node (node (lf 548875) (lf 123155772080156) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 1008916274808094792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 6272559594774731063308) (lf 112713566560397) (lf 112713566560397)) (lf 16040902830)) (node (node (lf 6346382602072256233604) (lf 983126) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 1026943868396666976) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573102740) (lf 1044953871812329508) (lf 990910679573102740) (lf 990910679573102740)) (lf 3187075)) (node (node (lf 14295408787) (lf 8412724189696705167388) (lf 14295408787) (lf 14295408787)) (node (lf 4362575901) (lf 1130525562596212762) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 1071965570347958342) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 10805829783) (lf 1026922976333267002) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 138003609010270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1044961022799544484) (lf 3441009))) (node (node (node (lf 1597587) (lf 12214337590) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 112158239801420) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1044931879968833548) (lf 6375989323) (lf 6375989323)) (lf 2056439)) (node (node (lf 1695889) (lf 7379472334386467536924) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 138001863180296) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 127554489548838) (lf 66526963769429) (lf 66526963769429)) (lf 3326217)) (node (node (lf 1269787) (lf 954857684640202796) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 138001461313572) (lf 4765294659) (lf 4765294659)) (lf 1843297) (lf 3457353)) (node (node (lf 123705863938193) (lf 918844280247222336) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 1130534363252768862) (lf 48933166964745) (lf 48933166964745)) (lf 131407143526599) (lf 3391869))) (node (node (node (lf 13221666949) (lf 704576) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 116555346788436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223377) (lf 828753600967917590) (lf 6510223377) (lf 6510223377)) (lf 8121147495)) (node (node (lf 2214731785) (lf 918820090991345692) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 137998105182220) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 7969903263730184568880) (lf 122610245066955) (lf 122610245066955)) (lf 3277077)) (node (node (lf 8043618171440365453450) (lf 8412634126500250615852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 1130534359494672422) (lf 1613893) (lf 1613893)) (lf 1153045214564942040) (lf 3359063)) (node (node (lf 12013854883) (lf 1035944469373550656) (lf 12013854883) (lf 12013854883)) (node (lf 58829174317131) (lf 101166478606344) (lf 58829174317131) (lf 58829174317131)) (lf 128108541542600) (lf 704523))) (node (node (node (lf 1155211) (lf 123158993305676) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1026943867054456918) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1044931881311010848) (lf 48933972254741) (lf 48933972254741)) (lf 761917)) (node (node (lf 10134659219) (lf 8486421093999130017820) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 1130511268676403222) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321693) (lf 127557845844056) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 88521223397517) (lf 8412697176895033917484) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 138000521101360) (lf 125908377215173) (lf 125908377215173)) (lf 1035953273856082082) (lf 3514795)) (node (node (lf 3691372583) (lf 125352379449408) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 107757508788232) (lf 1679437) (lf 1679437)) (lf 7315693645) (lf 109960491778120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469965852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 1035937873511891016) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097464516) (lf 7231790286609372577804) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 131407076245678)) (node (node (lf 253969) (lf 14630715482) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 125352379498596) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 7969786164642314584102) (lf 47834326425623) (lf 47834326425623)) (lf 3252619)) (node (node (lf 14295408773) (lf 8486529180390187106332) (lf 14295408773) (lf 14295408773)) (node (lf 860289795624386718) (lf 1130496975696117792) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087639) (lf 1071984268219891786) (lf 6376087639) (lf 6376087639)) (lf 3473729)) (node (node (lf 12819095707) (lf 8486421110491804434490) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 138001863278660) (lf 127007486189767) (lf 127007486189767)) (lf 61029808365639) (lf 3506547))) (node (node (node (lf 1409359877) (lf 119858981978166) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 981896877006602316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 1044946173620207628) (lf 7449862223) (lf 7449862223)) (lf 2056419)) (node (node (lf 1302663) (lf 8043555121041219354652) (lf 1302663) (lf 1302663)) (node (lf 12416491669) (lf 138003608223752) (lf 12416491669) (lf 12416491669)) (node (lf 12691900407449987498056) (lf 855780697632538666) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3260685)) (node (node (lf 85231410240267290920763402) (lf 1026915279751872556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 1130525563267301412) (lf 5570650179) (lf 5570650179)) (lf 53332689952801) (lf 3260747)) (node (node (lf 1008894837821505680) (lf 1008916274136809536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852041) (lf 127553281097736) (lf 48933703852041) (lf 48933703852041)) (lf 131407143297191) (lf 3506557))) (node (node (node (lf 319495) (lf 983104) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 981901275053113428) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 127553415806998) (lf 6107603027) (lf 6107603027)) (lf 974935)) (node (node (lf 5436088337) (lf 1008892084880932892) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1130491477332590612) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 15570813112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 18143888236557) (lf 8043735273822407524396) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1130511270018580522) (lf 55531042086981) (lf 55531042086981)) (lf 1153045214430691488) (lf 3342681)) (node (node (lf 8338730055520019054755) (lf 123151745466432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 96762392346632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13355938164705535475786) (lf 868363))) (node (node (node (lf 1155085) (lf 14227783764) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 125351439925334) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1044942876427452448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056413)) (node (node (lf 10403111059) (lf 8412670146501176623132) (lf 10403111059) (lf 10403111059)) (node (lf 1414163272302936090) (lf 1130525562327777302) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101305051) (lf 15570813008) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 990879889489084564) (lf 8412724198492798189612) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 1130534360165761072) (lf 117111747289221) (lf 117111747289221)) (lf 13134604257418382426148) (lf 3457381)) (node (node (lf 127005875364007) (lf 8265060189303468556360) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 972886377069330440) (lf 44535388921869) (lf 44535388921869)) (lf 15906676909) (lf 123151745466379)))) (node (node (node (node (lf 1597573) (lf 112161729380396) (lf 1597573) (lf 1597573)) (node (lf 837765199746654346) (lf 8412670172889455689804) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 7969660049559096819724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 202317522370608)) (node (node (lf 385031) (lf 15033368672) (lf 385031) (lf 385031)) (node (lf 1499315) (lf 16845881461) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 891813892429758502) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 7527109346167288709164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015575691422) (lf 137999447359520) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195727) (lf 1044957173836922968) (lf 123710025195727) (lf 123710025195727)) (lf 3195205)) (node (node (lf 14966841503) (lf 954865382698156090) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 138004280164422) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 128108608643271) (lf 3424633))) (node (node (node (lf 2483134469) (lf 12482953274) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 1008918474770874444) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 828753600833699860) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 1695903) (lf 774704904928591900) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 1130485979237498892) (lf 12349374612) (lf 12349374612)) (node (lf 14564360392) (lf 972878686393663536) (lf 14564360392) (lf 14564360392)) (lf 3211535)) (node (node (lf 102815008792731) (lf 7527172396562072010796) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 101166210785318) (lf 14161584323) (lf 14161584323)) (lf 12986944728738600517664) (lf 3244369)) (node (node (lf 2617548835) (lf 1008918473160097856) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906183) (lf 87966299193352) (lf 128107668906183) (lf 128107668906183)) (lf 8781695141208057757862) (lf 3408255))) (node (node (node (lf 1630343) (lf 119860189937736) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1026937270387376212) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 127555698114586) (lf 14698586323) (lf 14698586323)) (lf 1693419988264583256)) (node (node (lf 11879587985) (lf 7527172387765978988572) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 1130488178931875862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 127556503666756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 18143888187405) (lf 954857686116761644) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 1130525563669954602) (lf 117111478853827) (lf 117111478853827)) (lf 6778806339) (lf 3473755)) (node (node (lf 125905692565667) (lf 1008926169741606976) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 108863999754248) (lf 113813212455107) (lf 113813212455107)) (lf 1941613) (lf 1026906486276390940))) (node (node (node (lf 81000834017446539126980612) (lf 126458065109076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 8053932118) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785941) (lf 7969741127546529169444) (lf 121510330785941) (lf 121510330785941)) (lf 140754267504860)) (node (node (lf 14161240211) (lf 981870486714236956) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1130494776270176282) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 7969885260326791331908) (lf 15101305045) (lf 15101305045)) (lf 3391789)) (node (node (lf 1302559) (lf 1026915281094344748) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 16845832272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108474425541) (lf 3359083)) (node (node (lf 1035927981531652230) (lf 8265096218100487585864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 15569911816) (lf 59928820162629) (lf 59928820162629)) (lf 7449960551) (lf 9329115242))))))
set_option maxRecDepth 524288 in
private def p26927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37163618d6b023d36fe1388ba69567186c5594da7830e062457b4da380d201ac5804b8580de05cc6de4b318f521b42004c00904e2017431d8b3103f12cb66df86a6964712640924b1395d62e0402a843701492c4616381f8801319d4138806f157609343478667003a00b40188d59165a02ac05f817f033e0644049808f07da0fbc0a9800903362c42004c02d1ab206f433a827115760934035825f170a01540048ab116062dcc5b680ed086e131c2ea83db1bae04e2370c7890dc12ac6103822715621a4e12f806b0cce10c42ea897304221bd434986bf014a035457d84c7164500265958afd16262cdc59a80ed01aa0022596c2710cd20c841638b2d16ca081c5554b858cea09c455d824d0cd22ce419082c705ae2baa59cc02d1ab200c433380bf033e066c1f68ae915c62b7c5798af7044e1754263897296232c445734b31858e0ae2592cb31154a0ea45994b11962e2d445808b5f16b6035412d806901da002621b84c700112aee33481cd04451a3e04d8b85063719a416383188137026c59c8b4f04062aea04dc68f013609145bb831b00ba09c40e28da703f12b4e0c3811e8e6f05bc6e8468f8d1e02c46f5468f95a6026c6f28ddd164a032413380671bce2d8c39b8deb016e067c0cd8197175e2be4588815701da01546dd8dc51b46029412e8b4f03f20b0408f86d10da61a3c34986e30dba06a428881389bd7026c6ed8de4974f19a418e4737813637941338669063a2b4c04d8de51bba2c940168d591622055c6f38b630cea09440e28b4f04ba015c01880c91b8a019c33380bf033e066c1f68baf15f22e9c6dd80ed098e1cda6f4c7ab0db9379e569809b1bca377459280c91b8a099c03382250cd2199c11d8223167200b4018803f1ab22c440ab807b0d621a3c36d831d017e067c0cd83ed175e2be45d380ed098e04e26f2c6750cd2093c129807304da378a6d7c0ab1b5d378e0e382229bc31ea43914ddf884e01640c480a50d7a1b0434786970e761c9c228850f07191cde09c80a50dba1a663d586be801304e436e86e10d261a6435f8737014a00241eb4ddd8322376e3348dd984ce0c7204dc09b1709375e37087890e6d375637181a89b4703b402a8da29ba703540d380a51b7e1b8a6e8c6690cce373e038814c9b4b19a40c8831c9b471af435f86c10d1e1a4c34b86e30dba1b540d481390a1e04826acc1971b59248e36b87890ddd026e491809b15ba2d8c33b8669063a02ac058819703220a2c5bb822704562ce456982b7009205dc04749239b6e0b1c6d147e38dca1f863d586ca8137026c3348da50639026e6e786670fc61f8404d8add16c602ac0cf819b032e06445d78af9162203b44918ba71aea2e8424c896295bb19a40398adc8de301d46ac469b8d361bc26e7c6770ce6067c0c88baf0a2e14442a989649b9b1efc6e5c7b10f01372637880a50d361b126e0c6690cce370256ec26d043d026e04d8b11030e2be45c2866905920c6204dcdc5164a05fc04d80970cd2199c038814d02a205b40a9816f01c62b74569803d00f6371e35a86970d9a04126e2c17f0cd2199c0c0818316222be46e1c0711b8303dc0a84dbf8f521af2491cb11164a36fc6dd80690cd2199c26389731246083409c86dd0d261afc05280d7175536fe0a9815502ae2b745698dbd808e023a6ddc667086610bc6dccba11aea2e9a6dbc669063136d602e82711b6707140fc4db180ba09c40e281fa8f23187c350c6a10f2136be056831c9a5f19343428d2f0cbd36b633486671b5701c40a84da9887e14b2698c64d1a61369e1638b849b4b09c46d1c26716ee0c6e5a7820515750c6618d80bd063136861b48d9f8a0a121a6cec1cf03a2190a351c6a30f491a963cd86a50f76363e32686868e13363c384469f8f3e1a7c6cdc7150649366614f82ba9b2f35740194d95838e01240f54d938cb21a1a388c327058a1c44383c7bd0e0d364629e87470f621da2687c4fb0cfd0e2e301838b1a1d1d263d087488e8b1d143acc7bd0eb1363e3de879a8e9f1ef43a74d8d8cd20c0418182ad0439362e016802f0add36262848085035e05e26c3c26b0439361628285f506ea105a6c1c7bb0f7a1e2a6c0c65f1aff14f43b5c79f0f421daa6bec649094611542384d7b803600bc1bf4d798392071c1824d7786020c1403981c704da0872293c3430a4d35d603a843906860fb2182c669060935ce05580af0a5135c621f819d0a4935be1d58bf89adb017c1cc4001800e00140008427075612541c681210e5235ae3c486d69ad30e6c6b3c59f0b52190a6b2c2a10571358e05a80bb00653586323857d1abf19c43ba87a10f6535760e481cb0c85356e02f84390731356621d83ec9aaf110c0614d558a0210726a9c1930a49354607781188377140421041b5837602ac0da4d4f8bf219fa6a6c0df0525352e13486148a4f01d421c83e48a47149c05f85229a9319c419287af0f621c4a6a3c1e903c200ca6a2c5090cfd350e26486710eb235063de87ac9a7f09bc10f4d3d8c8a19842bb8d3b8f3a1dce3d887729a7319c438187930f6934de2fc85010cfd34d627383d5099934ce322864d0b8a17f4698c6610d0a34be3cd8d2d8f7a1eea695c0ff0295198e32286530cc534a6230846300650bce14c830705e5349e271850f08b61322692c2850bda08d232fc6450cbd348e224844d147d) (q (ReplayFast.packedGroup 6 0x16dc6e08b88829b06340a68e01032e05347058153175a2b64701818d02fe014c05286bd0d822b5c3d48799175e1b8c36a822b024636ec58c4e0b84ae2d9a0a6c153175a065c0bf80bf017a014c0a68db315ae029412f861317252b5e56c8e03031a05fc02986bd0d821ea43cc86e30daa047c09180e515ae36ee28981a895af2b047118ad69b6706345d8c0cf01a62c7a0a6c153031a2ebc112814c975f031c5d68ad91c06065c0bf80bf016e014c03d8e510d6a1acc1d187990f561b5435f8123014a126412f8b89172616dc1cf4bad8332065c5c74b9f8b6e185a56ccad903320b047358b4d0e162d7c097829b017e02f405b80b10cce07e45d680311cda0fb45d785d517492b66735819715b22d0a5a7c613169d2d863338e0a95b302fc05e8ad916b310dc3098dba95b31c2c701819716b21c9c39487990f121b0436b8b5515b2097c5c98e6d17212d665ac82c1032e02fc05e80b70162199c0fc803107da2e2a5acc70b0582380c097829b017a02dc0298b9f0baa07fc5b085950b5a37045ac4ba1817a02dc6d94b9f8582380c05e80b700a607fc2ca8dc1173e2e842d68bb0973f16dc7368b9e9ce30ea41c74e6f8b2a07ea736c0bf017a169c30b4e01819e380458c4e6b9cc6065c734c20516cd399e21b8dba9ccb02ac1494e63815602f41494e039562065c5764de38cce10bc2198af31aea2bc256cc197031a2c6c0678199171e05fc02986671bc62b64072812109322e246ba8b8b00da10bc0524de3832e063458d80cf03322e3c0bf80531c462b2c03380a5085e10a42198e0317151d8e07782ba8df71d8c37d4b2b8cd22cac5a880731bc5394e0e38e529cc3016c0ce81288e431e64390472d8e1e1cb272fc2551cbb03741494e5b80de19a411e821e9cb309a43094df19be2029272bc6bf0149395601b8053019e055403186cb8d960412385c0730e15394e334807304760882728c053018e01ec0318e439c1a1ad271ec0ed023d38d6271845b0a1e132a107c06b041d38c60cb82e89b5b191471e414d80e219dc333866904ca0a2c05580dd029a36b4078817c8faf0c34140832a8e1b0c1c192470b8cd2390a314c7b10e150bd602980cf0306069c08f8b130dcd0a76138831c85371c341608669108a1f5c42a83070c520c9413b8205115219146988e3d0bfa1e7459c87b11c5e1c2c17a82f705360a7471846298cd2211438987190f621c6c38587c705ea18a471a86869c9f1d0c38786ba8d731bec3b186b89c9b09941494e4b95fa392606e8245051537d603780dd048a37d2723c79f0e2939160ec82bc9c87073413582229c83198471fc6710f3a1ec43d74b2d814a2cb40314af98c262be2351c6a30e991c36334870d108938f632686609c772ce459e470d8e1a215271cc7bf0eb71ec43ad4e3785120c92386c30710760a6417a870d0e361f1c6c98e358cce38ce44a8517111938c602a8325064e0a0413d81830422047c58986f68f3f1e843cf46c58d8a0292717cb0715622bb23a3c7b10e8d38b61118b549c57195c28986869c4f01c43348e269c53065c1904e278442087c01680bd1b592ac60ca8ab09c4701c433386691c45389603886670cd200d401b8acb15b2388e0788171029d388614c82f4970b036c5c246cb8d961eac3544e1f960217545864b23888614a2582c05516be2d64582818b1645382e219842f1c153876334819b05920c8270dc207164d36f613a86129ab303c46ac4ba7815602c46de4ab3956609d45d380bf0c252e9e5598275174d2bee57d8adf03022b8270cc17f162e06040c18b0115622b9a559c27715651a6610880a50d321bd2379c7a90de5385e05f80c106392ace3478b39040a2aca70ac66716b635d45ac4e138f321bb2708c19b059204aa707c6e71c1b1e64355412b80b604aa59cc0091c1a1a3a032c66900ca01a40358aff1676065c59c4e0d8c362d2a705cb491aea2d1a704c055014a375c0924e0781c603b46ac8afe9c0b02fc1904e038cce35d45cd4e0181aa03445514afb8306061c57d4dff969216645cc4dfd8f561aca6fdc66715fe2c342cc8d751615350631686711a821e523ddc6870ce235043dd4df99a5a1dc26fbcb9b173a2ea26fac049011d37ce3d586f4973b10fc5ce4df18d7a1ea43584def8cd218044d6469d8e5a029434e86c68d2f1a5c6f6c6c1014937ae052838f0d82379e3cc87269bcb19a431d862f05ca0c626e0c33309320e4a5cec6670a592d962cc838e967336b41368b29805a088a39bc73716312c463338431086a2b765b68d7516d52ac60388dc08d2735d45ce40098012379456e868f0d262ac45a94b0581c603b46ac8b0095631a3c004869304e219a40358ab106320c7416082d702fe067c0cb8b04957703b46e24ab18d1e00245b286939bca2b74138805d0cee19a433382c71b4a0c840fc80b1017e05fc0cf8197006206f40e2817907da2aec3498b1916062b245958b5116e62db40ab84c7045e22da349c05516222ac4349822704562b0a558c05515622cd2588c67702f2199c5638b2916022c5c5ad8b5f0466055c26388b69577066c0588add16722b9a004c27100ba00240e28b1104e21a3c3348dbf02fe067c0cd819706320b0455d4dc59b8a0292589c7990da92aee0378abb16262d926ebc6d50f321b02589cda3160b2bac555805504b603445828b1301da) (ReplayFast.packedGroup 6 0x2d2c57ec20516dd2be65a3820516d52bde5b68af1840a2d22572cae515e209d45c74af180ca19a418e8b8e95cb01a43338af700ea10f41f483ed07de0cb4578825504ea2e345728ad495e32bc457bc4c700ca19a45c5827506392bc621e861295df09bc3094ae581a60eb46ef406595ca06440328aed81a62e32572cbb100c92b8e18d8b528d8f1b1c0524ae195be097c5c48b9f17252b7e3858b5495b3199c6dc4ad58cce2e245c78d75098e2e2a55fcb5504be2e4a38ec3ed0e3a0cf45c34a9d80a60482032ce6300c91fde05580bd05151c8e24c8af287bb17541ee471d8d821e64393832d0062014c1d48e6f071d1bbe16081f88daf0c6c5c0414d9c1a1cfa032c065029a2d9c0048e6d16e91b461b285908d271264704414d80ca02fc05e861300121c2c339814d00ca1c2c6d1817f00a62c1c5c98607014a081c3608b2f0d261e645d08aed0daa0b0471e46ab8d7a0292349cb2f16f20b345d046739c162d52032c0bf017a184c03240b796ea16945b5406580ca066c05b811b972609845a140b780ca066c5c980650336046c05b8b8e82b71a4c5d240b780ca066c05b815b168602f4102839984062caa0adc0b7029a056c18ccaff040a2c0a05bc437016e05340bf80bf0162014c333831905362bfc1cc8da31602387c05285d51aea0fb43608dfb16160cb419e879916121c9c7384399829a394c1018afc863301940c7819b163610dc05b817f00a601a4052815b0d7a1ea43588065033601a405e80b10cd22d5410f8e5b044a2b64565415b816e056a17ac5991ce1056e05880bf0cce01940cd818f086e05fc0298069014a1afc3d586dd0dea1ccc0ad83ed065a35d436087990e4e0bd458a8b1f163a0eb45b242f580ca063c0588667017e066c21b817f00a601a405286bf0f561b7437a873302b60fa41f78d750d7a1ea439d8b8d171214dc1d6845082b701a421b817f0cce19a458d8b43161a2a7c5c584c70baa269c10883db07ba0bbc178868102b502de032818f1761019603280bd016219a457280b715ce088c0e3820315c502de03280bf017a2be40328ae504ba046c57b8de3016e053456f8069153a05fc05e80530cce19a417a8af3098e17544d3868105de0bc45768da515c2033c05286bf0f561b7437a873304220f6c1ee815b8be6004c19b83391a82056c09c42f5816e053456f806902fe02fc05880530cce35d41f483ed15e20fbc017801f065a0cf42cc8aef00760ea41c787230e4a1c9c3d487ab0f321c7434886c106b2005c052846b01ce033c0638ad515c22afc0b98118823701940cf819d15d902de05e80b10cd206f40e1822315cd019605b8065015602f410282f51b4a046a17ac0ab017a0a4c5b3411b85262c6205bc065162a02f46d28b4280cb02dc18c8673023602dc1cc819f169a2d847038065029a2bfc067817f017e02f40298e3d05ea1b5c0ab8789158a1b0c72d80a51676097c5a74673816e0e6405f80bd167a184c59c43998dde0c661608db6816f2d0c37780b71685068605f80bd0c25046e33486d105820c643fb80b78d562c4458680b7006a00e45658b2f1bea39a205bc14d160e03b403481a30236068406780bf016e02c402986770cce19cc03186a70f521a3400b832d07da148c5c5855706620ccc5c38b8907760e62586c0bd016219a40de81c31c591aae33482c10632033c0bf8153161e06a437387990d562c34588cb8d074602fc05b83ad07662e245c3833b07312c3e0d1814d0cd20b0418c811b0342199c56b4b0d8cee068c0a681790cd20b0418c811b03421434067805300c600e41028b0f16cd2b5e29785228fef19a436882c106322d0a368c0cf029a05fc05580bd00a62b5c3778aff00d238f436886d70f521e2435886c30fee02945888b270072081c59e828b1cbe08945868ac49623053457f8069019e02ac05e827b167a37d41458ac5044a2b6601a8b0c8fef2d843fb46ef829a02ac05e82050dde0a4c58146ef82fe0814067805300d238f436b87890d861bbc731820315b12c360ab807a95b305fc05f80bd1656070c12e80a503e62c442ca861716ed2b5e0d1814d0cee05e456b8b0d00d219dc0d1814d02f2014c0bf8b0d1c7a080c10286d50f321b7c076815315b204e42638b0f16e6067c5b34b0f817a392459b819f165d2c360a680bd040a080c5924ad982a6033c0a6817f00a6199c56c87890dae1ba471e812303522c342978d750a462c2c24c8b0e95b3068c067811b0d5a2c5c56c4b259c962c0a58bc6c30cee068c0a68179019e05fc05f80bd0162014c333866900762c5c6ba83e9081e02345ca8b97043e109c5ab825d01492c5e01c80bd166a081458b4ad98cee05340bc8177017a014c031820504062b6459a8b179c922db256cc0bf017a02c43338d7507d2103c5928e49056e37945b34ad78cee068c0a6817902a6033c0bf80bf0162014c3338aff00d203b471e86d10daa1ea43cc86a70dbe04e456b8b491aea0fa42078b4716962d141d6803b00c52b5e26387f7969a067c5a1414d832e39ac5a18e03031a066405f80bd0e162eb43fb8b5902991fde33b867300d601b458b8e150932154c5ae85370fed0536385819716aa065c7128db3175a2b64701819702fe02fc05e80b70162014c3338669029a053c016802f01c60fb408f86d70f121b0c39480a504be07ec5c58b930b2a))) (q (q (ReplayFast.packedGroup 6 0x2c2436087990e4e2c2c5c54697959e1a5a566c61316311bd63228d308d2f2e3437a8b430d2e0194333852d026201a421f844308762e2458c8b8b0b320ccc5858ad515971c94561c7ab0e651bd621184270856109472c8ad88dbb01cc13180c287d301d41f44697826201a4029866715861a5c0ad8b8f16862e240c48d751716396408d8b19014a1afc3d586dd0e662b3456a415b8cce10a4212815a8d7b037c0d94697958604c403480530cce02d40608423171e2a7c5c481891aea11045c5811b1632029435e86bf0f521eac35886dd0dea1ccc56a80070026005419b8339027a04e4185869716aa0bc42ea821107b61a042f983f31a811a5e3348697043e2b2c11283f700fd2b561ee83d716aa0fdc34b8aca959b199c6ba8b8b026201a433b8675065a004c1988139170e080c0a98b91165e0ef42c380511bea10741c04ac38262199c31b862f07122b0c72c85c516862b1c58c4ac3871204c433386370c5e2e3c5a1818915862c642e28ac78b3218045444ac38182109c098806900a610f45c5833315862b165848b0a95871c9439387ab0f321ccc36083d7014a0fdc12e8acb0d2e2d524d6c05313592b0605781b882630194334813101a2034c5c68dd916dd0bd60528dd7024104c617a866700ca04c429649ad80c6001c1c64997825e19a40c08afb16361bb616b832087a301d41f64213840a2d1a098c065018219a417a843f02622cda09ac205169504c603280c10cd204c418e8b8c82630bd42218b1902620f44004861b16cd04c617a843b07a204c45c5831b16f904c609a82f508862c64098825f015e030403486690baa084c30189ac842716545858725051e1eac11286f5042504d617a843b018201943348b0f084601a417a8443163204c412f8053026a029436087990e4e2b0a1e8c2f5026210ec06080650cd20f4458782f5088618bc21f86370b8a2c6406080650cd217544d68599164d0f4617a8443163204c412f843b08460304034806500a619a409a80a50d821e6439386ed1656070c2cc8b0b03e62c945c5413185ea110c09883d10e1600245aa43d185ea110c0988b19087610fc21186370c5e171458083d1026a37bc2cc861b16790f461e8813384b6098459e413182621c2c5718b5482630bd42218b19087610fc211806900a618dc31785c502662b944cb81310d2e2d5459d8ddd04c22b5470c869c82632b2c0988ddd03022b024cbc6770cea01dc1fb841d0cd21ace4cc860b132d04ce17a8423018201a40328669026a04cc56686b302621a5c18e8b5482630bd42218b190876108c563813115892b3617a8443163210ec2118b5b169204c613081308d6700d41fb807d0d661eac39e8acc963b10ac36b8ad895ff10ec72c8afe96230ecc228402580ea199c1f6833d004a0fa433a8265018603740dd4b0384e62e7a57ece0f03552bde1328612816f183410280b695cb37fc6f74ad788861b5a3c0c7810f621efc3414acd8cce0eb456b84509587180c58543d195ee01a4032866707a22cf456180c10a592b0e03986690446071c70d43d180a6029436087990e4e16645858afc826301cc0348053014a0bd4032866904c6394c34b821f044608940de8131173a2e6435f87ab0d221af43d486b100d2014c5998acd00720f42098c06900a6029435f87ab0d221af43d486b1158600e41018b49158a0ccc0984ac38d7e1eac34886bd0f521ac40348053166a2b0c1998035026304c403d4ad58b322c2c5ae46d784e6184a34bc2631cb50bd617a8b8f0d2e1b5c5a6469785ea1a5c567c0651bb51a5e1028b7287a32c5c03d83d1026304c400b42f595ca0bd434b80cf01a62e3458f80088d2f1a5c5728b1105ea2c6412f8e67031201a402980a50d7a1b043d487990e761c9c581800915aa2b3c5c64b0395ca399c03481890d2e2c4417a8b1904be014c05286c10f321c9c35e87a90e76099459c8b8d06362dfa17acb1d05ea03440698b8d04ce2dba17acae516222c7458c80750cce03041f6833d065a09546ba8e67031201a402980a50d821e6439382f504ce2be458185991c750bd65728b1900a62b545a182f5170d2c7658e8b45819e03440698b8d16de2c7e6ee8b1e963b2b94733806903121a5c58c825f00a6029436087990dda1c9c35e87a90e76199c5888d75163a2ce63338d7500ca19a45678b37863a2e2258ecb1d17352cae0328669164f0c745a14b2585820c8258ec25f00ca014c3348b4b171a070c2cc8321058207ca567c053075a01d433385170a220e34228832d07de0faa34bc0650cd21a5c385829d16a91a5e34b8acf04da098c58ace6916852b3e34b8ae516322c440328669159e2c5418e811a962b199c03a8669044600c41f583ef038e087c112862f1aea18dc2e28e67031201a402980a50d7a1ea43588b17162a023430086031bde04cc48d4b198d1e2e4a34bc667162235d45728e67031201a40298b6316762d541308b1d159e1a5c58c4b1d96aa099c5804b198daa0194334832105822c145738e1d16a52b3e06880c701a62d745b78e5b159d2c5e01a807e962b2b141018ac29623131c5888b8b04e2099c57b4b11898e01943348b0f863a2e2a585c42500a60ccc5854b0d80a62c2e1d6838e961316543074b0380a610cc34b8b02959303440638ac89607014c393838f07522d141028b6896032d441028b3a95ff) (ReplayFast.packedGroup 6 0x1c7a338c7b90ce11e5e3db86708f2b1ebc33847378f5a19c2399c7b50ce11c9e3d986708c5b1e5c31646958f2a18b200bc695002d1a4634880168d1b1a3400b472381da1c7602a8ad28e1701cc6c343e580ea0f9204ac06f0129024e037809283f301740fc43e780ea0f9a1f5c07507d507f602e81fc83f701740fd41ff80ba07fa111c0730445086e039821a843b01cc10e421f80e6087a110c07304410c06334830089b3199c26c44db8cce136a26ec66709b9135e33384d68737017c1cd412d80b604b2048c06f0121023e037808e8253016c09443038cd20c0a17fc66905fd1c0e0388d2a829701c40a5414980e205220a7c071029d137e33384de873b017c1ce439f80be0e7a377c3431ab500960128ab68ddb009455a46db804a2aba36bc025154d1b560128aa48d9f009455146c3804a2a6a360c6e7034d1afe345867e8d3b1e4c381412780b6063c09346978bf20932349c5f9082d152e2a5854d0cfd0e8602f83a08d1f144c4b1468182a219a413386739cca0c721fac7a90db50fb6072811e87bb009455543db84ca0a3a1ccc18f01850ce60e281ea866f02ac057852c8637009455c431988822c0a177c0731a7d0a7613786168537009455440a58d860292106c025154105460128aac826b37c403f411b84d20a4a032c1050f121b3a012c11b004a01946df4025804a01d403286670cd208340a8802f07da0304177402582360194334829d004a0a6c09a811b05de09b413a831b0d1e2c042ea8af085df19a4032831d023508361778135959e046e012806500a6199c3348135160e2d9c71780711562054418c802d005e038c19b8b8b1aea0fb45c480c1084610f421d811b04462afc58c8b8f00d6062c10680a4866f00947178b070cce19a4038806502a2038c010802d026a0c6414d806d066e2d0c3858b550ce6175458c827307320ce40c58ad7171d0ce6029833901490e66211842d16062e2219cc0530d821e6436a86ef023d0cde09a8e68841b014c36087990daa186c57a820d17510c6e5b68b510baa2dda18cc065019e034439b8ac885df009418c4135804a0a6c03280530cce19a409a8b071c5e2c6403881511c4a00bc177806b04be17545c58d7507da2e24211843b168a2e345c783ad03162cb2177c11b04c62d52109c0af02b703041494135804a019433b86670cd209a45a28b07171a01c46e88151004203c40ad80251c5e2c1c7128053084610f4221844117162e3c5c483330269056e0ad80c2841b1264090415b81ba037c0be4135875a1264031838d02633784353411b804a01943338669160e2d540388b2902a1026e029806d0d3a2c2a012c02501a2034c5b78acf013502de38d87190655026e5768025816e009404d80650cce046c5cd8d75174610bc6fb411b804a108c36b809b085a10cc5d18aff175102de012809b0cce2eac21a8431173635d45d14025804a02dc09a81310012046a099cd750b8904c609a8275013601943348321016e04c412b8133058201a45a582d70dae2bd419c831b01da061c349413581362e32098c1310e16026c5ae4133840a02da098c0b7013604d205bc09b004a2dba04dc02500ca026c2118427084a056c58e80b7173a109c10940b78cce2b7204dc025016e0834004809b0237081471d409b8266009405b820d0012026c57c811b00d201940298b3d026202940c48b9d16e504c635f87ab0e6604c45a8826d073104c63338d7516da04c403485d507ba0f6c198844916d22dd41de8a0a841b0cdc10680b78266019433480b704ea0c8417786d7058e0fd2177c02505de1a046de42ef96d611046de40b7826602dc36b8441171102de09982ef0d02009405b8b428d03110410942ef804a2dac2208b03016e2cf2099c0250262199c31b862f071204cc17780090136171430d8ac716790bbe099802505dd04ce0998dbd02661b5c3404337804a2d9a099c0250e3a04cc00482ef96ce083630d8b1882671c7406080650cd2110c0998afb0dda369a099c43d08861c7438580c1075a0094098806500a6199c334813306420b0416382d705de0cdc12b899714d608344d14337875a01a402980a50d821e6439386d5066e2e0434b8722932f2dcc24c8ae885df0e245af8b5b15ce0ccc58284990db21cb41c64133887a0304012806900a60bbc56f871c8237046c099809a8e3b01940608669063a1a0234bc06900a6029436087990e4e2b12340c02516290bbe7058ae301490096032869704ca0bbc21186810c26399c58c84310cce2ea45d180250a511a062118667084e10ac212815b15b214a4581802517310bbe34b826500ca19a418e82ee867311045cd431b88862ea2177cb8d0d2e0994032866715ca0bbc4cb8ddd0a5a2bea177c2ef0d2e0194132866906420b5c160831b15ca1c2c3408acc85df019419c82ef171e2e745c442ef80d2014c572869704ca0ce457080a50d7e1eac399870b0262199c33489a7153e2d5458c8b891aea0bbc5c5433995ca1a5c132870b00ba04c403480530cce269c55f80a50d7e1eac3998b5516320ce45c580750e39269e5728af70d2d1a06034805316a6097c05286c10f321b5471e8aea87eb11045bd433986660f7219bc38d00260ccc0928af285e32a142898a6a85df175456a89a707b60cdc19c82f105de1a041f983f51a812bee0c48b8e95cb02bc726869695c7)) (q (ReplayFast.packedGroup 6 0xc340ed8281047138be02580949c5b324c65085d519551e3e3b7878e9c531d3c24e4e258b8e162a70fc58d0c7e0ae270ec1db0af9386e224861c9c3301d403884fd09b5385632082ba973b2e7429f474d8e9a11c2705c5090839381e2748df09c0719346f84e0180de01cc6eac5f71ba937fe25c84869bf701bc0388507022a05ea6fbc4a5165937c63228e40968713ac5a14def8e4e37963cf86649687191425787970e4e1d345a14de387aa13226efc45708e5376e03a807109f2376a6eec027003204626edc45f09b937662ae85768b3b167432147918f221cca6ebc24f0166029c1494dd583ca09423f2c5e10bda1f92265c5110995374601a80631c861e226e0c6a308e536fe3508732968f2d1c3934b6b96d611c26ddc645165936e613581cd03f536de025809283ab074c0ea86429b67190c0ea83048d8b01ac12b86c49b4f07140fd4da58a8e14aa56fc33b15bd368e07682f49b0f01b421786aa9aef0b540964d6f81ba08f40494d69832e0bec0a44d5b8caa1a126abc0df0322030a6a0c0df19d7064c0614cdd99ba0ecc6754d3f88820e7a698c02f172e34a408c4d2b8aba34f2692c57d176334ec330457b8aba15ea5d7c05115712eb61fb83f1182d2eae18682851a912ea630f8ba58d421e8a3a4c7490f052c16582838c974738e42654757896e1d5c3574ba1840a30325cfc03507ee01f235cc22b00f61ae41074137830e03b409b4b9d8eda1e5a083c043020d2e6e039826d01850bd602a82f4973301440194b978ad62e5632e864296eb065407b812c8f8b10e45ba475f8ec21f143af877f0c02175c3128682852b0374049428d852a02b41464b939a5a1a0a5c8c8c5061e26225c7c55b0aed2e3622a84a108e52e2622a8b8897171db43e24b89894238ac23987490f812e1e27f8486970303c40a44b7f8c021a125bec45f1b412dee136831e96f3147c1f34b7788be121a30ac4430c292dd61a1839a96e715d41c3c76f0f050df61be801f070d2dbe025840f067a0dfa5b6c63f0b212dae3a6879696d313e422f848896cf1e746d64b65828a268a5b1c7470ee615d4315847096a717845a94b6188be12325afc1e505792d7615082bc8bb7179c39b87650bb52d6e1b7848e8dfb1d9437e4b598a1a363a5abc3750b212d563cf8dac96a718042ed4b5189fa2d325a7c7470a261da429e4b4d828a13625a5c76b0cbd2d262b48032968f1d242394b458f3a197a5a1c79f08e6189c32f440b8bd6102a59ec11309192cee2b4856700652ce622f84d6963b139458e4b379c8e0c9a0d7c1af035a030a59ac1d91667045415e4b2f850a08da596ce3f0cbd2cae15082fe9653071c10e4b278f3e1e0a592ce350eba1e7c32f4b1f8aba177258ec45709992c6e13682fb1c512c6603780db01852c5e19d83bb1ad92c56025809096230fa41e8833d0375134621f818d15fe13440d78524961b00f402a80c9161a0fb4587cb310d612c360af807a9613140c0be4b0780760ea41c78b058262018a581c19501ee0522580c5f9083d2bfe26887028aab02bc05686128aa3155433d855095f703f4150814895f303c40c6816d02912bde0f582a305752bd60668041080201fa579c19b025116d601780f301ea0e842d7c5af0b6a190a578c0ef02512bb62b7864295d701bc0bd4ae981de3982573c26705210d1e1a383450c852b961a0837e95c7115c2644ae1853e0ae256fc3bd07352b7621486aa95b300d41d9840100c62b5e721807c95ab067409643999662375202dc05b07312b4e05e81b0959f0c7c566c2a706092b2613382929563067c5584ac7823203cc15c4ac58a76114255fc32f07192ae61a08382956f110c4d34ab585b60b543214ab184ea355a557c43f073d2ab60a68450955710fc6b64aa9880201f2553c50509112a9629d81a895470ef46b64aa18b0e174a124c2490cfd2a7e19d837e953b00c41c04a9b9aba07aa505c6ab1ba9041e2378106934f09d430a49a385420c124cbc2ed026d1ef6197838e8f731c6433847b78bd21ce23dac33b077a0e0a3a8c73b08a118b63a8862c8f67066c09547b186760e0a1a0c341067e190a3d7c1890d550b9e13a831e85bf0b7c31a82e6826b019c09a47ad80be35a204dc42d01351eae0698b108f53039c72a47a180ce39423ccc6691aed0fb60c183ec8f2b060c54e4793884e2c323c4c067162d1e161db8d6e80c7014c03145798c8e15e22bdc6470af504de034813680ff019c03f408180ce0202108c06b042104e60348138827b01a409e438f80b20e3a03dc06700f50f6603683d8871b01641c6439380b20e4a1c8c059072104ee034813a83e7015c0f9412580aa0492090c0550241048e02a8122823f015408f43d780da0f5a03ec06700f911d6324847488f3192423c44778c9211da239c64908e5198632286608ccb191433244718c9211c23bac30d1a4915f6323857c8aeb191c2ba45778c8e15da3b7c7a10ee91ce63d887948e631ec439c46ff8f621bfa00bc799002d1b363cc86cc8d571ea4355468d8f521a3238dc7a90e611c6638d87188e0b1c6c382476d8ede1db23b0c76f0ec11d463b787508e9b1dbc3a6477f8f261e123bec7930ef91cbe3c9872e8eef1e4c3bb46958f7a1a523b2c7bd0efd1c3e38787648eaf1c3c3ab47438e1e1d0a3aac7890ea91ba63c486e88d231eac348471f8f56) (ReplayFast.packedGroup 6 0x13942758a849f070d5c5b54f818cd235127bfc60b0caa1a0a7bec45716d53dee1ab8b629a7b076c69e4f79895e3dde3268b2d861a2cb2518c4e509e213ac5184acf82962b3c1814f7584122c7a7b9c5130d053dc627887329e53156c3278d3c9693197c794879a86f3164c2c6837916913dbe28987ba9edb19741724f6b8e321f5a5c5c51317152dae3248b6a9ed309bc17f4f0189fa3c02733c3491ccd3d9e25284af14dd253e2f1894e948329042f885ef12a129064be85f31481253e2f385e5129d3d9622984729ec734ec332456f869615ba7b0c467028e13627afc669054e2e5a7aec34308720f9a567c14b159d29ce2528a729eb70bfc0cb814a9eb315742f18f579abe15da7a6c0ab1e993d5625588629ea7069444c4f518cae145c3dd4f4f8a2e29ca5a5cb4b0a7d3d360a580af005e0f427a5c51314cd2cf6282837716791e0e3c1876f1c993d2625984ab14e53d1e74b85929e1f19447874f4584c6088a7a1c02d005e088c06083d09e8317a46f74f3f825e05e258fc5e3163d3cf61a583d09e770d2c19e858a964f193c5938f069e733cb45aacb550f813cde25784b1141d3cd61b58e249e67180c6974f31832a03dc0a547498e9211ca797cdcb0f1a1872796c6550c061a0a795c60313e12c763018a62949314442898a4893fb12a425989fc8e8b115c3a28b1c9e5334b471547458e8a11c2538c51714e1337666e8be48ed715043b586649d1f1a9432f4b8b9c562e2c7474f2786d61642792c6011a5d3c8e3bf87c30d092cde59b86629e430de40f385909e3f06340614b678e722d9a78ec3870aed3c6e25684af14313c6613182929e2f073413582229e2b12b4250885c9e2712a443b41b7831a06da788c5e9152d3c3e2548b2c8213010c0844399819e0e624d6c0d3135939ce1988e728d73032c35c4f0d819e06a22dac4410b69026e069809a9d5f00fc7574e498c023922734c1891cd11d7e2f0875e955303345544d5784ce355a6d2c1931b492b660668ad88f4300d43d04dff89fe37fa781c4fd1e053bde27c8ef69dc301447704ed7884a3b5a294c1990a513c2e0cc86fa9d6b00f475a4e938a123a4a784c18f025115ee2f1857a9cef03dc73b4f078bc238f2173c19f05cd2e362758b8c87db01541f64789818e1e2257fc19915fd3c1677f8f0501252d361f483e700620d245a682209e0b007400f821d01820f9a781c14509b53c060a284d90c820c1277fc0ad015e087401883e69dfb10fc58b4efb889614f277cc4b90a9d3bde0a28edc9deb34e411b4ef38972117c5c34ef18f1a187a777c26503fd04262378108964f2c9c32f4eed8c462e943324eeb85420c02730c43d0539070e0e18e6097232e44183830b11a123ae27288ea9dd333a467885d519753b9e2f6895e91d713cc27888ea9dcb13fc2444ee38cba0e72680c3ad1a012856301860114293a7e32e85650b753446182823b0f311e166888bff0f0a3002688ce9f1a213b8611d85871dbf071c0f54edd88be136276dc19917013b662b68032972719345c94ed786620fc41eb4321860a0c82637c5a518dd1c2e0e6870a9dab03fc26a8daa8c1f19e46a6828d04c609421ccc18707321c8a294c43b0a51183630680c10c1d3b4e2f785749ca3193c2ad8e510cc13b46284817c9d9f161c766c29f05793b2e282848c9d873b0c3324ec982de0242763c4e508ae11c2761c79d09ca115c7614bdb8bd218725e6cbcd17b608045e34ec5851206aa34fc69f0cc91bee269814a8d8b083c37d86c49d871d1c2384ec188d2190a75fc23d051d3af62fa8d449d7718cc32082e89d73062c24c81209a0334041d98d0c9d6f13ec20e4eb582be032403e4eb38c7a1232758c665174a1872757c23300fd3ab635087190c3e19b41924eab981a3aa61028c109d4f120c25f46a38d461992752c6031ab53a8e328865e9d43081465f4e9f875e0eb468d4e9d8d4a36b273cc1451cf1377e2728dde9727197c5c9879a9a2334341db8d109d3715742f185769d3315942c64e978ba617442b285908b87156c2ba45bf8b8618c42df4cdb8752336a74ac64d0d0514a626985289d2717e404684209d230ccc1eb4da3830e368a5efccd917bd3a3e275853e9d1b00ec031835b0e3e1aa270ec5f11c3933661d683b319b13a2e2fb867e9d1311542384b07865e2c1a743c20104062f62491c71f06b104960f9892302493a1605481b89d070c9438c87c6817302e40548292990b08141018c849d0317dc0f28b6d057139fe1018bfe9cfb15942e049ad8d5a1ca41d689ac8e23061c3884e7b8c7a19040eb4e79854e0c0273bc195025139d619783a7071939ce21283f107ae0d64738c7210e6931be220839a98db31bc1028c6c958302fc5604617815e02b430b4e6f881e39b619e83e49cd736740fc4e69898e04f235cc2570d71399e1a586429ccb134c2934e6184ba07ca72fc1711701396e21e834b07cd396624184209cab04a41744e5380ba07ec01480c29ca31e743b985749c9717bc7254e4d8aba15d22a9c5030aa5392e1a98574973706445cd4e498bc21444724862b0c4e1e063c085d69c9314442f0875f1c7d2e262758b889c8719f40bc8177008e024a712c5651c492dce2f486010aba2dcc2eb4e41854a043c15e4e3f89c614442644e3d8bfe158c2eb424f8bf202341274e3b86c20dcc0194e398be2)))) (q (q (q (ReplayFast.packedGroup 6 0x182c2048a85088e25b2204c05f113a017c7f8886f07aa1024413405f8bca17d41dc8f350c16017c412862112e62a247e3886d8c063fba412c5f51e6a20947e3886d088e255a436cfc7095e199430087a30f361a846968d5b099625c2412c5f506d6142472487bb8796105a2f2c60b00be179444a8621879e22022f2c05f0c163ea42f2860110f212bc7f7894b08963ac22f2c05f0c160f3c2f2460b91521eec54387bb077218842fa8f3512ea182c54546218f76017c5188fc5104a255c50d8283089618043108a491ffd2096412844b10d9209632488250c023f1414186210f1a3ffc39c851312c51eee1dc87bb128a17d479a897b1526182e2f3860b05061e2e30f89b50f1525163dd8ff100be25144ac8a1d07aa10224a2c6491fe2017c5188945200626fc4a6830d1a91251622b86491fe2017c51883d51f863ed428b8965061a275a3ddc3d30f75250e7b586708f773924397c3d510e917967e4886889970a0c30f44ad8a2629b2238c2831dd911663008fbc888f18047f7440d82e20af2204c60105061c0430f43b987720f4e3458e3e879f144432684af1d1d0ee602f83b91fe20f3c52e895914b6294c4e58a1d0c8a35f21e7c3b91fe2017c51883d3079e2a544f38a3d141e25e479b83511ef90f4e3248a0912da277c1e98a86879f19241dc8ff100be28c41e784090c920d4420684b11d8510364bd8d7d13d1102651f89bf129a0f4e32684b116590f3e32489448773017c51883b90bca21e41e7895f140227444fa8a64879f1eec72483d514190ee602f8a31054219241dc8f1b079e2a347e289e31eee25ca1e7cf1b0a22132c3ce86651432364452343b980be28c44d78fc50c92250c25683b9137a28dc7bb894a877312b40a98351088e275453686650f3a1e8c3cd87310e8e1cbc6968409081a11c423c8d5b07720f4c1e78459007a0e4c08287e10e4926be02f8a31054214444d784ad1b22132c3ce866510e9132e22b87470eb611c423984cb069e040c0978fec935f3f244fd89af127e193425785e7061a36ea506c9bb144a25244fac6451f611eee4d889f51282280c1ea830d0c8a1eea4dacd2d1ab5250e3248a0d12863de44da4fb1861a3ec24dbc2850f2125167d48a0f136e27dc4a28d7d861a3f0a5a7c11103d20af24eac4ad169e35f24b1c9d5061a258a6c8c351088e12b46c88ec69e5b144c796500b9fee012c0bd50098e16401e16382fe96f70c145bd8300a00b0dcc2c750038506253205bc0b70f8d4006140861e9fff1e2c69686888e031e343c58dcb0e01390e78a8e431ffb02bc2954ffb88760f9a7fcc5650b1d37de3288df69fe70fdc3104a3194623fca2f2cff90be617944af4ff99446179c4a44fed9fda1e647cd8591003a19f47fbc17702f6036c0494ff5803a00c41bf4ff39fe613b42718a1a9fe728742738a52972b15945ca4fc59f8a17942f3894a8997115c2654ff19fe217942f3894c9fe328f42f989789dcf17847734f7d861a3df25b3c4e516cd3fbe1418fbc8d471a8c23a4fed8c7e15a47cd4feb89d613945434fe589d613944ef4fb7858e3f9278ac0b11f6d3a1621d852a96d701bc03a841c93ff11545b549fd93fe3c544fe8e848e8b13943a24fe580ba1c2c502c2ad05fd27fe4ff8a051fc9292e2718a5693ff292c52e84ab13fd281625284b114093fa603880291f353f9650884a314e93a866528ea117c93a1652884a7140502a609482de80bf141c02f837506ce0dec150811515d60af40f0879901523f7c09f8e848ac7158c2ff85d880bf0454283848f0982123423184610c8218f457586690d1619fc7f2858f1a8e017c1e24fe7832205da7f2c58505790c0e180830300e60ab27f1c07100e60c0a7f0c4a9096621727efc2ad00663f760a08f9a9fb72184255888681532bac0be81771b6e05040548032855b0ab4157803295d701c45754fd9837205e27ebc17702f6036c0dc4fd5850a26127e9c97913ce3f4614283249f9f0cf41f34fcd8c023a527e5c669055a15a43214fc987aa39227d4c5e11f512aee02a8aba9ab7182c6ad4fc78bc217b44b94faf8bc23eba7e2c9730be628d2741ce830d093f0e1ea84e70e661cdc3bf87019a5a1c027e0c453090d3efe28b8e949f7b2ea46d64fbb8b8216f47dcc4411ad93ede05e819f1b193e062fa8f349c7f17d47c047bb89c61cdc3ac85111c7e189c3dd4b938a2612a45c94fb58ebe132272ac5170d050e2e224838a8e2b0bfc180870b027e050472a47018c02175c312868486530a143808715047201dc0be81a306511a7634e871706493ece08181a302ed3ec62598dee9f5f17b44c24fad89d6138c52a4fab89de13b44784fa98bd617b44a8497d8bda17a44be4fa7808e023a7d2c4ef09c624327a5c5111e953e8e32e856d0c853e8602380dd011d3e7e28b851114e93e6631e86331f313e76282808906ee10827cdc305060209b410e4f9983ea1712537c51714dd3e5e1a7848c9f2b34ec32f491189da24427c9c6451bdd3e4610b82509f1f0a9c18982fe9f1b3e3447984ed12293e3627a84ef147d243e48784ed09de23b251cca39137e13d446b4a3989da13bc467490f947213d44874f8b89f2117c7c4c051009a12326e6c60b1c7a37346ad4d7f9afe19925d8c5e3176239327bfce3d1b9a3dfa7c3c64f0ca229ea3bcc5f10e711d363a687789f0b) (ReplayFast.packedGroup 6 0x1d1444c89848e93254c51789c5061a08da38bca490e2d148637e8521130a29fc523845509e22262290c145060a14845bd86fd060a0824180879905720b2c4b884530c021d244da84f10cae28ba290c05f0a0602fc2908b4d1e051bf63238a5112c2274c18686fd12b63d4452b46fd94ca294432b814513aa0c1234ec13f1e29086659686470dfa29944c28a7f13e60c3411b8219151908de2728f5084333f544c2830d165a017c28181451f360c1410c820912ce06b40bc80770d3a08da37ecb2d0dfa25fc51b84e50c0225ac32b896e92d708a44b54a3794da195c4ba8a4913ca27d63008a0e92ff05143cc8301060a09b44b383150e030bac15c46fd965a017c2818a5112c2274c32b830d050a1bf452b851703b625fa37ec05f0a0605141808305041209b44b38521035a3c0c0bc83cb00ee2c7c37e8236898b18047ff84c50e0108b630086570a2e1a0c7ff87bf13ea187c6e5822c941f0a1474149d786260c544b3496f8a2e25bc341812f0f7e3634182496f8cae145c22d8ba30d05259e7f4805f028a3e6c6c4802301860f8428f8f0292b7256c27284e71449256e52b84f1146d25661aa89fa913329944f98a47061a3e0a38bca6d0e2e28da412c45708b629422f2c5ff0451111e283848880bf179402f88988813179c223405f8bca017c45082a1141e179402f840909c620944b78a670c9a12a45a4482589d6179402f8b431a562932204ca0f0bca017c412896f0812179c4b3868f0c9a12a47474409904a25bc2838fe9141e179402f811513ae04bc2048d611111209650785e500be2d0c4ac88250bce19343478e8e904b19146f78a73104a0c341e7895a92b3017c2f28a0f1686051427e89590bce256c4b38b891f662e2a5a1cf6709522932539c9cd079e27824acca0f0bca017c0a28799057a040c4ac8a731b2612a453c895a92b319145a189589b27179402f8a73061a12a453c89cc9ac319147874409904a1024539c9d9061a259a507c5e500be228a2f2c2a10bc927fe2b58ed893eb178c4ff497f8c020a144fa86828bcb17944bf864d14e6364c4bc8115057a1e640a28a8513ce045415e81d90be2141c1868dc1093e123c7a4834f141e0da451e84e71ac13706186865f1a771e7c69d4db39f4600ca539c5e51b26296c4bf8a7312f2279c186864d0cbe1e9c38c8fd29b3705141804d9392fe19342f28d3d104d259628b89649b23145c3524b8d8c9a051427e830504122e326c7c34f1f8129d61b1848c941300c40f5497f92fe045415e8799028a17940ec8a87152a2cb453a86571f3e28226c6c2091b9626ba545c5e303b62a2a69ec55d0bc634f26bec64d1d1d357e7b185769a5738ac6f287c0971b197c3ce879b1b9634b458f8d8f0796143426d4a91972e3e8c7ef49ef9c521e6a4b7c45f12dd1796548897f0bca27ba548ca91022a0af43cc812f171a19340ec84091046102444685f11a552e365488115057a1e640a28a970c9a07645c689730bc62a2a5c6c64d0cbe1e7c5c689e3061a34ee1408d9a971b17c4592c64d151510262548408952f12a44424a91952e045415e88a909c62cb43cc812f03b2191c2ae85771eb21dc43ac8e351521277634389dc952f045415e8799028a07645248a8d12ea2794596850712892a464ee830d12d529264f2830d12e9179627584af14f20f3c524897313c617c418685e4949313ac2578a790c9a178c54581d9057a040c5244a798c9a05143cc82bd0206197c3ce879b0e8e34b42398b251b1d27be4408a9112fe208432681db1a5525fe02f8b8d151e27bc5308649152e25fc2f384eb061a1ce43df8e2b14f12e365c68a9512f6220c69d8feb175534ee5c6897b13d20c341508b2d028a0c1410481db050221b64368324975718041144b8d910620b42758b2d0c8e2eac42b4b2d8be2178c4c24b258a1a114c5a84a939c9e11423a4c2a10f320c1415e820902061d223c6cdc10cc908a62f8864704521ce439b8f590f1a1d9430f822d844e26ba114c2290f1a1dcc6e58dd9045a26ba3c1c783135d1b1612b86c4952317c42f1895e9517197c69d8dd89287129444347978cbe1e743b987471bb2250c239475d8c8e1d743b0876f0f2e0c346ec898494a70bac15d4a4989d612bc32f879d0e8e2e34239845712c62d0a148c29101ba037c0bc4a4185d6359244cc05f11311a1e32b845b0a2e2e8c3434a31805a3f724fac55d0bc61efc3b986ff1b9615ec11c89f50bad287628b8d9293ab08244ea4a0d855e3e6a504c6010d0627fe6fc8dd89287040c7224231861a250a114c55d0c3e08a41188f1d135d1d263a489ae92fb17844be40b7816e1a0a4fac077069e0f2c20c468f8a221a3a4efc5110a2622124ebc1771fae02f40c88d8c93ab18044dacf23135f15742ec49718cd236cc7cd496f89fa05145a884dd1e2a3a124acca4d0cae3dba4a7cd5f1c99182e3058324928b0ca43b78dd890db1c4c37f8234904b2784186896e8e9710f473383d08e8b0f541ab8ec70e8a1d2c097877f1eea0c1238bc35713fd0f4e4a78a4080bf0f4c02f82a1028a0c1427e86690d1619fc38b8f151c863ff40dc471789fa136c5a68f051dfe02fc7ec460b8d421c5a2f2c64909d637ba204c65116490ee61448eec80bf10242fa83b91e6a017c30585e512f22a44310c5ed10d9179630085e11fde209a204c05f1fe2)) (q (ReplayFast.packedGroup 6 0xaea53cc1971b5529ce6568bfb040a333a536c17902fa35640a84a67867a00ca52bc0e5024129461368222949b17541084a4986920f9251bc5fd0de928c61868fd0945f09c40fd4a078932368a4fac307064d27ce1838e2093e30f8c20b49e597ae331c1d48ccc8e2b13f423381430e2a278e7fd84dc8e2b13f438a84d907ce050c6b149dd9a8e26144ee49df8cba25cc32149dd82160aea4edc03700c5226644c8bc3190a31f24eacfe11fb5271e17289c581f6190a4dac58d0c7e159c2b482bd1363042c019498585460a94019497f86ce25fa4b9c2a9130922664b98898930b0aac019498384e607ea4bfc11512eb390415e82a3006525ce1038201179125c61838b3692df045415f43df87be215a4b5cbe71982259e1028ca892b7141c6948033021a12224acc2bf057a0a7c175495383ca094a4a3c08d1c15251632082e09267277c4488517110d226664a8c8517a1221607980f50c8521e60c9852a90ef1424580482598021e8461d471589fa135a34ec08302f1179623384d88af72d5474a43df909a1294427416f90f2129444240b782de02dc1ef813f0c9a25f4153849f00be140c08a82bd091e07641a78d2487bf22a405b83df00be04fc24f8503022a123c1a784698c9a2ec21efc05f027e127c05b868702de0a9c7f48503022a0aec15e8ee5091e0764319863d08c20d3c1bb85d31f6e15ec7dd8771073a34b43c28d5b142d02de1ef882b027e05bc1ef897d016e127c44087150c8e215444a830d16cd0f7e05b82378c021bd2118c64d1a7902de0b7897d016e04fa116c881094a223205bc82d115202dc20640bb87be355205bc49f00be1c541538a310c8e140c51b8601016e068c2ab85510cf2143434e852d1ffe02ec21d8d55082e02241ae8469045a08c427288570bca0c3411b8a7c846340044e940b78c0202dc272823110ad02de4e98a51061a0a1432b8517016d1c5615381451dd61c54189896687bf2c441ef86f0903b2084258881c8f2f12c443b477590421294411475d8eba12c42528a068ebb28042558a4e8eb326c425589c68e2b017c78a81ad0aa11a1e5be8714881b220c43384a3111d05be09f849f0542017c281816f0aae154433c869d16f6051429680c108761d642068d5482df0a8402f8503035a1a1c5bd82bd028a05bc3ac80c10a5a153c33c8b1108391d6618f8b2916551d262ae8e4a8e2b140c1b48da1091e118438a86790842105c0b986f10aa11c5628185570a9e05cc378841888af082422b4689828a13722eec05f08be05147cd80310bb91a1e0d6816d16f517ee44b84e710e917762818ef716f2137222bc3cb0bb90ca605680ab063d08b67f48669152108a619d839c843315742eb413f8542086408a82bd0f32051409f81d91fd2017c281897d045208b414683291dca123c319834f00a21c54728833903d60c4c0118b2508ae0da42fd86871b520e5c0d785508d0f18f43198d328bf72914544898113e23e1c27384cd861a37c222bc5d3077332c4669820518010ca61508219022a0aec116822912fa0af40ec805f0a0612e42e986651abe1e743cf85590aba156c3b9857d069e123431984610e2a0b1c7dd89f113020c34194422d87720862114c97d0542086408a82bd0f32051409f81d900be140c11682290a1a14b42a28549015e10fc247817d00a2024c1b485d30d1108a6116805f04320a8408a82bd0f3225f40a2812f03b2140c45484cd04523b942478453069e15ec3b8877b0ede1d6438c85510346115c69a89530fae271222bc9e514920ca44ba42298542045415e8799028a017c4be812f03b2140c25c854d02fa01240f580310702123422985fb08ae139c4a982291389115e22b868707aa28ba2fdc9e5149225144ba44cd80be08641dc82a1022a0aec15e81d91fd2140c2668ee5091e18cc31e8461069e01441b48fb70af6174c7dd877b073a1c642a88785034626e43eb8946899b0a8402f82190772045415e8799028a28dc1168679057625f40ec85030cd212e47ce85d3067207ac01881c703960bfc16586431f7611ec2fd84170796145c6e68a7c88af115c26646898f0a17ec50c422d845a0a8410c8115057a14344be81d9115217ee3008dd91bf21a2222bc75d13b908b6334805f0a0619fc2fd854f0aa622a410c83b90542045415e879902de0aec02f84b90ba605144be8503146e115c59e83770c6618f420c8715079635d416385c10459115e150805f04320ee408a82bd0f32051451b816f057612e42e9897d0a0619a419c81eb0062071c0e582ff0596190c7dd847b08320f2c116cdcd130608b453e43b985420454529421985420862148c65d0b7908664be821905221d241dc84e508ae13943378f2512e634ec33244579e4a278a1dcc4571e4a0ee44b986650d4a145c4b4445788ae278c33286a50a2e276a22bcbab1266193422b87968e933c944e8895f050a0c3434f47458e320c9238bc64d15151bf63008ba90cc90ee618686471e810a464be8219028a3e6c182801d006208244bf838505222e343268a790cbe13c43ce89c30dfe25440ed8774852305143cc8301060a09b44bf805f0a060a445c68a4f144627444af865105060c341dc81db1be20ff4643421985420862290c35712b11316186865913e908a614286010452131430f421984320f4c37e852112b61c5c41286470e92) (ReplayFast.packedGroup 6 0x7e2011c1cd181e01ac0e28c0b180a3fa413884991842067c0de85950046073c60d811d1839073e0fa81cd039e09c40cf833709a60c82011cc0b180a126461081bd0052008c061843b183a306c5d9811d8666016401c8b0b01361c9408e86909fd3073460781c5181600c4014802304be30947f48ab11842126460c85b708820e827f4c25f184a095c6088fed1fd13fc60cd812c9fb73f6c6074fef81be016a092c42506620f62006c00b001a04927f6c5a71845271607c89c49fd330747f48bb3040630340568fef18323fb40fd4fef81be30245d9818300d6014c60e80c5075a1e5424c8f2f18421a9c355825f182a2adc6124fed806202bc1d04fe9884a109c60d8ead18312e661a08b989fc3186c6124fdf8c3630727eec2cd18252d8e21d8b629fb709ac7ecc2c718252c6e1608c0f1636301a7eac20517653f4e2698d749a072ecc6d38207181516762d1859c98df171c2fb8e9697fb0ef46374bf197fa2fc41d68d0297fb0e941d48bfc9ce30ae46cc804d0231323e1038c8e988f142420b4bad975a311a624ce7118920fec60e4e7188020fc460d4dd187e239c2636c0c71ba1310e009838c98830c140cb82fe978331b45e04bb798862edc1028c409c73059c71c4fd1861a0c3c4574fc9875a0e945f94fc589e613d45104b5b8e321c323fdc44b0a811c2622a84a508e5198e2fa87fa85e7198c38482f28ff714141ba8bc28fe713fc25c8b5a8fe31fec3f984e30fe11fee27384ed0ff53b9625c8ee493eb1c644fa4fc3816602c47e14acd80e601c45664fc393460c727e0c15703513ede2418382934701cc03889a286f317d41bc4fb58bea162a759c50506ea3acc5ab4f959d4a236a48ac9cb09de234247ecf951a55231e47e84eb1229231646384e909ca2312463c8c709e6266a5b9c421083a0d3c1e58b72940b0da421043038606085c50243038066051c1814fb386c60f8c5804fb187c2147c26b4fa584a2037404841df8ad2077c5ab4a859f4a244c2748a848f2319143c84f9f862213bc39c4f9d86ae34aa7c3c5e90c3d3e0e44f844b10e93df62698d52826304c46f24f7981a62c124a7c5e3129d3dde257889a9eeb19741744f3b9e760f9a7b7c3071a911dde13b87769b3b076c74d4b638692133c1e842e185c20b940cd89c7025108d61848234968b2d8c5a24cc98c8617146ce8cc8953b007454e4cc984e20b4c0fc4095808e025264cc5f703ca3a62640c5f70b192f461d98cc8979b14141ba8486977f110c5e84b2583322c9206ccbcd01b208141018c8a81b332041038c9881ab034406a80d9177d3dae02980d104ae02926c0c6510a1e36023bfc5070efd39c619883d91ce20d6a6f1c45b1bc53d9e30085d89ec7110c6de4f598bea164a7a8c50709193d261f1834c928b18cc4a24f4184de088a79bc505091d3cd632484f30e712e965d286229e5f00e40314f2380560e025e3c03500f500fe01a803f178d3c8607681209e3b03b409c4f1b83aa086a78ac43b09a639b2787c33b1ad93c162d086429e070ccc216838e9dff00d40314efb803600bc1c04edd82ae00fc03e4ed98bee162a552c0d7154909ae0e6826b03f13b0e7eb818f02ed3ab621c834307411f1e20182388f87180c75282890f863ab43e34eb18a26213c0d2880c958b0eac5624eaf8782174274ac33d1ff53a3e21b842b0a792e762778b9c8f1b1154252878c9ceb04546cc434b8c7a136426e834b1ff5393e21d83e49c9b04545b44e4b8eea20b26c4c44906a618743c78ed28eff34a4243477d8efa1f0a3bbc55d0eee1dfc6c485769a1f199c6874e439e5e175a71fc05114cd38a60b8814a9c4b16b456f4b79806e039c0aa80cf02722de40314e218316124c52b4e0b886639d26f7c427092a39d26f2c42d06660e326ecc535030a3c32587c0f71e150fb675a8b0f07d9373627c8edc9b8b0dbc2fb8e248d371a6c0f9445d81ca117424e4dc189da3bea6d1c0cf034e383c0314d93875234125a5c4eb095e2d2a5d2cba50cc1363614c82c29b1326bc0ec8209049935ee321847d0579358614185ed1f791b1606c86c49ab3193c330879b1a5a3a9269dc36f16ed34d61b78e24935b109c4d64aa989fa2aa243bc08d10ed08662f182188d1313f434449af8bc626ba698c5f91e4134ae2f18e4c96af17d45ab40cb81963aba2f2c4fd0bc92d362fb8b4c96ef13e45bb4d2581de3c22666c0311a611c4602a8dc4883706043884419883619f420c4b05876600ec0314795935a0eb46b587950026001458247798c8e1de2658c6470e7132b62738726990f013c6bd8118990b15ac6b64c3b809e0dfa5fdc1d90af92f461348d40948f17842f58a46978701bc03a841e97470b2c3214b8d8ace0d9c2c54b8b8b2616342b3837e96f337a43544b678cba17024bfc37b12fd2d5622f84631b552d362b481df0b192d2607a817a950f06346d544ad9f3e12b45434b438066050418146a58a221a924eec1e913b926ce14f8b968eb30b443214235841608d2258c759094a12c44d94ab395660a6a59ec37508412cde1b3846109192cb60388073060928fe51f8a5d09da289251fc4eb09e228fa533c07514cd2c960cf8300963f0504085817a95cf0a6c55981508517029c059828a9553042c0a1817a8bcb050c2f24a9184c6087a546c2cb06012a2e6d78ae6808301045544a7d8542))) (q (q (ReplayFast.packedGroup 6 0x47401981c383ba3e4208ec1e3022e0af2051c8c709e613bc52e40999fd6292c52e40618bf2251a011c4ad0d0500860788e28801f003c65c822f1915003e119822b1905003606b8adc8017002c5d9800d181a096412e82031822303c04c8c0a801b305400580a30019002e010800b001e306403080af2022309461185a51a9500860058329183a003c60c84290856308461285b70041002e60a800b181a00367ec800d180a018406280ad176607e40ff8db51816081c6088c2301be16b460e8c091832008c3ca400b982a00346028061018a02bc5d98053040a080c6088c231816037c60e8c090306002c3558ded0d4e379c582811d182e001c002871103e21e4c8068c1880170034602806101be30240c1806b00d22c6c005411d80c203140578bb3160a018c60b83b7075a307c58b8c188143151c05040b9838a2e62005c061183a003460280c5176601ac0058c0f023e3b846b58c170d5a2c1204cc23b0519018603084d100c202641398fdf184902761588b988133307461180610132169c7f040999a06018660885ab0525015e05c86dc801b00348074039884e0e943de4021804210fc60883a10062260c7f0402180c23bba00bc33b17f900560c28d86801b015c60c800d001f109c60e400d855a003402b8c19013a301460e800f1ffa3022007c00f03863534608400f8132303400a8c14801b0ab402b8c19013a301424a8c1f013230340068c210042009c00781831812151c5d98017040a30445608d40802f03046d2400f8132303460a800f002b099c348400f801e0b045268c14801f04740078c2505ce0274602801705e9003e08e8099181a015c60c809d180a015400b8599001e37b46f38e1303e600541c780391839003e0068c2103fa301c0108027001e01b460d843b09a60cdc061426989a614b208ec11d1822070e04c84d0823b02646068057183202746028055002e09a41318c25181e16640358dc90385028621d8f7c801b00b40068c0d182a09c408e800d181a305404e8c050316015c60c849903fa301c00b80e3055a38240358c0f05f63c5a006c0a100ae306413a8c250b320274602818b0932005c07182ad001a382213acfd5182209a413a82e783fa301c017802d00d601b460782e7183509d6156809d180a062c02b8c190932005c0718e09058209d460a42e7887a088c0a383d083fb07f4612809d180a061c03480571832005c07182ad183a109c503871118420b041738c1489a33f5460641fd8132303434885ab182a07f452642f581c61c420fec057183210d404e8c05030e01a400b80e305820ab43884099805a30541388fd903f1015e02b8099181a028660a8bb30582003c18f82671d51026604c85ad1845026601783a1013a301400b80e3084610fc21c8c21183630740c5806d1ffe0bd460e8fff013a301402a8423087e30840c580170872306c03686ab0d4e00bc249839d183e0eec60b8b051765015e02b843f184202746028423031630747ff80e3002e10e460d806d0e21015e0178d6d014235ac3568bb300ae303404c8c11183a3f6c5828c171c4a308a04cc02d0b7209940fe4057976602846b586ad040a015c60880990b71015e61183bd00ae3072050cc150f5a02842dc8c1117662e8413884d08f5b027460280e3023d16e62d5809d180a005c071802f0042009c0078abd0186031406f8bb31812060c08f87111ad601a400186ad180e018c07e80ff07461eb461144d1804e008400780c3013a30140168abd0316060c0c38c211812301c26880fd013e07ea0fed011184a16dc0fd409d813a07f460885ab84ce30520fecfd5181a00b407c80fb157a308c60982cd03fa16ac78243299d562eca04ec0270042003c04e80c3182a304c1648328813b02bc04e8c0d1faa3fa2156cfff183906fe1808222813b3f7404e409f8b6616e4321409d805a07e200bc01704aa00b40fc8061002d00e61d68bb2802f09546068261184a184c6068c1504aa003c18e8261184a10f460d844118320ccc2218c210042097460782591822305404f809d01c600bc00d802705da0ab417d8c071cd21b7c6888c0b037e005c01c8bb29f330aa47cc8fa2a02310ac60e500f801e04a2556c4350b320e3a3acc2ab01f61d6213ac275149b003c18f46919faa30420e7c0cf00c5064612f8a4c801f2ecc0078c1d0d22306405f83b70766307c58b8c16801f30740078429039d015e5828c16801f2ecc0078069180e065c60a400f984606446048c1d1ffe1a4460c800f181a02fc8078c250b4a2b7c60b805704ba3054607819f1cc230845828c490a6e2ab20bfc74308a1015e05f86911832403c61285a515be305c60e8fff001e303402b817f1bda3834582500f983a3ffc3488c19001e303402b817f017e09846f68e0d160a305c806c33b15453ffe0698bb28d233ffc348500380c6001c1c74abf874a2afa7ffcfff0932073a7ffcc1d0322302421380d71ffb1e545d94191832230527f6c1d504453f6e0688bb2872716b40fd400f817a003c0ff806198260b1c60a400f8d22308c2d38c250b5a306421a8bb300c2003c0e7cc21033e3052030cbb3015602f40fc81c51816081c7f4400f98321264612859502fe0b0409186d90e5a073c1c98061001e004c388825f1fb630527f4c29318211a46602819b18290c8627f848c839f12641c8411d8582) (ReplayFast.packedGroup 6 0xe1e1ea83868a43280c2908a12950f1a0c543460b8512182a580c2170a1202345a4833f06922c025a4c7d5168600cc17d8b48950f1f547808b51042e119a0beca8702f90d8e1b18d9e9bf30bec6e749b18faa04444d84df781be3c62148c1f5052127164e281289bd70cbc1ac4b4788aa2d1a6f1c1e50bee387a6e4c5ef195930de1f88401186d370e2e980d89b671dcc5fd4d939b260af26cbc115166619047a842c3822a2ccc320848883df0a640f782c296c3193c6f847db89f22d823eac7db0dea18043ea4d95884e0e326c9c6410919361e08a8c769a9b193c2f085ff1751352e3208b329a8b02342fc8252812f025c03146c18bde1b0268ac185035134361508d9a9a03045470a8f50997b13fc77c4c798bc217fc30e4bcb840e2f2a5fcc45f0e050bf632182fd1e352bde5fc8bff1b26343231dc05115ed09b6136863a97f334047e48bf898ef141c2474c558bfe175e2eb861c989717ac70d4c3987ee1e221c3cd2b070e0862480c9070a2e240261ac5d519792c360388f1e8e0b31e461c8b0d189508d63828234886f30d463b8b0d18a910c621584370862345255dc38306fe17d474c4a4980d22aea267c4cf0876292200ac537002934ee19b8550886b10d41c84d39897213fc2474d119a521232687c059086a37aa685c6670c86119e23384650065271e1a489b291e719446f848e98bf206ea473c8e711e623a447589c68bb3155c0c9854e844f19843ce8dcb1752089c2ec4415882a2c5208fc183023d340e21e83e69053051c40fc46702011ebe03487ae8ea3124c5e34015884a035c00a87508baf0ffc1f885d68b931724677438b9052208c1c5881e906720cc41e84a5106933fe22f846702312e8e4b98ba299fb0d744f8406b80d6095c6f64ceb93aa219a565cc1d15963792670cbbd0b8933365e6863d16ad0bde10482f6929f191c4a74cb98bd22a62659c44b0c4532be00c8f229917171c74c4c838aca09d2193c32718cb391c6d647b580a2161c3da4c638526092a5cec1a51739245648a84f309d6235a630c5e1144530be2f485e1114118ee31a863b0c823fb2616c0f91fe105260a484dc8937116c28b849a97bf06045ef4c278bda40025fbc5ef17ed2de60c08b78963700ec58d4c258cae3dca611c5e11ecd08d62f382349843139c6f14c1f80d63daa064c0c91db91c560168714816f15c405b413f8ae204fa343c4b90d0d30762168e90824b0fc40924abf884e2afa60dc5f91a1d30661208d9494eb141453a4c1789ee3ec260ac0c71dfd304e2488e0a967313e459c4abd82e62af20c6c16d031918be0ca8dc28b8318bc31b860d0b8211046de8150982300ac66649c78c9237da155c2ab138d1c5600d8714981f17b42384a97952e225a4f8c4fb13e110363be840c8f07178c3c14c0d85523e8a5fac6ef08392fc606d8b1497df036c7644bed809a365a5efc0c91f812f1e0c38f2089a308ac5e3426f84de2ca21d3c4d117e20ebc1d583a717dd13462688bdf076a0ec45fa4bdf99fa0edc5f644d189a233fa5a5cbdf19c12d16089810d13fd1fee280876b8bea0dac20b46cd9c8a15f2360c4ed06ae12bc5a244c989920f2c623432386461daa24ec4ed0ff5041622a8651095e13ac32f8b4b0f3a1e6c3d287470e9e1db43848e89093a117429e80430306041406b86cd0d81019603280a4928f17ac4a34c0b83ea075a5a3c649168d30263b985590ae927be4f7865e97532ea43304c07897234ea602c6ef0d252ff62b28b5697ef13c47bd4a99861e1c9a268c4d11a1527d6333845f1f162a6a37ec5e10df9230e3008603153122b630188a490b70c4403c84f51a7208e23cbc1e512b11df63be84ab0f2d1df642d84a510b91a6603586988b37013c7db42718c063a943be859a84d709ac595830504e2065c18f45319f2619946be87a70a6227d23cac4270f2922ae0c181a8829f053c45683071155053e1868309118505260a4814f0332135a5dec3471ad92eee00e802d02312b4e0568ad2977300b40188ff506f20e0a5d9c04f15712e866fc8d2a96db108427d83d108312c9630089ae96370ed46ec8e0f039d1f8e55287e3020d269e026804902f50b9e10582e6853b0a744d382fe960b0a7c4d98db295bb2cec0f2827492eb07944ba4ac181e2052a0c6c0f1031a052a55ec0db1507011c04842f583ca19f417a8a6996da0af252ec46708ca351a526c98502a2190a525c4af1b75281e5038a4b177a080c6324a4b840e08045dd4a0798c62ee41028c60930700b400d81ea928f112c30e494383d22d7247eccb31922080c60148c79cfe32ba341c1110d051ef60888b5c8f5b261415e477986ae3b4a36ec3771d951a462b285c7200919ee33d84208d13078c08882bc8c17182c30f468383c62d722dccf7710fd16ae03a843b19d5003e0078c2f184e089c616456394d2144c54144a18ac6227c44184a1111d158e2b1894310f5158e2578f1289a32fc41d98bf6890b39dc17140b98ace0d1c19d86750b21017602e80b88653117c3268b69091a127c1a788fc85eb0d9c1bd848512e90a96152810b16bd0b9e2f0856283fb0a9c0fe42ad86d23cda13ac5f70b2109ce112805e84bb18d431981151ea2096615e822f869e2fea0ffc68b1a8907f65a88689164a3a120fcc369098107ce186877883e3045c7c58b5c838b0a844d18fb30bf2)) (q (ReplayFast.packedGroup 6 0x37ec7da4df99bf63daa148c56d0521065e0cb8df88587141c1614715805e1c52536c67714d93c6e2b38f1a84db0be41364c2d85aa30b253ac46114e9132627184c88e4f191c39343238cde0c8a525c4eb1495071627d81c49ce30a7c7384a058a0a2812721c5e11c852ee600e8bb8801b06140064d898bde36227eac87f114d2b162138ac485eb380417a4add9c022b72181cfe3060527764ee8fa288af1dec22b8876958f013c5634fd1861a0c1c40c4993932624bc184898893270c341838920900b3f4440283111035234e498831111a525fe6fd897e925324a449d8309132524a6186830712513f46186830f10013f26497831111a13f167e288cf062224b27e2c30d061e22c27d5cfab12760c4446e4fab861a0c3c45f430b9f56264c18588dc9f5b18cc6704fab861e0c1c4654eef8956223251ac87309ea2052478ca3511e105260a483e7017e2e047774f97894233ba7c2cdad13ee1e8a7bec6430682120461d4d979bf6365c7d98b329eef296c27788fa9ee7076415b8f970af93d9671d8dac9e973e147a546dd85463a2436e89849337266c271899c9e973eb452d4f498c02309a486ca35121a139c4784a3589d213d451a4ee59f563ddc27a8a3c86e30dc41af8e89119a3b92791cb7709c21fc4243c487091e11847444f218eea263e18683de91b3015c17f48c991b22324187898e984b3d9432149cd93b21c244e648d9860e0c2c46c4a718c023092514c90309ea28a2519c56b072a0d742328f489437043c230892a83d304546cb8f5103d23dca14ac24505291a460f4869091f33c8c27a8a3291d7085c0eb48e791d6239c27a84e9143523be47c8fc511dd23d647a88fb09e223c247ac4f309ea288a473c66f11d623d447348f791ee1c244814a6f902213d4438431f9656310418f49919e9629ba493c991061a0c1c4934a1f9efa287a2b1c5630a2229c250fca1f11ed23e67e288f895032a0479088d89f833ab41e24939927222f418688da92730c3c1888938941b051c5064829855e20a27dbc30913193ed608a8d0105763ece1b8835f13093ec6184881a9f470ae415f811113093e464d882bc931726c44c282ba820b04144c54f7d89e613c44764f7b820a234a6a0c2a31a813dde7d589129383270427a88d8922313d44884f7383c223327b5c507022a2cdc161848908c624aa7b3c4f513f13d3e0a48b689e47242427388ec9e430c4449b4a3389d228ca78fc9ff0b793be62c18ef89e370d947da4f1984a2093406e8a8284cb36e41324f13910a0462630c5eb18c13c061b38f009e0b0dd47da4a5988ce135a51dc5e10bda2602510ca21147613c452c49538bee254a754c5671d5109960fd826504993c062b2837b062925d674489749dbb03c41804b8b8b2616345c5863f009e2d7a44dcedd02a1204e40981a511353be623d86429d5315a47444d8b9b16221243ec87d11112a06186830f117521fe43f84a5111523be27888ee944313ac2768a20932324e41848990923b0d7c4ad414f829e3aa418583111239287e27a8a1e94df29bc5404eef9b9a10ec0a4c45f09f2052407884dc91eb139c47a4eeb9dca123427c85229c1f04747074bf98f32017c5fc4ee18cce117c3214edd8d022aca178cf4f05e13b4e0238250862b23344ef431386260c540614925861a24925a8c01f16a13b2673b8eea8ec70a7c164876302513b0e31e856b09123a2608b8e889d570cec7dc4b458a0e18f45a28488890b0a9c24283009d530c3c0a749a589ca13ac4d24e9189ce21a25cec30f17390416289810490b717cc42d4e89821e00ca742c2810e1921f6252887c9cff17ac6564e69854e0c0473b82e8903f07d45b341438286207a723c467160939165b383970c2538fe1878f349c771e6c6968b7e927f03c408c48af915e13d449f4e2993f213d44724e258c02251a5bdc14505423434543819f16f5387e046850902f1294e52984889c3714446e04b5b850a2d6a4fbc6010eed08862f48e0283ab075411049af80a22332470c20b135d1dc63b88765135d237e46f84f509de27da46fc8e109da237a6c9c48d1b26118c23081e303ba00ca70ac18f025505f605780bf036105ee0be817a9c27130463b4e0f83ba2332705c11514f936062718d809c1307d42e98fba9a8f351c7eb4d9f9cee3b0a529c11514a5355e4e282e899c318f43208ce09a8f065c7f34a538c82294a6a0cbbb057934460a58ac113062d723eac7d51a212c363ea8b0c9a171f5468544678faa119a5f6c7d517d92e8e3ea8ba2968b1f545a249758faa25d217ac7d505e91eb63ea87ac94bb1f5452e4add8faa2b722d5c7d50b552ee63ea8bb893ff1f544ff4a4d8faa2932582c7d5160907163ea81c497331f545cc409d8faa0272694c7d51c7d0c0e3ea830293bf1f544ef4b3b8faa2cea3bfc7d50efd2efe3ea8bbe96871f545a149b58faa26d2533c7d514cd27763ea89dc92b71f544ad49858faa26124bfc7d512fd25ce3ea897286f31f541bc4c118faa38ea5cdc7d517352d463ea8c1096931f546a04b198faa355a558c7d5163106be3ea81ae94271f54558492b8faa351a061c7d5018500ce3ea8032919b1f54694474d9fa22334188892a8c3b39cc30e46c183b23a6a313c4f106ae1b0431286270e9a3b4a11ac2351d351dee2fc808d04a11dde35085e90eee187a11ac2350ef5) (ReplayFast.packedGroup 6 0x3a942b145bb8c022c722b5c9290bfe249a1a6c56b069a16ea521ca4b18f1230600f803100ea342c1f4455b8ab615e241ac835061a0c3c4604a2597d633dc1d68cf4901b3e941264351944a0d4453047df901a1f7a1a8c35106aa290a512c35306aa28923f4c7e704161fa24fdcd2313f533167cf8fc8991b227c0d2885690a7191c7ab48139026214a1d0c3a10785312677286fd1f1931167d181dd03c6262a5ecc5d3063517562ea8e2c97af161c2e74bcf9a262f3c60142e5853e3c4c4a582e497a717444b54a7f94fe2f4c1da83b7198d2f4e5eb83b117a529fe53f8bd89803183447e4a9f8f0a2a7c5f94bff87660eb46624bad98922eb46224bf398022fcc1da83b117fd2fce5f983b71a092a765f98c8d040e332a4d7c02f0705122668d837d195e2a7408a82c3135e122268ec40d178927ee4fd844b1421346e283850906f9341e42c844b10c1216e0ed885a99d719042308e8905790b7e73b82de99b7148c22689331a311136226844910dd31fe63f8bc899a3223c28b8896998701441c044a7894e33aa65ac5d3067225aa563c985158d325e2e9896a894f2754253434d8c660d32644cced19be10046194c7f993e0eb46514bcb9c223b225e2cbcb1d0e2f141028c889797325c5e58c7e986b013c7894bd1809e0e0a53fcbd119a1286612083049413161c50445d5943208142ea4a19996a30d466144a38eba29fc53284a3143133662f6882a941328241c14c019a0e30041d98d1a99a700bc00f8118999b0a845ae8f9b009e24fa647c66b08f23b9a612c103056630925dec5a91779312e25f840d1d412fde4d182a11a152fa61a38d631779002e01b803500152f565e983a517a92f8e06781aa97c330046478cd297bb230c47e4bcf875a34725a5cced17ce0ecc66f49f7969627dc66d8be2894f227c253888e972f3484669861b1a352cde5f38ced075a3392563ce89057508d60ed823493ef33641d28bdc937b0304702494b85720aec0268d5085cb16cc17247d186de171c3488d351ff219f415b89f6857f3a040f28ac7057d1f2e3e884ab0f95077e0ef8eb2920f13b427384f5120d077e33183750a0a17d459b842100921f540ef808f015e0f446c248cf916613d44a448898956222241bc83709ea139c45b4837916213a44a547fd906e26f427488ce8fbf234427489c889bb376c3ef84e90ff9084622f8211067a13724ffcb9713fe277a0fccb6903f21f6a534cd45049e3a4c03081c700e6014419e8d29168617947a14a538c02390a51ec2891f792876756841694373ddc27584f3122527de0f087d493e73c1c27884eb1479278e039806f1bad25c63b987470aea18ac23b4947889617ac4a3849d1b82188c747825b030a374a492c07300de0942473c1e50bf20af4473863f0da1239e0f28e01057a1eb431f8d309077377c7638103069e29a2406c4f3101920e62ae8bb11f6a3a6a41bc4f509ce2352257c993095e106e20d8307124920d6187830d1f3e129445a48338cd6239a3f8cddb0fe120c605681be8bab2f845f485d5179d20be0698062901b139446a437383ca380474082b906c20dcc4c248038c02312a3e9cead07851c9e0ee87ac8d2b15742ba8d8f0d291bde1ba87da85eb0bd470081e5171a2d7c59b837b13091a661828c411581194e2fa8e971eb1106e7db89348423117c4f18dcc83db084441d865304222154330879b1a5a1e7c0f6849f0c8a22341168eef10ca106c40a830f0dee21cc34c88a106de2ddc73f88948def2df450e88948d3321cc2f78a350e4d106e10881ed0d3208b2108c1ed083620cc108841b105e07b424f88350ca212ac418836f16ee20dc2f086f710060c3c7034211883620bc0f6849f10720844401830f0c9a178c5d88df1069e13a47a947078cc633345e6837514363cda37cc49f1bf11bde0f68699893e0842232c5f913ed106e3298f64879b3d5444442f3901e12a440642c583ca0dbc5c6429990d612ac42c4287901a12ac40342118a0e045452941ed9e4a20ec79286530cbe1e9c38c885503da28c441541ed9e4a215417581ed102a0c3c329865f03df1e9c38c8e3683db08943e986530cbe1e9c38c879b0e0e1e743ad862902a611944228307053227cc4b88d8d05e607bc1628325083607b4104821101da09dc14386f70df2093c34c8b130dc21ba44398121027206a41e68d2688cb1f64329865f0f3a1d1c70588811aca29f434181e503ba040c4c588a11bbe2fdc44a887309fa051423283e309b927c62fa836513e118ee680863a9e8b07843804931850624c26fbcd451bee1dea680cd011bf60d9c4ee499d84a23d141294995932a112c4ce4fd786ce2612086c113021a2cea4b7ce9314ce018231dc96f022a18ec6804f07944613b452d4d8b9b160462497c92f139e0b9c4c44a4b860e0c3448f49bf949626fa63cc92d0612261a1f9cf0707e631e21d4c3a917cd26d670085f70b1a18fc4da4fb583b20d3c22b4f9f861e0c3445949b5969e26d27a9cb77106d3aa62f38f9e96af2d5c3318ea88fcb1f947d48b571d533aa47594b8d9c822b7413a863f023925d670085f7171a2d342c9837b12e938664088f5310a11b7632086dc950f38645434627895e189a24dc6570935134606384d0977300a45dc4d8189523602562c0d715891e56067879486f33c6c1bc497f92fe07a66fd81e89ed7))))) (q (q (q (ReplayFast.packedGroup 6 0x7442c68fa906c212946d6879d0eea1914790873886c316ec37a41d1869e003c0eb8b5d020635944d182850f7a19a42c684730cca1e743a381d106c21afc23c8ddf08ea13c42298455174639e451346bf801e25fc2dd8d2e88e729040ebc00f12fe075c2b281ed053e2b8432e82bd08e63fe42c885c70cea17d420686650f3a1d1c35f8c2509e219943d387190fbe10244e18e85133111ce007897f0e1a1d743868473094a0d3c0f6829f057a040c0eb865d0aca1f946458675172a114c6d6879d0e8e11dc3bac4f110d51d761b586b38eba102440e4473801e25fc3868dad0f4e1c643ba86b308e51f965458f7c8e1b0d3c00781ed053e0af408181d712fe1afc351845315162e5235fc6650f4e1c6423986b31e4a257a359ce8508122742239c9210812267a0ebc1d7001e25fc0f6829f057a040c359885308e51ace28485f50b1a2f0c14244738d7e11cc27886650f461a84359870d0fbf3c944a8470d8c9a1e9c38c8ba91d0a102479546b3930e247c3598c2688e73ea433287a30d421e746e5874708f211cc7c9862b1252290c62a8926850b18fc2b385691f21075e007897f10a62a2c1a7800f03da0a7c15e810315c219943ce874712fe1afc23a845303a22d3c085828d050a190c16781d68d7f19943cd8d2d0f461a843ce8dcb12ba24ba142c57f1b162cea0ebc1d7182202c45b08eaf1789075e0eb83c101b10746007897f0d7d003e0e8856503da1974007829f050a32dc645428583da0a34007829f050a3594201c4bf081a40245e24285801e053c3be82850ca622ba142c1ed001e0744478834f029e197432286650f3a1e9c3a3871912b2040c6c28c8f0cce0a147c941d1801e07b414f84030cd22d745dd87df1a423e6c49f80470e1a17d40e8470d900a1c323efcb5d177633323ddcdb9200d100e00788530fca003c47885f5080619943ce8dcb029e380c27087df125e13cc3dd88da880707b400787e511e217d4332879d0e8e163431b863d053e28ec7738f390a1a0af441d8fc709f6100c26c8ba71cbd1f9600788530fca003c1b588f1829e22be5108fa91f25075e5e28a9103ad1f9600786bf851a174435f470d94423ea470146bf897e10345f044038bbe3ea40e8c4fb03761afa007c1ed053e2d5c326800f03a219742b28ff90b8e3b842c887e50cea19e433e8d7b0362275466d870c83a307441bdc2371f5507460f68b57001e07443f2829f057a36b43d387191c060dec24f8b771a990dee701837b0806117c6ff8c49051228e2201ce031b5a1e7437f86990ffa20dc104840908e22cbc20188f086f7053c6d68e030f4e1c646a6845f16ee37fc24f8f251dc907460f6829f001e0af408b810f19b20744457400f83da0dbc1b3837b001e19a44d18d6516ba26fc24085691f96277c16788af851a0e2e2e880d8801f07b41b78b57053e003c32e85651516331a007cdad0f4e1c640a7836f16ae38bc14687e50ba2183470180d91a9a36e43e2800f071622ba6a6c7fd146220da66cc5d10b1d331e7be8958951705445458ae6996f1a4433a8f130579296e27b84d8944308dc47a49cf850232da4cac5e119b126265998d1313e9193e4c189a702f6012466345b98b7227cc51083f31a9a193c1448988849b31844ca8277049a36e45e249959dda187c52d89950bfe0c1c4e745b98b723e4a6c5c0b116c3029c05980b51ca60362576c34115d927be32889ee83a3074459d80b303f5092e2fb8bbb04963c64418ca5104c606fa125cbbb12a6092c5418a51106116e65b085b89b0b17d42b28c350b21092e126824b0bee011c6c54c6380e601bc05380b318c516362fa8d850b19208e411882c8e5f1cbc44b493d851224f2436c30d10d9361679385d0975317b45d447718ee23a6a6c1cf9b017a1c0a6aec2a1060a31046884aed9aba2bb24d3c9a71fed358e1518f449a6307740f182b11a15349e3938032852b012414a4d239306390252dca5b0896288a689c97f1a0237e40f482b11df10dce1b985d11bc524f6141893c97ff079416285d112e92f562e38c98958f376c5bb8d1316d1297631e8a5d0b210afe17582be8def047415c81dd158d077e37b81de9047209c254882297530a0c5d448df82f6237c80549b78bda26da4f2c9e517fe2f52290c5e11e210ea667283a919bd0d461a885209a432eec3a64d079c022cea593c2b31ef911362268d068a9f1084023808f082e02bc79e41b18362153a4dfc3671d1126ee1a08ec0931b011c08c42df85be0c02469c4bd1f2d22ce2f888b0906b331441a84a511a5214e1ef8e4b1faa3a943018d2083630cdc0d846258c4a214a3efc79b1a5a1e8c350895d09e61f7a3ddc8dd0f762c9a3efcf251d4a246a142c14f0fbe0a14459492f925e27424aec5bb184e3a944ae48b3916613cc27489568fa71f4c20b4989937e26ea46fc04b198d22ce45984e5116d23164c684eb13111f163e28aaf16711d367cd80bd15811c363a688df1b75087640b84ef113d02f605e821d18810a162f682850e721c344624d219b06309a477c60311dd26de18689b69a3702341ae88e89a270d7c7444cf789fe364a5f5cbeb19e60ecc67b4d058c0222a267acceb06c63a22646cc8d102d17666698bd0836317640d885568b8734ac2e188a499970dec7eb4cc782f6024c0558daa98f303046de8f68963b215c18388469497) (q (ReplayFast.packedGroup 6 0x34e42ab8b63170a1062113c64d0c02089a2ebc5d709c613a445c45d792da13bc45b455b869e156a26ec51311fd0ca6007832910e20fce1f9800f065219bc4648a810cd20a844d18b5d0c9a040c0f686610f3a1e6c3a38d2d0bae0c3c481891911ee36446ad8e41023a242426e89168baf1934330879b1a5a1e743a381ed16ba040c4d182a10cd227644f689cd1b22356c720811d13c227ac26eccff16090fce00783290bae07b414f85b9143e23e426e84f508be199c48c8dad0f3a1e8c3d38dcb0d421c64307811d1c822c141f989168c1f28c445d45d7801e0ca42f589c111e627622dcc5eb1c050ca619485938b2608dc42a4593861e08dc40a42238446267223bc35708ed0ca6194858d8c9a36b471d887287f319143dc43298c1e07b414f85ef0b2616343f889070c9a36b4333845f0f3a372c77283291762043c08b83f913fe38f4488459383da183c14f858d0c3a268c5ae8e41022e19a427a8dad0f3a1dcc2dc890d0bae15743a4834f07f20ff42c945b99b5a1e746e584f50bde117c2dc89ff069e0d4c1fc8dff1c5238f4471461d853e17bc6d6879d0f46372c350861d121a175c2ae83728c3b13d42f781490b7212e41a988068c1f28842c645d788d224322dcce5108d2246c6d6865d0f3a302477045938b2612e45bb8a531219164e52988e48b1f13d41b0458d8bde380a2b4c28310b5159e46784f109e622c227cc10312e1084627c821088ab0074393419b833611520eac56d03a914c60f289b48a1707945c644df83ca25d21b1c46106c5089e2f3822689b719045fc44799a22373a23ac9a316f50bf671382fc88e70c1c298432989f20ca2157c2af1db911563b187b288a715b47614449830e29221d0cd91149d0dfe017810b0f59086630e821886e718042eb43618c4a37c215fc3570af90aa6038807509b509963338ddb08be277a131c0af0aaa3382126ca6714b1092e3fc84ab0fdd088e0238222828f13e40a38210821b18f40868f50843f178422c41499e9e2da45bb833d0291075e300879083ab0aa460541d18cba1c2c10f82ef03aa030467040b990d21294435400f801e075c4da897f03da092c05c81d10b8e10320e8c00f03ae07b412580b912fe36b43cd8d2d03a1092e14f8b4f15c238041428275054a26d44bf86690496171c32e8b0515ca2c043bd424b84ea17443dd88eb182102e600781ed053e2b840eb8b4f1c020a1413a89b512fe092c12685c70cba2b941bf815101720b1c699424d801e075c0f6824b1c020a1433287a30d421e746e58747053e0af40818275069e26d44bf85f71d5e1bb4131868b1d16138423c8c61049a16e2131c1d7001e38041428275136a07b475786ed12fe0a7c15e810304960d3c2fb85030cfe098c286855102e6183c4a942638cca1e743a3857b0b7611e435184f108aa3ce4515424b853e2d3c7008285054a14240468d450b1a1dec6fb8a6d02f2098c1498b0500c202ac76a4223901a2a0c056822283af092c0078e0103ae09d431f82bd0bee15942c98e97171a0afc132837311d21fec1b08047010e127c56e83c31dba10e418943739b5a1e6c696868b1836292c74e4361801e075c6d6879d1b961d1c1328e0104ea18fc15e8b8d057e092c2fb85650ab218f44748047010e2b7449f8edd060a0c4c10486f5182e16ec41d8f3318462a22132c00f03ae09d42b38b8d0bee15942c98e9704ca127c2508e9d0a1a15440be83a084cb003c0eb8e81171a09d42b285690c7e0af415f824b0bee164c74b82650c6218dc31e83730d163a2c2858449127e03c402382511ad20d82224ce9d0a1a137c25e8f5d07850dce00781d71d0236b43ce8dcb0e8e2e3413a85651442092c2b4863f057a040c2fb82650c62156431e83611d3a1bd428685bb0f1a20ec1b9893f01e235a47694373860a296c1048c2314d50d865e582e88497003c0eb82750ad218fc2b286310c6e2e342fb8265057a0afc1b0824b06e60ba40778119008e254c418825086c32c0c7188b8083af0d3c00789590206013c0eb8669054235945208453023211242b2836106d61034332879d0e8e35f437a850d0b763b1c23c84e109e63d84301890a86c31594510836108e31bd4300822c86c319943ce874708f20d82229ce0117fe26fc2408c0c889319a4027893f151a30d20ebc00f12b2013c2fb81d70c6e18fc31885651a0e15a45ff80ef01e207b4132824b05d20dce6d78a5115921a5a0ebc00f12b2380464081d70b8e0dcc665848103da226c5ca437392b20afc6a08c870cba36140a88a5105671a0434b41d7801e32044ac804f0bee16342e88bff06e620341e08d41127e0acc6dc864d0cc21e6c69681d110622f120e8cea510fd003e007897f03ae268c1508d6516ba0a140e8858f0b22177c2fa84730b8e1c04359828d0cca1e743a3844908a613c43ef84f1050610244fc84bf14fd112633287a30d4211d4238840914461124500447592822524401895e88e711cc20488ad1ac111ce11b882a88a7040c6ef86691f26309438482cb1cf2258a0e8c00f03ae268c1428b5d054219a44bf81d108a6290432e834113621acc2e3847288a7075c00781d113460a145ae810b0542114c2e38c11148211ce14881f518f23912229c00f03ae07444d18b5d054219a44bf8701051a19741a089b103ea12fc5e241d1801e075c4d1828512fe) (ReplayFast.packedGroup 6 0x18a42fe80150136327200ac03b0fce0fc439f873d002a081c3908ac304ae0d6c3b881248137328406d8c67030a037464a8bc91946168c649825709aa026a2d1c04b01ba22641208edf0b0e25aa14ec0db18ce061406e8c9500b2328c2148629018a02bc14e84510c360fbc6548cab0b46324c03586171bce16ba2d1ce5b1a0639842d188c08c2f02bc1978fcf193916be65180dd192a186c6558bc90f2613562ca8616853b036c6338bc9194618a4062873f1bce000c06e8c951792328c057825b04ae32ac64984d507ce00c41968f410f26165414e44d581ba325412b8c9304b616bc6554055994e015436b8ca10686135461480dd192a096c12b8cab1926340c2d7c08704de226226ac62909aa1ad470684ea89ab329c02a8bc90dae32842d78c9501be13522d7c34304b632ac68183ef04f21e2226ac6d71942328c2148629018a02bc5a08c670ec61ab435786e90e8611441f784010a4e32743048ead162e32ac2d78ca509aa37643c7c15718b51d8e3148c148daf328c21486290d8e1cfc39e8e0d0e422b0c36b8c9501ba1d262758c288daf096c12b8277179225ac65586291946005c64e803b07e20cc4092835b040e1dc2363c6291946031422883f707e230a464e80dd192a096c3a4405580aa30a406e86c71929000e029873f0e763834006800300c51b1e651861b195632a42d2861680ab328c65384290c52031405780670dae313c02a818b0d561b1c39d870f08a20fbc20083f7193a328429384c30a3a124c39bcb1719491b5e6518ca70852031405780ad014e1b5c6338fef1792325402987370f5e39dc62d47499956005c65447378c52328c062873b08a2186c4b384011956005c64e46d780ce328c65386d7001a1c9e0298bc88df70894119822b18fa2ca464946d78c5203143538eff179118a665180af074618a465283b1075632747878c9e8d7f30fc340c591194118a663f80af0c522c5c64e462999460ece1d98bc88b23054c0ab8c5b01e21bea2b7cc6d019608941158c7d04de324a275cc15179110860c0818306cb316c192ce77189d0bde32385e90e6d0ace6da89b31b6104be21380d308a21cfc6f38e0d2005028e0468b728133028c09786bf05023d2c10f809881470c9417b812f0146089402f88c50502087c159432586ca0c94097828101460a14333868b1d7a04bc11a821f08410d9609782830e4e087c3a44325825e0bdc3b183251b5a13ac3d38b5b13a10c9609782f70ec604044f342f7814604bc112805f133e13ac4d44235850608d2152c9ff0add04be0978285850a1e6c6968a3f13e619345bf42859b5a28fa097c2850bf2028c1b28285054a04bc17b86be854b17e446f80a2825f0a1409782a505ef199c2fc81ff014504be142866f014636b4193879d0f4e068c31487191c3e0c9413b812f05ee093a298c5f903fd108653084eb151d0d9604c866703fd0ace4d084eb13550a1615986f50c020a12159c96109d625ea152c9a513350a164bc84eb12bd05f63c7883a81472454051866b0512116450d410198ca3a1202dc17d15a62c3402d8100840318dc10081e51901080633b85f7050a08042c382410841080614285f70daa08043408252840319a478b86d7047a080414d428583ca0aca0e6c2851c3e01c40e6428583ca37da0e6c08d0bee079447382a50a62254c3bd82850b2204441b583650ba200cc6fb82131ac607345778a6d1f5a277a475c5ed1a91238e28381151b25237e33481fe86ff1a0c1508141163e28641bf48db83ca2e2a2b4c6470ad1233e32b86011ca922de0678a0a91633e0479d48af8b0e0df2133c2a104cd21fe2698e4e90db11ec1c148698dca37a4076813910b7130c29147c78cde1f1a265c5ed09951b462fa8b3b0da22d0a429c1e5001d1f0e42989b90f86285a429ca150de920ee2f884ca906319743348f01054e2b921d6c3ad001520ae1448283126d002e0058062903b0164036842d1bd919ee33c867a80af19e41468e6300ae0942406c977034a24da403c50716d2111c63b846311bd04ce3a581328f1f1e3c6ce480583b22562401c6491ee11ffe1b781e8880f191c2f987730dfe1ce470e840704711fe62fa8f268fe312e415647ef905a082c42347ed809209240f547e98b4a34fa3f3c42507e21eaa219cb311bc212642198c431d711f9601d80631ef2033c63447df85060a2440d4247848e0a323dec28912611c16140886c863f006c4d7426785fe099c18f42e181562bea13acb5f03ca18fc13a428b8c660b82039c28b00e61fb43f389cf0fd21ffa26ecdb9145e0bfa1bcc51109b9079e5a6803303ce0de232ac70518ad09c632a82708f733e043fd836b1f811ece37f82388f5b17b46df84ca8f232d44744477f8b9624f414687758c1a230c66a476394ca13ac54a454186d23a4a29ec5411d6214f21f5ce6707d5123e29184ad13f6129c2608d1885c318f432082e086ef2e84342411386c6256c1bb8113091d1d76553838109151d264e984eb13d11afe7f286be8e4f274427589e68ce7199c72345a78bf2091c19440098cba0a7c738894b01ea3db417181f70b4e16b42d08cc90cd219cc004436d81160db4474470d821625ba376c91d0efd1afe4e484e313951ace1b48d868d4717141df85bc8c6314240bb8b551d95189631e83208c3b0bac37b460f8a020da465e84b91bfe))) (q (q (ReplayFast.packedGroup 6 0x37c6148c95010a30fc04a86df00fe089411581a71926316c0c481d304360574073899680ff025435a80ab015a02bc5588c29179200d40418ca3018a2bd461c807f193a32841f78e6c812b02ac05680af156230a412b8bc8810b005415a80df1131020e2618083010a316c04a8c2902ae05746338c3f01be029c0268898814f00542618083010a316c04a8c2902ba30fc0358dcd02a618fc31a8b411e25025603580150c82130c04284d909f619f462d808302a6036c6338155187e025415a82a10546088a042c0150106054c1704083994601ac6538429002a03140418c29010a319c06f8bc9192a029c04d8c4f00f63c740658c5a80f700d402980670dc21adc052827900f5032e06f8c95179218a40d387a0814f01ac65380150312062c62d8c4f19360b545ba409b81f23c22042c0831852328c0358ca70852005431480c5015614dc0c28c9b010a313c0208c9d0136147438786eb0351026e0358ca7015e12642498737193d01062008a930081020e00a80ab0106326c042c0f91aed020e651806b194e036c633853701ba32545e48629018a02bc62788ab0dce1b8c70684330fca059c64f861b193a2b7c2d28caa80d7005431480c50196319c092809b193a2f243f286a70d5a0fd4374806b18b6020c19b80851852032c633806b18b6055461f8047002a026c64e81350c522f243f286a70e36328c05384c31dae32841a1898480d7026c64e862901962f243f286a70e3601ac00a8ca3015603f40a58f0b06b5021604d8c9d0c52032c5e487e50d4e1c6c0358c67002a328c05581570276316c65080fd0296130c76b406b80d6316c0a9809b193a00540658c67024a18a40628bc90fca1a9c35683f50dd2020e0d4852f1ae6326c2618c2d027203b4627406b82a6026c64e80150196319c092863f0c6a19043148ca3018a02b45e480530fca2b647068c2901ba04d40418085192a0bf47328c9319421094035409b81362f22092c183193630b4627409b8196319c65180af0156014c0968c4f0306026c652853b0466327c19d8d6d077a059c35386ad0d5e1ba43a18f0d04da3284092813b82be04ea136cca3018a01b421286c70d5508ce24a879481c32de462d409b802a032c6338efd193e038406e8c9500a604b462781831946109c062809b1c1a01ac649826d1935026e00a8629018a018c44c8037013504b600a80ab01f20a7c09640cb8466327405380af015a2d2464a80ab156230a45e48ca301960fbc1fb8e951941032e3148c150d5237f400a80ad18da032c112822b18fa324c0e482a1043508ce05380af015a2d2464a80ab156230a45e480150c6a19043148ca3018a2d04200840518b62b64636815d044a08cc61f8c7d01e601345f68a9b065a15c47464405815602b40578ab11852328c20080a7169232545e48629034e31b21adc4c306b5069e00a863f0c6a190405682250456069a1adced71941069e17e8c9282cf2f243148c15024b0494614409b856a30fa02ac53b15fa073a00ac0551852328c06e8c95013600547b18c9a80ab059c05380af002a02b402a8c67169232545e486290df631b20d1c4251941059e1f7801519460fdc65084011d2a327202acbc9006a015465280150c52328c29d81cf0d521ab43578dfd0dd21d0c5ef8c5b02ce32740d183ef07ee069a0d1c629194603140558eb500fa114461f84250d01059e5e48055194a00d431481cf0d5e1d0c3548dfd194614ec00a80ab080201043f38eb50d7d04ee2c88c3e810f2b0462d4055810e015464f8015015e03846d28c6681c330a45e480351946109c24f8629018a068c12b80e10d6a1b7c37387350e7e09dc0b38c9d027611445ef83ef07ee09be62d81a79e2a328209dcca3018a2cfc29785391ae6130c13783f7080a32842698c5b02ae06040d38f6f027509be06280ab1d6a01f460e86be82cf3054354871f0d4e378401a840115b22bd455f8eb51bd605940b385ed168d021e02a8629018a03745e48135193a012c137889900c600dc6548c3f0782120c4578087141109be3538de1002a015409a8c9d01ba32545e48ca3193e2d0430d8cab19520f0464d8ab70b2a1674585847b16de328209ac0dd192a2f246518c9f084e031405780ad160e165430d86111955049606e896a80ab2d04057801519520efc5de8aae802b328c0578b41194e005429b853318ce329406f8bc9192a015464f8967077e1fa41cf8fad1acd015605580ad015e328c653853718ce2ac46148bc901be32542998ca500aa328409283ef0802327419e89671132161c1e08cc2824b02ac05680af194614dc6338ab11852037c64a8125044a08cc1158c7d192609bc04d4125815602b40578ca30a6e319c5588c29179200d402980df192a14cc65284290c5203143c486b51bce259c44c827d026a145455f8391193a16542c383c10b990156651853718ce037c64a80ab015a02bc5588c29179210a4314833307ee0a0c61c86b50d62379c38d8de50a1e0f5a00acca700aa327c00a812518510a766928c4e824b2f240928ca3085218a406282570e7e11441f783f70802328464e833d1a05095e3148e0d182904966558125192a037c02c860918ce019c6518629001a1a9c27541258c36328a00ac055193e329c65180dd192a0a7400a809b8c3632aa00acca10666036c63380dd192a2f2402c8ca3194e) (ReplayFast.packedGroup 6 0x6a437587430dce38340388f2f18fa01f414a896b077a2a8203ec3ef081e068c228407186760154614817318ce05c462d8181000214bc0a98ca301ae06a4374804700de0e8c07c83b719523294241854518761ed40438e1f014a00ca02ac00102a614bc02a8c9d179203cc633811b18b601c4651807d074631fc1db833b194a27742cd407d818e305403e86ad194e1ba468a412b9926134464a411b81e601dc00085031e7d03e628185570aa63bf463f40f380aa32740a9800102da06b462d829d1792031c0298067194632a407980db084e109464f8ca1077a1bba079cca31792031c35886a7173e305465083a30dde31fa06dc18716620fd43558723026e095416082ed062e326a02ac1531792004e56c8ca2800b30540638ad68003328c12b8ca5000214ec6338d25189e328c12b8ca5000214ec63380f9194e03cc1d1811b193e12545e4821b135a130c6b58bc718b6134c6508acb01b60fbc095400180aa327465180f3000a34946278001084e109464f8ca1077a01d4035896a800303e4653800504ae32940008495193e10fc43c4001800a005408d8c9f0002061c00941b387ee30a208dc055193a09e4079401398b605b40db400184ae329465180f30746000400986a7105e2f22009cde116620e340098120800b328c63380f9194e015464e804f01e60e8c5e480050366046c61441b381ae00540378fa715060fbc2078ca1084a114439f873d1c1a2b0c0e78f2f000e31f41ec82411c5a284c64d40059792328c63380f9194e015464e8257194a03cc1d1815300fa30a40b88c5b03022a940028869189d01f606b8035182a1aa43568dfd0dd201f45cf8bdf07de09ba002c153179203e46538257194a328c07983a302e2316c0c08aa50dce1b943748e0d1bd2073c0028139098635c464f81a7135903e602a8c9d04ae329465180f3074614cc21480f902a62f2406981b318ce376413d86e70dd612447068743193e30547978451077a30a463e83ef052a25aa0d9c1b3053909ee6ec86e9135a088e13c8c9e8367095c65284930366328a07ccca304ae32942998055193a013c07c8d51044509e61de8ca88447313c2498886823703e449f878f101d000e0c280d70e7e1d040018e0d0dd230547978be3185209ec63e8df51929015612b8ca51946015465385330852046c6338bc91ef22c6c35781530e8609b43d5411b80aa329c12b8ca51946046c6278493036714cc443411b802a063c08d4055802a015463381931946046e5e48223036501561a7825701e60154627819d078610fc29540559792060c6518257194a14ec06b80f30746005401d8f7900aa1ab435786e90e8622ac0a9826d0f5610ac1448cab02363252136c01507de10045418c2884af03e425e4233812a3272111c15302e62b64614413b85263252096c5350eae073a079c0f301f227f465240f381f212ea043c0f501e60cec5a0808681933774027812d0f61029635b80cf00a601a41f7801518fa2ee40648207002e30a464a8cab16de0a3c2188255014904b619d898512560ae207ccca3025a329407c8223027621820e9c493046504ee0e98c9f02760cec651812d194a03e429982339556329a09dcbc9194604b465280f903a6327c64e8b77027608ae7bc86af0e861f9c0b34223876e2f2210dc9ad046635ac6338bc7031a316a0e9c12d194a328c1d580f9034e217207cc12d194a328c65480f9193a2ddc10d8c9f034e074a10dcbc91ef21abc3a1813b0fce328475685270b4a0fbc655842b0f55074e09680f916ee32741d18ca5194611ac0e98c9f17923de43568755027612d20e9c0f9025a0e241e140f999520e8c0968ca5194611ac1b4835f077a2f2464f80ed18522af4633853b034e221a076cc150d5a1abc374874301da124424a8ca7189e3494633853b17be2b1462d83f710fe3282076cc150d5a1d543538b3101f212d4650853b0a66319c6538d2510fe03b462741a7892212546538ae9189d04ee29d853318ce329c0c9843f0a4904b6651846b0906327409d812d07de2f241d9803b1ef21aa438f8deb0196327a09dcca3034e0fbc09d41a79946120c64e83b308d62f2401d8f790d521c7c6f58359193e0cc40b3c6ef194104ee2418c9d002a04ea096c12d09063274651801510d604ee2008c29022a2a0a096c483193a328c23581310746032c64f832f02762f2401d812d1ef104ee2418c9d0196327c1d1801507fa10041f883ff18522af45418c6702a605c462d8bc90302035c59f803b1ef2368c35386ad07ea1ba40d48537194e2ba46278497026e3c741838d42826b3de41f88331025904c62268ca2825b248c354412b957a30a207cc3af01b503b65e38c5a81b704c460a40cb877e32a2053cd67195102561e08ca8810f359c1ce4083831e3664095407f9e12313a035c42b085232ac5df8ca6802b020c6148bc901ba32540358ca700fe319c65180c5010a324c00a8241113102160c285370852307c3748ec4802b005405681d304360be464d408380d6329c03f8c67194614dc2148629018a0214228873d1bfa020c03e80351791020e04a8c3f00fe319c04180ab02a6055c0434085994610040428c9c812b328c0358ca700fe319c29b84290c52031401e815f008232740428a9300f902160418ca3015e0fbc1fb8e6d194101fe0358ca7002a02bc05580ad1562)) (q (ReplayFast.packedGroup 6 0x3b464f83af0876031c0008c3f194600140a9816902d62c3c6a980e1189d03b61e58077194e064c00a8bc900ea00040768c5b09a600140a98703029603f402d40ed8686000461f815d01e603b2070c52f01c2329c2698f0b005e1bc2070c495084e10cc39d875308a216e425b40779792031c009403d887e0d0c1e84013994a328403a8001187e2f2401b8053002a328c1db85330852018c35386ad0d5e378459887550e8638842288c4f07de01dc01e8c9d08de304c25a8c9f0a4e130c5b480130186095428d80070fea1aaa03bcde1194210e421e8c9f195612443018434807b3294651853317920edc2148001187e00dc03186af0e8611441f786a71662388462786ad0eaa01d402980151cda130c5b48013018609543d78c5b01ee00f41be8ff50dde34a464f800f092212da01ecbc9194a328c1db8001187e00dc03186a71bc210a413c8c9f092236541c8833504e1004e0008c3f031e06540708c66800b000461f811b1946000461f803d00263294002807717921b2c60a4077875603cc64f4005802632946518001187e00f465083f717920edc0024013994603340008c3f007a2f240098ca11b8e2e7a009cbc90026328c0668001187e00f403b8109193e1b2c1d6411b81ca039c1b240ed80ea000461f803d182a00141f7852710fe130c0768c5a82130eec37740f9802a103c58a8075067a31146db40f387461bba076c001187e057407386a70d520fd46fe80ed0271004e5e48013193903b60008c3f02ba00540c48ca7193610ec5cd8b1902550326048801f07cd021e24c8324800f001c651833b04f23ee46558d6d0182005430d813a810b000461f819d032606646278c6718b605544554007800e32742978ca3179201ac650807181961bba035cf79029a1f9a003c001187e001c62780e5193a328c02acca517923de435487e10211001e003818f193a328c2978b4117923de411586af07921d0c3f38ca11d5a16a42cf89c4800f32746518ca50762000461f846f0086154421f819d000e140c0bb852d0986134c7398ca0800f319c64e8ca5000230fc2378001187e39dc405815518b500060008055010a001c64e8087193e01c462780ef194609b40648bc900d6263461440c996ee34942a8819d1b5101c66518bc90192021c64f8007193a2d04038842b0b6a32aa064c007193a021465280c9076a2f22064c0ed18b603cc5e48c67000e32740428055000214bc00a80c90d5a1ba45ef8c2900de011c7d38a8302320d8c36e86f681e7001c64e8055000200545a080f9194e1524651826d179201ac0798c2881f303b462d8085194a1d446b586ad1792001c64e8f79194503ce7d38d37150503b6003808500aa03b40c68af916ee0352076c0ed194e062c0428ca50926001c64e8c67179200ec064812d0d4e2cc409182c103d903b6003808500aa000457f8edb170e035608c804d1ac9032601d81ce810f328c0038c9d084e01c45e440079946001c64f8085194a015400a83ab010e1cfc70680d519421d242078a82810f001c64f808701e6021465283ab084e013c02a80010a5e2f2406980c901da11446148ca107de305461d83850d5a0f1c37487550b0e0ca425b8491092a329c627887f1a4a316c5ef8c6681e7015466940ed800214bc06980c90366114206ac085194a0eac6f381a71bc9021e0428055002a021c017833d06c6328458a8c2907ee01ac5e4408788d6327c0428ca50756015400a8bc901a6021c39f8e0d195230547978c2918fa2a0c2c383690ba5021e0698085194a0eac21380010a5e03242288c2907de03b2003cbc91946001c6148087067601ac1fb8ca108722a8c654406b810a32941db8c150d5e1d0c35686e90d5237f40638055000214bc2288429085610946538cab19423c2c03a856f18b632545ef806b18cd001e0428ca500aa00547d38a83081e0fbc6518ca1084a2f2406983b701921cfc39e8e0d15863cbc0318c7d000e37d412083d912d6005c2ea40878676021465280e301de03c46278c5b030e021c614827903a6048436c87431792032602a8ca3002a2a0c0428ca5000214bc06983b700f9021e19d827901de313c0788c5b030e038c0428ca503a604846b586ad179230541db8ca2810b00040798085010e032464e804f09060cec3d88c3b0a0217d45fa40c99946021c0798bc900e210940b34087819603ca042cca30002005402a8a830a023e9c07980850972120c60240858002005402a8a830a023e9c5e48b41010a32740388429194e15146a74085810a015402380f306760eec0648229010e2aea042c001002a015454185011f4e2f245a08df50482046c1248c951926329c2a680d51946021463340f380022f242978c9f01e6328c63f842701a601c464e848301f20fbc09784510b2a1cfc7068ca91e5e2f5c63e411b8a86151412440f980e232740698055000214bc00a8b15187630a419e8c1519421abc1fb817e81e7327c6518bc9084e08cc038c055000214bc1368f79029a1eaa02ac0010a5e054c02a8c2902e605c46338c5b030201c464e8ca301ae06a4052c6e71c1a3de45e4407180aa30a40b98c6702e2316c0c0806902a600042978ca301ae06a437386eb1c1a1d0c0388c9f00b2109c5058bc918fe3cbc03e827d18fa0a5464a407197920154614817318ce05c462d8181000214bc0a98ca301ae) (ReplayFast.packedGroup 6 0x30fc01b80031942327c199842d1946034c03186a71bc21c6c7818c1d07b217fc2618b2319550036627800d1945004e394872d1ad61abc04b8a56801b0fbc0018ca1000a319c00a83f707e230a464e804b17e236dc5f7815318b600340698bc8801b061c0008c3f01ca327c0028c670006328400686d3162637a440e813904aa131c65381931562110c655825b04be325411e8c92801b000461f80e50006328464f842d00b20014633806d1d72329c0c98bc918fe00dc03180db0d4d00163938005194614dc06b8003194210bc0c2806d000230fc009800d1bda395c50586e3162637cc0a9815502c605840d58c5b00ca00f464e8ca3167e0cec00b8c4f007232ac30d86191a91005e00a8043185200f464e804b011e089403780f71e622c0c019830305da0bec0de820f1925004e01e8c9d0026005c627805500ca3aac655825b00a63252032cc7f1c1a328c06b8001187e276c5e44055808630a401e8c9d009601bc0028ca30a6e035c0c2850d0006000461f80150dce06a40d5815302aa09fc047841518b6325411e824501ee3cc41268e7b09ad005e12a8015002e04ea01cc001187e039401e8c9d002600e4002405384aa010c614801504be3afc64940179946186c00b8caa80733ae47558c9e802f000461f80e5007a32740028ca30a6e035c0c2827f195206ac00b86e7193e2c4c75c4013800a328c29b80031942004c01c8c9c8027088c1d1804318520014651853701ae06140018ca1002a0ccc01e8c9d012a32942488d950e52379c374873f00262a9201ec003194200146518537007100160028c9a8027054c03e8b14800b00146528ca7000632840008c3f002a328c02180d70a7630a40378a1319562f2401b806b076e073c64e86a70d5e186c02586f30e86325403e80931ade0a541128c9318fa07040c84005994e001463f8001187e329c5e48037019e018c3538005193e010c6148013189e060c03280528027329c01e80431852012c037801310ba001464f8003194210b41998001187e2f2401b80cf00c61a9c6f0838f0cb6016424f806d002a2cfc5a0819d00a606040928c5b193603dc5ba8a1305b632ac1a08597006606f434680e901d618b422e405380de000c650842d066637841c7805900da005435582550186110c03f40438002038461f403d800632840028c9f085a0ccc64e803d0086014c1c7805900da328c06b80550842395a02ac59504aa181430a8caa80a7000c6508005193e10b43928de70e7e010c2978ca301ae0fc422840438006328465180079586001a009c0950026025401ecc9d000632842978ca3007301ac5e44013993a000c6508ca317923de4353871b000f216c76b40058196000477e843f1ada0d140028321000d0016098843f1ada000453a80070975000e0008c3f0072319c00180e11851000e01c8c67000a329c0c28ca3000a004c0a98071194600e46338005194e14dc21480d707de014c2288003179100160028c9f0072319c0008c3f0dde3f4c1d18c5b17922de4261803c802700e463380d7194e015429b81a8800b00e46338ca3000230fc0028c9d0026316c03480e703020554021808500ee01d400a8255018601960cf8c9a8087109c02c80d700860192009c08500e2104c2088013168219fc2a28528810b01c46518005193a0e94213803918ce035c1f78001187e329c02a81850a6e06a422881550e7e316c6f38087157d01de0388ca3000a32741d284270072319c06b83ef000230fc21d83e1194e01540c28537035211440a981550e76316c2198f31189d01c601c8c67000a327465180d700e2108c21c843d193e32ac5e48603160d01c60388ca30072319c0008c3f00a601dc64f85271cca130c62d8b79179101de5e48ca300a601c401c8c67000230fc03b852f0a521ea462d40779946001464e8f790d5a1ba4213805900e200e463380d700ea000461f8015010a030c12a807704d2316a03bc0690302055445b40718072319c65180d7002a329c0c2853700aa03240d44055800a029464e4053800a32741d183a50dde327a01cc013194600e40388c9e8073001464e8bc91ef21a9c6f08e0d01a6014c009803900ee313c02a818f18b601a40488189194e10ec6d24091884e01d400a8ded04aa030c21e807f8c0a32aa03bc4270026002c0028c9d17923de43538b311c1a034c02980151d72329c2a385290b56316c12a8069030e37b2005c001187e038c072807e800b004c0008c3f01f230a40848c9f19460014066815f02ba319c62d8bc918fe002c3538055189e10cc0508ca680ab03dc784401380aa004c6534055800201dc6148091081e327461f80ed18b6039c651800100aa30fa048c091003e3fea048c0f3193a133c21d8001187e03b462d80e700ee30a46528015168202440a981070d920fd407e8c6702ea0fa438a834b098604e40c38c4f19362ad409340fd800230fc65280ed18b6039c0c087e3194503ce03b80f9185103b60008013194e134c0cc80ed02a629f46e740ed9946329403b8c290026329c21d84d31cde32740008c3f01da313c07281070d9237846f78fd3193d03b60098ca70332134c21d8075002a03dc3178ad5062602a2009c3cb19462f2406980128193054c0644077800230fc03b8c6701c3057c0024077800230fc03b8c5b02ba001203bc3cb00ee329c2698bc9194a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea043c2a11eda174401ec40d097e33ba01ac0350542066c16f403585ae0b742424021858235940e382a1134619a462584dd0cba2e64171840d097e00f417d8c5d18e22f94628852f0731004608a82a104d6000c625400780060a8462083050d3200840c68115000e103425f87df197d001e0a98b2b1aca000c17681e5049e174c1be8cbb19822f9c6198c7519be134401a83510d6a1ae44b581ed1626004416b82c1023e314a001c2a1051a398c0018a7d1aca091411d81e5060a099c2e98be7186633b400380871582054c73a837d15b2337a043cd6514fa01344d181dd01e2051433980d50c1a1f146788b371429001e53e82a1060a03c46b281dd009a25bc06a81c50d31000e14682131cc60a844d182eb010e02b406f80dd000e0bfc18282cb0592375404982b7048e000c7688095159e00bc7a68b6d083a141418f409583c6077415b82a1134619a42338eb71a6220a41524003851a08944d182a11cc6084c175808701ba001c6ea85d301be0bfc16482c101260adc32a81e303ba0b2c18280ad04ee1134584809519ee000c019814b013619cc3e140038caa00bc41483e50c26000c6828097175a30dc21b4097843e21ca001cc4d187a31ec62c800307d902564d186691df60272049c28d13460a84731821305d6021c06e80071baa174c17f82c705960c140568b5d04a203c430980931666045c2d38f1f17b9024e10989a30542398c1758087015a0a3406e8613000e09442fc830516ba03c46ea85d305fe0b1c165837d11fa3414194868301423c7c57b809b0735001e175828d0542268c334823f0476085c5ae8007060203c404985d31d2e1744780804f10621b4408c4093851a08fc11d8b5d0542001c18080f10426268c73182eb010e085c06e8093012a025c1be80a313620ca41a88cf28147268c146823f04762d741508007060203c4049821305d6398c04380dd042e025404b837d015a184c334801f19a6366c1f4809b01420b3c26e83470699028647e8a150cba3c7a04dc01f097e2a7a04bc28d0426268c1508e63010e037411f823b042e2d740788093012a02b43098b3319d63a2456083291ebe1f144618bcf10cd02565ae89a3012a141472c8cf4812b025400f896f19a502565e88b6c8127137c46d8f1b03cd001e10989a30542398c1758087015a0a34309823b047e0b2c16380930426001c04a85bd190a16fa04ac2771802230c61784591159001e0078e99000d024e15086690ba63a5c2bf85d104c6190a043c31311b102163018fbc808303340204071897201c444f849f00460214043809510ea17ac6e087690ee61ffc6cb8093045e228a04ac087004612e41b48093822a1f6c291408780e2021c4544091861a215a043c085004612e4038889f111e021c1e58b39112e01ac22d84e30a820da402f882d108e0c2404887870eca1d8417b84c90bea228a048c2e7114e3e044518d0511c1021e03885e1010a008c25c889f111e341432b8a711c923dfc3c087bf112e229c2ae8dcb1dee228c5a98dc50fdd0216038888f0972144c44f402380e2223c25c889f0a2601c424f84b9102e008c451889f0bd2191c5ce8856804712e4038889f111e021444b850f06de087440b849f0a16148c41685ed06220a0c011875b0e72021c71a8b7115b605543fb86bd1641008e4478657113e225c28787690f7e370401188751f02230a043c50f0eb61ce471a8b711f421fdc35e8ad102ae2c82042c0710972227c44780850ece34b453888a8810b0dbc3ed80710972227c447849f010a3e2c3ee81e1021e00cc2898dc113e221d2042c0710972127c10e889f16ae3e0c29e408387de0fca03ec3690a0a12e46cb81150672260c0fc8ecb1b3e3aec53c8d4680e312e4038889d093e221c751879b1a5a19445bf4071893e01c4792888c80e3127c326865f0f3634b403e84b914e23cb403886671bb6117c43988a503da07e4519807f981a3a22038c49f0c9a197c3cd8d2d17261824538879d0eb607b41608071112901f625c849f089613b42f5864d0cbe3e4c6bf879d0f461e9428689330a261cc4350876d16721f3c3e68cb3093a0f2c191840b02ca251a03bc2891edd01c62548d811c6a143c22d8445089e11244f7406d90be21941ea885880d71cbc45440699856080c5da406584161c12031c02d1419016628485f90145015678283750cc60432029c2a713ae39e2025cfc300e5010e55685990d361caa01ec2b713fa040c66e885d007a280c5c48a10807b217404c8ea30f3a1e6c3a38d2d0e1238ac43d40398c02195c7414037861a283a00bc5e10bda25e200acd6514fa24ac0788f9a8027277c735400d99aa300c1038c908017003c003c8c3180100166d782e88007342461e83fb1a2d0006002800d000209e464e4001800e329400283a3000230fc5e480370006328423781351945001e00280cb0019001665180031942001464e8bc91ef201ac35386a90a5e1c6c0038ed70a22329a002c00d067635b47dc8229000a319c5a0800b0026026c70a828b014d004e006843f194e2f2465180d31956108c0008003194201b4627818b0026325412d871119360b0453e89bc802700540ad400d800a319c0068001010500366278c9f000632840008c3f179200dc0068c7f00263792006cbc9001a313c64f8499092a329c6528c7f000a319c2a381930002) (ReplayFast.packedGroup 6 0x372c35080b910fa178c41c81f31c9502e61ef81cd1e92392a04ac49f08be2ddc5be8bcd069e029c234888880cf08b47778b7d014d01162388067093e39340224067812a03dc03384e70172127c022887310d6194407a8bb0812b02e424f804501ea127c0748045017203dc34380a7095607b43e5809506c615c43358e5111162d1432e8e0881ef02e424f80e9008a03dc3438df9079903de05c849f008a37e403384e710e103d61a78d8680cf03d424f80450c9a19843ce87730f3602e42708645112a019c74d8297166903d605c80450df2224a05cc16f09ce02e407a84e1093e21f420680eb8bea0dac07540f5845a03d4236846881eb03d4748816e81eb011402c80f50462255207ac6510cc21e743cd87731a5a3674467895681e7295427488fa81db08dc44a40c38bf23e12022c237008a22542748814808b127c02280c309462ddc07680f3095629dc482837509ea28b2079c86311ca0dd47b340ed83da127c02280c309462ddc1a78b69009e117c12586670cd636b43ce87730aea15f42ac81d906520d8c4ef85c28187011424f80c30c9a2ec41a78b770ef9030e02280c3014a12c2061c49f16ee0a1c27a829906ea0f32022c49f018619440228b7716fa0d3c1b78a35176229ba022c0c3008a129411b8a5f11ea3e046ac8a62808b030c1168dad0f461a843ce8dcb0ee6194425283a3098619ac5d88e9b008a180410c40c3893e030c11b890509e6293a075cf810fa5030e3338ddb16d2117c5bb8b7d0186013c1a7835f06de0ca40a3803317da072c3258a290cd607b45d882651ca229ea074c0eb01d203ac24f84a701322ddc1a7845f16d2376c3338b7d06be0dbc0618ee50652051c4878bed0c962ec2075c099093e39344ea809901d6127c04c889109ce1acc43740eb893e13b427184b3095221744358b7d152d03a6499857b0c022a12073c0e70bae102454240e78c8a19943ce80e7120203a41888f930bce0bc2074c96512d9039e1bc85130a221a3c7548a6a81cb0a2442840e185060a2449d404384c2010a06fc1e505710376400881b034a209a06dcdfb11c5035e18685f10dfe38e465840d59f8633e2069c6470f6d034614d82010519033e03886ec819b13fc1b884868197033442180cb0f3634b43d186a10f3a372c3b9883f108e1f24422855d0c023f3474d8b251f0e2f6c28c851b044e070436240cd908e033442280cb0f461a8430084ca819b214c40c40cb9b5a211a064c5ef0ee613c41ab84f90d99031e03884c08187117c6d08148815b077412940a7814e2192032c5e700c9029e4338849014b0a2410f40a39b2e3dac6c381150562096201bc659006d0286013837e813703345cf4097867e21b204ac5070225024e2788476810f1394571407b8ada207a036c02908a9019e2f18694809b17841b940358cce2622010cf230509004632681ef0cc100363af8c2080130da46ff84b90c1e19ec22f8fa7170a34ea001c2a1000e0aec1758b5d134619a42e985d10b0e16140f281e1172a29746c1800716ba174c0f0894313460a8415d82eb0cd217445ca88cd0b02103425f85870b0a29740f2800305420aec334865d16ba40243cc813301fe2fa462383a700da29ca003c0030542001c00481151b3600446b28701058e0032008c007001205141508d9b022204544d18669056e1e640ee8475188a119c01a82b3010d002600380030012006c0f8804f009a011c008807b12a60ca41a885d315390046004801b000e07c406a82eb009a000c1508402801b12fc68e4009801200340f6882d10ae22a4262883c801b001c67f800900c6003415b80030542268c3348b050ba2004401884dd12d50046003800900c6268c67f800d056e000c4958cb4801b0a844d18669002227fc5204009800e33fc0068d6505d600447af80088023359400882ea801300346b282eb000e33fc00182a10cd20c0c1638009172a370a006c225000e33fc26180030542268c17682b703ca07742e98be7001a306410a8c3300423a240198bd1127e252c0718c5f18a6061c09e86e10d6e32243c440218ba6001c00189a3005e008433981fb12d5003615b82a1134619a4595830501e200cc159896a800f0a84003806705d6197400685d3012619a45ca80f50aca26ec0498007056e00342e9800f00ce19a417582a10cba000c6378653127a0fac20684bf00d6333a049c007056e00342e9800f00ce19a417582a1172a19746898bfd090211f423f848f1e8e19e40d8400d80ce001c15b82eb00060a844d1866901b207d40068b330f2100360338003000e0adc06c82a105d60b1c17f870b19320894180865d055e19a403d8bb3001a054c0b8840d097e024c412400d95820ca40d08d050019024e25f8bf280f717e46a2898d04a5019e00382eb056e004600182a10ba21eec06c400980060e2a003c0090022359400381c7054200840f2874c80430a841358003192d002601a8003054200247b68bd2801300446b28007038e013400182a1134619a426e85950cba2d441718e89032e00241728f130aca16c460c8ab919e233045f38c3318a6337c67283a918be096c0688067065e061c68740119aca001c0e3804d00060a844d1866905da054c08a810b1316004401a8021031a05cc180808709ba0b644e38347081a12fc6738ce318ba30c465f8be518a210b40c38137018e)) (q (ReplayFast.packedGroup 6 0x3c0477c89a300e61f2c06a402b800e161c013c4bf0f09006e14f801b0cba3db41718fc3057207d432e83dd053e017401380950079009e14f8f0100f9006e2e88b37000f00ac0168037000e0cec44d8ee3053e2fa40288052800f0cec003889b1dc60a7c013801b1e1e08a47dc80c1015e385c17485b307260c541c1840d097e32641ed8b96806f00ac003833b1dc60a7c01b805901f63c3c3218e1702a100de31b85590c7a00ac016800706760d3c14f8f0f045239dc02c80c11c2e167c04f8565037e006c077831f1df61d7424f84c10426348c2fc824f0d2e152c0ec800d0cca1e743b98579119200dc6178f92806f2f045db8163102100b6015802d006e016678780bf025100de787800706763b8c14f8e1705d207d41ce40078cd20cec771829f000e00dc02c80bd1f36018c07f80f10282190c4ac858308f100de0018f0f08820cec148839c800f0cec032833b134619a4771829f006e2cac1828f8f062610e400382bb12b21e5c03682c703b2014404e831f070203fc0a0875d0a0a17e43218aed00b6127c20e85591ace39740068c2f17822edc6af8811114203940b0816303ad00de19d8ee3042e0164003801b067625643cb8c19006e0c7c1c0850517e901664d18669053e00cc5cc8053809e3b32015c059006200bc14f802b068a007c035815113fe0e7c06081fb017e02a4057805317e612fc26084ff0faa0adc14980d880a7016414f806b02a2014c1a3406b80b20a7c03583dd068e014c5a5406b853e0b2c44d834680b3019405b800300d63f0c05b83130882024402c82c71dc60e7425f84c11f760a447448624816f01ac70b8d6c8123024405f8d6c81232fcc0358d6d0182000c18e406b9dc60a7c6b6839d02a202fc0358bf30b5a167c6ab406b9ada02fc0a88ee3097e130403589c515e21892035c39d1dc60a7c17485ad17d501960578d6c80b30e745a583dd1dc60a7c6b3859f0b5a0aac4a28af31ed9014e2d485d080730474466403784863b7a006c8a9001a2c7442b82890072223a006c037114622a4682855d00a621d46c4886700b2220c038888f001a2ddc32b834f06ed01660298875006e019440b84f51152228c2f486471f3a1dbc54c885680a700dc45188a91a0a05f441685e90c8e01642fc88170eee014c399830f10ad014e01b88a31a0a17a4337860b10ad00de1508d0510ae014c175883d01be00dc4164053854202444548d0510ae0a243c588a700a621d43348b950cba01ac416830d016e220c32484f10f5902de22f800c80d71594150866901be2d7c0f28bd5164e320a029c85700a602dc186882c80a7215c05b882d051222a4262883d019e01ac0298883112e192427288ea819f341442b80b7105a205c06788830e0e077c0388006819f192427989b6816f024414481e5039a34145ab8817110638fc77840918bc222a203bc071055901ae454806b1146019443a8059016e20b411a80ca80d704544bf8d0103d237e417a82b105d6161c23d893d051a0c6c5ca877480cb0fbc68288a90fba228c2ae8d8910ce01ac441807700c901ae68288a909e201ac1ab83870f06225c1048b6480ef365c7b582b1019d01ae0748d0511521924048887500d601dc4518357163a253a03bc1e500ed024606580911146073441683090f5902465d58059105901de065897f11061924278807710ad01ae2788649019620b43f7828306123bd440185db0d423fca006c88f115221d444b806b19a20032032c8a3105a21d40328569102d019641680911152076c43a85ef0c8e18ec1758857053e019406d80cb0ce217742fd40cf823a2ccc0ee80ce81b70c34140874481af0d3c06d408396ca1a0c10b846703f901f6013802f0dee260a01ac8a7046e2292011c0d70be20894011808301ee36b43ce877301f2141c2b88115053e09744ac803503b2260c0bd857d01120d3c6c3807d1c2503e607b8dad0f3a1dcc06b80830a0e008c2f882250ae2045414f825d12b200d432740f78106035c11282eb0c75020e3268023010603dc69e88dc81ef36b43d387190c9a020c7428d3d1195008e06b8083044a15c41398dad0f3a019c179880901ee07cc01187171509008e0fc800700462df207bc71711b9035e041822501ae0c3418480f704e62104082899281ef235c7bd88d081af02642f88e028107076c18885f106c213bc6d6879d0f4e1dcc38c8e9b13ce035c3eb40678106076403385ef01ee03e4188858e81f303dc04181d900ce03e446b830d050236b4203879c81f3020c0ec85ef1e5207b4276862706c2331418689391b5a19744fa86a511a903de04181d900ce07b42f78f2901ee22e445e864d1b5a13b4313865d1be21e94662876d13ea037434788230a7d03de2f7808303b213d41b0830f1035019e1f78a81121e019c45d8937101a20ac1f7864506561c4c1e9873880cf17cc1f7890f00cd03d616285ca81732cb405c803281d7173c18d40e98a42291c0e68fae817307240e38f5b1af1024e3bc862b012502562c38bae808b08dc0228e331d39011611b804480cf2a047014045808a127c1168eef16ee029c1b788a11b5a1e743b98e4d16ee2da40278ddb06be0844078803306de0d3c19481dd12fa2fea022c49f00ce025427d849f081a0114075887c808b02e402285e31b5a380c3d18465106902e632680451b5a0f7c3ce87a30ee6) (ReplayFast.packedGroup 6 0x11d454382150106147c0d7869d0625006e08a8d870586111c40384891f66383a005c647197100260ee8d40800f372c3b9855d009a34aa002c7ff0055000e00181ed0012001c0024009801219e42fc860e801314141b48bc31bfe190425c8363000e000c30e8008800f045403b40058016148c00184ad05d632340da8c72800700142fc8369000601ac07a83c4800700142fc8a05011614141b48bc30d263a4c7c0801b0006364c0038d750785001e291810f053e016423e89ff1c460f7436d820d0d86009415b81b5095a264400386d50d9e36b42b98159004e1e7200dc0050bf214141b48bc30cce1f6c22f8cfd00fd0016002800b80e22df2002c0650a0a0014005876b07a202bc00d80490ffe023a00dc5f50cc60da428287f91d6604342a7400586d200146ba807107850016032804706d2141420b801b0cea19e4037806d00e601e431e865d00ce1414146807b036a00e403e801d03ea023c00280ab09b6281a03ec06f0fda33aa002c63d0cba0da428286a3000a0ab203dc3691b0e02246cb83390d4501e61b4806f00fe3b2a039c3690b9601c41e4406580e20d8a023c065008e0da42828073140a002c20c86750b9610f44e383d080e7155408a8fa680cb019c1b4850500c9011e03383690a0a011c032c48d0c6618e4320874b003625640d085550092136c0dc8631011d011e1b483c9078a11f46ba83190036170403780470b6a2c143064005808e023c5d38065000901b63208973008e3b2a035c3690a0a2872033c68700110196578812908c61232030cf8915350176081880480b7010411c405981da0032001c0030bf22dac32e829f097203342298da106d207d431c81330d25002600487f080a7172c4694051916623b2027c0671f89012e0e38328808b02342fc806101762c4470b821314d100f627e85f9011a0f8c1ae841e8077011409f402d80021742015c00303d900a630087c10d09009e274873880370da420c400786f22402000c5650cba001c00780031b8a171c0008d35008a19d414f8d130fa20adc77080b1016a3f0c3f980e70a5a33ea003c0070aca19740078003053e078434885c7097a128406a8d0b0a4624cc68f4007800e159432e80030b8e00041638a370b79001e00185c70636214c0078027000600047c0869103c20a7c2b2865d1b5a1e6c696879d0c8a001c00d84f71a162fdc154814f0a1a1ce47e68a3480370a7c4198e030036053a013c0031f023ea2003c29f172a000c00082b71f021a440f085650cba140c4d38aeb01fe24ac68589bb068a001a00dd0091cd1004e204890c801717d459e40078b8e0f12000c00d000e00042b2800f0b8e01ec5b38ce5078a171c5f3858919da002c674843d1161002e21385c70746165478183330e4a1ca45618dfd1ad6002c1698cd680170dbc2e38b830aca19745ca800b182226ec03784c318660f5c61c80790135002e16080e301f603fc629871d18bd00062e380070bfa15942db8001008a33bc1dd858b17ce177c33287a30d42081430f40078aca171c7c083a30ae2197467885bd1d3e0e5c1ca8be719da10ac0228cef07763b6466f870b07ce00ec7748dd119d1000e053800b00260adc001800715ee174c74b800f0bee24f414689e48027000c0038af70ba609d414687df13c9002e001800713ed000e0098007053e002c32e801b0aca009c16482cd1cfa05442c38b950682003c00180291efa120461a81cd009626c40e881d48053006c00580070cba004c01382cd1d9e39f2013c5650cba0a7c1ee8b951b320a7c1a08481186a2b844ee85871f86335a00dc5d30016001c009829f0cba2f641a0801b0592289200dcce517ce0ebc677859b0575002e14f8027057a0a7c00585cd0636004c00d82d1000e2ebc014802b00a2173418d8a9b012e1e12013c00b0b9a001c0138ce517ce0ebc75385c8804f004c00585cd0636001c14f82d10682166c3c2400b8026174400d82cd004e0adc00540278ba2004c00d82cd0f2e0a34013858301b1009e2e8801b053e0af4009831b0eb20b440f0809d016204a200dc29f0576001c2e88ce517ce0ebc7538cee8027009c2e880270026006c003829f0cba00b44ac803d1eea07d42d0804f053e174c63189bf1a16054444289ba807b197416380030ba6385c2b28dbd0b8900b6146802d000e004c0138053053e2ccc32e803d06822ecc0078003009626c47cc82ef03a900f614f8639156600f47ba4053809e197414680530bb2321c08c800f0aca221449e80d080a7013c32e829f021e120401e82e91f862acc4ff403d8cba0a7c2d08ae70c8500e6646803781ba008c70c402780260a7c01b802709060af201bc0070f0900b676680138036004c32e8bd70596001c5124013805a004c5eb8037004f001c013403783c2160c028829f06ce00dc1748da701662334526403783c20a7c7e188cd0636190a016c01301d601445eb802d06722a6c04b877f051a01141dc402d853e03ac5d780290057077401c8aec8027014414f802b00262f6455c40138056001c009805103d6174c03d4013803600ac0148051056e0a7c0ee80131df6226c5cc4013853e00e40038013058e2a9c24f85d30b7e00342fe8d2e802729d4003829f1eea05440fb80130b422892014c051005232bc0f585f913c500ae00d8007053e160c0f0858703ca2d9c163802b02a2))) (q (q (ReplayFast.packedGroup 6 0x2c4ca804c80173b9c4268e03014a03ca000c007001e00440048007000200ac2e381e100320dec4ca800a8003004400480070056301c0f6864d00021ee400a8fa900370dec6f8401989722b1a00ac56711de3582008c853000d002e6d6879d00163cd40088289014a021448d400b909a16ec51e4009800e214c0038009001e07647d4800b03da00046d687a30d420a0c3118621081235843ce86ff0c9a291479587c70999002e00480071f5208dc0f680e1010a00044c040098056054c00381cd0016016400487fb1f020dac1e58d75002a145c1e1849f0f7a222c37e862112d1002600481ec802b36b43ce875b0af6021c2dd400b83da00ac003836b1f021fec75683c5000e00ac3fd807507c617d41b581bb003201244b98f810b0224ac005857b0a1a17946b080408017001c49581e10cce005415b875900c6050c0054015800e00544ee800b8ad6002a00cc00f000d004611b88dc801736b43cd8d2d00223e52003c237000e2282004c003005a0152003cdad0f3a1dcc004801d0652076474d879f000e006c22f805908c61184320800b0032191408e80b90616372200ec01f03b2007200fc00b1b5a001c00c879d0ee617bc06b857c803b006c6a58006803707b400585ef000e00242b88dad0f3a1dcc015829f003a0ca40ec8577171e15f42ac834f1bfe007c011865d0035008e0da88130b9631d200fc007001617bc6d6879d0ee600ac00e8009065207642be834f1bfe06d42bb855f0ac215645c783a3053e1e6c3a78d2d05820adc7b987db09163bac33b8059093e190c32e82cf1026222c2b18c6b1f7e010c24d401d8a0e365c7b98e7480370f74321400b80121632003c1ed0012001c2c68dad0f3a1d1c3b9809300ba00e2003c007001219346d6879f0052288a003c00b003600645668007004a0162003cdad0f461a843ce80070741006e00d8dad0f461a843ce884d060e001c4cf401b9b5a1e9c38c8e371099002e00485e91b5a1e743b986450652076474d800b11ea1ce2005cb91001217a46d6879d0ee60ca40ec85770ab22e3c74d879f003219140f181dd006a19745fb8059195a23ec18789d0801307b4004802b000615c400c801d003e36b43ce87731b960a7c1ae801b0f4e1c643cf85f90046140467e869300b235d41a4800b078a009c7af85ca804700640f68dad0f3a1dcc6e5829f0056000c004835d003615c400e8037003f0d7401780030bf214240468d1b007a21dc00f82b703fe19a40bd401f87ba271c029401d803e00c4001829f057a1c34669401b8bc6157474d81d9057a115c66940098012030c00c400983da006c0158003003236b43cd8d2d0f3a1dcc3cf801d0012008c01b803300b2002c6c88904801713a40058854806f36b43cf802b0006026400c868b1836016401b800b13ce0f3c426403792260f3c47d403389f60db40198b591ec1008e00c81ed1b5a1e743b9802b0036007400187a70e320c2c011866b004e3cd44404027861638dc46e40238f3a0c2c069401d87460a7c2fc83ef044a15c40a98509011a3114344801d0a5e3554474834f004601143338c1b15520f846938033056e02b43bd8df700ae398c78b8179018a3b5460685cb004e30bc2be4027918e01a401f80810d761d0c228842b1801008e0e180a10065007644d8530803700646d6879d0ee617e449281d91d361f6200cc0370036006408080ca803700dc011801b1b5a1e8c350879d0dfe1dcc0138153003a00ac1d1800307be3874011852f0be20a0c41d81db008e303a00dc037004614bc00d4037809600dc37a860101c100de10f893a803700dc0f6801b1b5a1e9c38c879d053e00ec42680c91095006e00c8571005637ec00d4037804e00da020c237117d009e00e802b009e000c25c832903b201040288dad0f3a1dcc322857d069e2ddc013805880a315c41e940418056013c0018571008217bc02840418c8a00746d6879f0f3a1dcc027802b00060ca40ec80190afa016c020404b9b5a1e9c38c803b803a38da01bc01d0ae2008c49a8037064d00662b8801d003225f470140198032017c04c80611b5a1e743b983290d823b9200cc03b009e00640258061800600aa025c45f09fe07b4334857106520764030865d1b5a1e743b9802b006a156c6ff4019809e15c401580191aba000c025405b869e0d4c65680a71de60162027c04f1b5a016c41084f3116a194471d88be80b70074110404f809e36b43d3871914622132027c01d0be236b43ce8f351b5a193471d8dad0f4e1c6451888dc809b1394701401d803a032c7e88fb0803b01340f68dad0f3a19bc00e8cc5053e1dcc02782bd02061e3442780a51f55013e0ec8e9b1f55013600e813f131e392a00ec66d0ae200ac001801d1b5a1e743b9804f018e028a00ec64d0056000c33685710972006400e866116ee39343ce834f1b660ca200cc02b0972000c06680191bf607ac194401d8056000c3368571003a19843ce877301460ca476f8d5d029d01061a78571148601041e9804d002200ac42687eb1bfe380c00d845f0ff901365218023129a24b448f8473064e14d474e4041948615c41e9804d125a01042978022809b0a2471b869f08da0fe2020c57107a60d5449686f5050636b40ed864d1c06181c5d2879d09e601043d940478c0e016a01cc5ef057d006e25c801a804b13f40a28b651a1a) (ReplayFast.packedGroup 2 0x3ea470180070b26001400380010006214c6d687a50eda164c02f84fd0836290c2578e1b00b1000e2708853005636b43ce86450006142427d805900160dec39c400b802e0f3c7734009800e214c000868b051a2b9c33f40018c9a0024008800100163ea400d8013106d002e000805900220024015800306f6)) (q (ReplayFast.packedGroup 1 0x17d42c48005001e07840158e03013201c40104005800e000c2fa88531b5a1e8c35080010b26017c20d89291c4a290a001c009000e000400184e110a6) (ReplayFast.packedGroup 0 0xd0002001c00780030bbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26927 : (runProg 6 (evenMask 217) (s26927,get4 s26927 0) p26927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h104 h107 h117 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4734 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z971 20),(R Z5668 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1937,(R (R Z6879 u52 52) u68 68),Z1937,Z1937⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨Z272,(R (R (R Z4864 u12 12) u76 76) u117 117),Z272,Z272⟩,⟨(R u20 Z1193 20),Z5817,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2171,(R Z7499 u52 52),Z2171,Z2171⟩,(R u63 Z3228 63)⟩,⟨⟨Z436,(R Z5022 u107 107),Z436,Z436⟩,⟨(R Z1496 u94 94),Z6248,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7801 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3530⟩,⟨⟨(R u7 Z707 7),(R Z5303 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,(R Z6560 u28 28),Z1761,Z1761⟩,Z2590,Z3803⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4774 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u117 117),Z5712,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1976 u104 104),Z6898,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5968 u68 68),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2243,(R Z7591 u28 28),Z2243,Z2243⟩,Z3335⟩,⟨⟨(R Z515 u12 12),Z5225,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1605 u127 127),Z6337,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2431,(R Z7851 u52 52),Z2431,Z2431⟩,Z3635⟩,⟨⟨Z754,(R Z5549 u124 124),Z754,Z754⟩,⟨(R Z1817 u107 107),Z6652,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2643,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4819 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5739 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z7105 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z4935 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z6044,Z1341,Z1341⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R Z7695 u28 28) u52 52),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,Z3385⟩,⟨⟨Z631,Z5248,Z631,Z631⟩,⟨(R u65 Z1695 65),(R Z6412 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2480 u64 64),Z3692⟩,⟨⟨(R u1 Z817 1),(R Z5602 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1858,(R (R Z6791 u52 52) u68 68),Z1858,Z1858⟩,Z2663,Z3883⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4842 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1148 7),(R Z5777 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z7398,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4995,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1389,Z6176,Z1389,Z1389⟩,⟨Z2348,(R (R Z7749 u28 28) u104 104),Z2348,Z2348⟩,Z3446⟩,⟨⟨Z664,(R Z5275 u124 124),Z664,Z664⟩,⟨Z1741,(R Z6488 u52 52),Z1741,Z1741⟩,(R u57 Z2516 57),Z3739⟩,⟨⟨(R u90 Z899 90),(R Z5626 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1899,(R (R Z6842 u28 28) u68 68),Z1899,Z1899⟩,(R u62 (R u56 Z2774 56) 62),Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4740 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,Z5680,Z1023,Z1023⟩,⟨Z1945,Z6886,Z1945,Z1945⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z291,(R (R (R Z4870 u12 12) u76 76) u107 107),Z291,Z291⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5828 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2185 u122 122),Z7518,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5030,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1509 62),Z6264,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),(R Z7817 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩,⟨⟨(R u7 Z720 7),(R Z5511 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z6576 u31 31),Z1765,Z1765⟩,Z2605,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4779 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1078,(R Z5719 u107 107),Z1078,Z1078⟩,⟨(R u7 Z1986 7),(R Z6961 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4899 u12 12) u76 76) u117 117) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5988 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R (R Z7595 u28 28) u52 52),Z2248,Z2248⟩,Z3352⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5231 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1630 u31 31) u64 64),Z6356,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R Z2451 u127 127),Z3647⟩,⟨⟨(R Z780 u12 12),(R Z5568 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,(R Z6680 u104 104),Z1822,Z1822⟩,Z2647,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4826 u12 12) u76 76) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R Z5753 u107 107),Z1121,Z1121⟩,⟨(R u56 Z2042 56),(R Z7158 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z336 7),Z4973,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z6060,Z1373,Z1373⟩,⟨(R Z2316 u61 61),Z7708,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3412⟩,⟨⟨Z646,Z5258,Z646,Z646⟩,⟨(R u65 Z1703 65),Z6428,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2490,Z3710⟩,⟨⟨(R u65 Z845 65),(R Z5609 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z6808 u28 28) u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R (R Z2713 u120 120) u124 124),(R (R Z3993 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4849 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5791 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),(R Z7418 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z395 1),(R Z5003 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1393,Z6192,Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R (R Z7757 u28 28) u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3472⟩,⟨⟨Z669,(R (R Z5281 u107 107) u117 117),Z669,Z669⟩,⟨Z1749,Z6504,Z1749,Z1749⟩,(R u121 Z2542 121),Z3759⟩,⟨⟨(R u90 Z910 90),(R (R Z5636 u96 96) u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1921 u117 117),(R (R Z6847 u28 28) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4745 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R Z5691 u124 124),Z1046,Z1046⟩,⟨Z1959,Z6890,Z1959,Z1959⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨Z295,(R (R Z4876 u12 12) u76 76),Z295,Z295⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5843 u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2194,(R Z7566 u52 52),Z2194,Z2194⟩,Z3319⟩,⟨⟨(R u90 Z483 90),Z5037,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1520 62),Z6292,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),(R Z7828 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3614⟩,⟨⟨(R u71 Z739 71),(R Z5516 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R (R Z6596 u31 31) u52 52),Z1790,Z1790⟩,(R Z2611 u122 122),Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4801 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,Z5725,Z1087,Z1087⟩,⟨(R u7 Z1993 7),(R Z6997 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),Z4926,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1316 90),(R Z6008 u68 68),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2256,(R Z7628 u52 52),Z2256,Z2256⟩,Z3372⟩,⟨⟨Z606,(R (R Z5238 u96 96) u107 107),Z606,Z606⟩,⟨(R u1 Z1666 1),Z6372,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2458,Z3661⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5588 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1829,(R Z6712 u52 52),Z1829,Z1829⟩,Z2652,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),(R (R Z5759 u107 107) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z7253 u28 28),Z2052,Z2052⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z340 7),(R Z4981 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,Z6089,Z1377,Z1377⟩,⟨Z2334,(R Z7723 u104 104),Z2334,Z2334⟩,Z3422⟩,⟨⟨Z651,(R Z5264 u117 117),Z651,Z651⟩,⟨Z1723,Z6452,Z1723,Z1723⟩,(R Z2502 u104 104),Z3722⟩,⟨⟨(R u65 Z853 65),(R (R Z5613 u96 96) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R (R Z6829 u28 28) u68 68),Z1876,Z1876⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4853 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5797 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R Z7449 u28 28),Z2157,Z2157⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5008 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z6208,Z1464,Z1464⟩,⟨(R u62 Z2365 62),(R (R Z7768 u28 28) u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨Z683,Z5287,Z683,Z683⟩,⟨Z1753,Z6521,Z1753,Z1753⟩,Z2560,Z3775⟩,⟨⟨(R u20 Z926 20),(R (R Z5643 u96 96) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1925,(R Z6859 u68 68),Z1925,Z1925⟩,(R u62 Z2790 62),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4770 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1060,(R (R Z5703 u117 117) u124 124),Z1060,Z1060⟩,⟨(R Z1972 u104 104),Z6894,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u7 Z306 7),(R (R Z4883 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5864 u117 117) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z7586 u52 52),Z2207,Z2207⟩,Z3324⟩,⟨⟨(R Z488 u76 76),(R Z5043 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6308,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u63 Z2418 63),(R Z7843 u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3619⟩,⟨⟨(R u71 Z746 71),(R Z5538 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),Z6632,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2632,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4807 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5732,Z1102,Z1102⟩,⟨(R u71 Z2016 71),(R (R Z7029 u52 52) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z328 71),Z4930,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z6024 u52 52) u68 68),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2279,(R Z7641 u52 52),Z2279,Z2279⟩,Z3378⟩,⟨⟨Z621,(R Z5242 u96 96),Z621,Z621⟩,⟨(R u1 Z1678 1),Z6400,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2469,Z3672⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5596 u96 96) u124 124),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1839 u52 52),(R Z6779 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2659,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4838 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z5769,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z7292 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z344 7),(R Z4985 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R Z6136 u31 31),Z1385,Z1385⟩,⟨Z2344,(R Z7741 u28 28),Z2344,Z2344⟩,Z3430⟩,⟨⟨Z655,Z5270,Z655,Z655⟩,⟨Z1734,Z6468,Z1734,Z1734⟩,Z2507,Z3733⟩,⟨⟨Z864,(R (R Z5619 u96 96) u107 107),Z864,Z864⟩,⟨Z1894,(R Z6835 u68 68),Z1894,Z1894⟩,(R Z2741 u61 61),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z4860 u12 12) u76 76),Z267,Z267⟩,⟨(R u20 Z1183 20),(R (R Z5805 u107 107) u124 124),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2162,(R (R Z7481 u52 52) u104 104),Z2162,Z2162⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z427 65),Z5016,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z6232,Z1484,Z1484⟩,⟨(R u126 Z2380 126),(R (R Z7792 u31 31) u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩,⟨⟨(R Z702 u94 94),(R Z5294 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R (R Z6536 u28 28) u31 31),Z1757,Z1757⟩,(R Z2584 u52 52),Z3782⟩,⟨⟨(R Z964 u84 84),(R Z5659 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R (R Z6867 u52 52) u68 68),Z1929,Z1929⟩,(R u126 Z2818 126),(R (R Z4608 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4736 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R Z5670 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1939,(R (R Z6883 u52 52) u68 68),Z1939,Z1939⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z287,(R (R (R Z4866 u12 12) u76 76) u124 124),Z287,Z287⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5818,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2177,(R Z7510 u52 52),Z2177,Z2177⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z440,(R Z5023 u107 107),Z440,Z440⟩,⟨(R Z1497 u94 94),Z6252,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2390 126),(R Z7808 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨(R u7 Z710 7),(R Z5305 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,(R (R Z6564 u28 28) u52 52),Z1762,Z1762⟩,Z2596,Z3805⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u117 117),(R Z5713 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1977,(R Z6899 u52 52),Z1977,Z1977⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5972 u68 68),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2244,(R (R Z7592 u28 28) u104 104),Z2244,Z2244⟩,Z3337⟩,⟨⟨(R Z518 u12 12),Z5227,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1620,Z6340,Z1620,Z1620⟩,(R (R Z2448 u107 107) u127 127),Z3642⟩,⟨⟨Z758,(R Z5551 u107 107),Z758,Z758⟩,⟨Z1818,(R Z6656 u104 104),Z1818,Z1818⟩,Z2644,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4820 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,(R Z5741 u124 124),Z1109,Z1109⟩,⟨(R u71 Z2023 71),(R Z7126 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z333 71),(R Z4966 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6048,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2295,(R Z7696 u28 28),Z2295,Z2295⟩,Z3386⟩,⟨⟨Z632,Z5250,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z6416 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2481,Z3696⟩,⟨⟨(R u1 Z823 1),(R (R Z5604 u96 96) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6796 u28 28) u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z2664,Z3884⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4843 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1158 71),(R Z5779 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z7400,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z387,Z4997,Z387,Z387⟩,⟨Z1390,Z6180,Z1390,Z1390⟩,⟨(R u62 Z2351 62),(R Z7750 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3469⟩,⟨⟨Z665,(R Z5277 u107 107),Z665,Z665⟩,⟨Z1743,Z6492,Z1743,Z1743⟩,(R u57 Z2518 57),Z3756⟩,⟨⟨(R u90 Z907 90),(R (R Z5628 u96 96) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1902,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1902,Z1902⟩,(R u62 Z2777 62),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4741 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,(R Z5683 u117 117),Z1032,Z1032⟩,⟨Z1948,Z6887,Z1948,Z1948⟩,(R u63 Z2836 63)⟩,⟨⟨Z292,(R (R (R Z4871 u12 12) u76 76) u107 107),Z292,Z292⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5830 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2186 u122 122),(R Z7520 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R u90 Z472 90),Z5031,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),Z6268,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2396,(R Z7823 u104 104),Z2396,Z2396⟩,Z3591⟩,⟨⟨(R u7 Z723 7),(R (R Z5512 u96 96) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z6580 u31 31),Z1773,Z1773⟩,(R Z2607 u122 122),Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5720 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6969 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),Z4923,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5992 u28 28) u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z7596 u28 28),Z2250,Z2250⟩,Z3353⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5235 u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6360,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2452 u107 107) u127 127),Z3649⟩,⟨⟨(R Z783 u12 12),(R Z5570 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1823,(R Z6688 u104 104),Z1823,Z1823⟩,Z2648,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R Z5754 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 Z2044 56),(R (R Z7165 u52 52) u104 104),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),(R Z4975 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R Z6068 u31 31),Z1374,Z1374⟩,⟨(R Z2318 u61 61),(R Z7710 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3413⟩,⟨⟨Z647,Z5260,Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z6432 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2493,Z3712⟩,⟨⟨(R u65 Z847 65),(R Z5610 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z6814 u68 68),Z1871,Z1871⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5792 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z7420,Z2136,Z2136⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z396 1),Z5004,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z6196 u28 28),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u62 Z2360 62),(R (R Z7759 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3475⟩,⟨⟨Z670,(R (R Z5283 u107 107) u124 124),Z670,Z670⟩,⟨Z1750,Z6508,Z1750,Z1750⟩,(R u121 Z2547 121),Z3760⟩,⟨⟨(R Z913 u84 84),(R Z5638 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z6854 u31 31) u52 52) u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4746 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R Z5696 u124 124),Z1047,Z1047⟩,⟨Z1960,(R Z6891 u28 28),Z1960,Z1960⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨Z296,(R (R Z4877 u12 12) u76 76),Z296,Z296⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5845 u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2196,(R Z7568 u28 28),Z2196,Z2196⟩,Z3320⟩,⟨⟨Z484,(R Z5038 u117 117),Z484,Z484⟩,⟨Z1590,Z6296,Z1590,Z1590⟩,⟨(R u63 Z2407 63),(R Z7832 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3615⟩,⟨⟨(R u71 Z740 71),(R (R Z5517 u96 96) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z6600 u31 31),Z1791,Z1791⟩,(R Z2612 u122 122),Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4803 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5726,Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),Z4927,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1317 90),(R (R Z6012 u68 68) u104 104),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2259,(R Z7632 u52 52),Z2259,Z2259⟩,Z3373⟩,⟨⟨Z609,(R Z5239 u96 96),Z609,Z609⟩,⟨(R u1 Z1672 1),Z6376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2459,Z3663⟩,⟨⟨(R Z806 u76 76),(R (R Z5589 u96 96) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1831,(R Z6713 u68 68),Z1831,Z1831⟩,Z2655,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),Z5761,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R (R Z7255 u28 28) u52 52),Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4982 u96 96) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z6100,Z1378,Z1378⟩,⟨Z2336,(R Z7728 u52 52),Z2336,Z2336⟩,Z3424⟩,⟨⟨Z652,(R Z5266 u124 124),Z652,Z652⟩,⟨Z1724,(R Z6456 u28 28),Z1724,Z1724⟩,(R Z2504 u104 104),Z3725⟩,⟨⟨(R u65 Z854 65),(R (R Z5615 u96 96) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1877,(R Z6831 u68 68),Z1877,Z1877⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z4033 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5798 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R Z7450 u28 28),Z2159,Z2159⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z421 65),(R Z5010 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6212,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2367 62),(R (R Z7774 u31 31) u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3517⟩,⟨⟨Z689,(R Z5288 u117 117),Z689,Z689⟩,⟨Z1754,Z6524,Z1754,Z1754⟩,Z2579,Z3776⟩,⟨⟨Z943,(R (R (R Z5648 u96 96) u117 117) u124 124),Z943,Z943⟩,⟨Z1926,(R (R Z6861 u52 52) u68 68),Z1926,Z1926⟩,(R u62 Z2792 62),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,Z5709,Z1070,Z1070⟩,⟨(R Z1973 u104 104),Z6895,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z308 7),(R (R Z4884 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1253 57),(R Z5874 u68 68),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,(R (R Z7588 u28 28) u31 31),Z2210,Z2210⟩,Z3326⟩,⟨⟨Z493,(R Z5047 u117 117),Z493,Z493⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6316 u31 31),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u63 Z2420 63),(R (R Z7844 u52 52) u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),Z5543,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R Z6636 u104 104),Z1814,Z1814⟩,(R Z2635 u52 52),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z5733,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z7032 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z329 71),Z4931,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6028 u68 68),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z7650 u28 28) u52 52),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3380⟩,⟨⟨Z623,(R (R Z5243 u96 96) u117 117),Z623,Z623⟩,⟨(R u65 Z1689 65),Z6404,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2472,Z3689⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5598 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1846,(R Z6780 u68 68),Z1846,Z1846⟩,Z2660,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4839 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5770 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z7322 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),(R Z4986 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,Z6157,Z1386,Z1386⟩,⟨Z2345,(R (R Z7743 u28 28) u104 104),Z2345,Z2345⟩,Z3441⟩,⟨⟨Z656,Z5271,Z656,Z656⟩,⟨Z1735,Z6472,Z1735,Z1735⟩,(R u57 Z2509 57),Z3735⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5621 u96 96) u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,(R (R Z6837 u52 52) u68 68),Z1895,Z1895⟩,(R Z2743 u61 61),(R (R (R Z4042 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z4861 u12 12) u76 76),Z268,Z268⟩,⟨(R u20 Z1187 20),(R (R Z5807 u107 107) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2164,(R Z7488 u52 52),Z2164,Z2164⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z428 65),(R Z5017 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z6236,Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R (R Z7794 u31 31) u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨(R Z703 u94 94),(R Z5296 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z6544 u28 28),Z1758,Z1758⟩,Z2585,Z3783⟩,⟨⟨(R Z966 u84 84),(R Z5661 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z6870 u68 68),Z1931,Z1931⟩,(R (R Z2821 u117 117) u120 120),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),(R Z5673 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1940,Z6884,Z1940,Z1940⟩,(R u56 Z2832 56)⟩,⟨⟨Z288,(R (R (R Z4868 u12 12) u76 76) u107 107),Z288,Z288⟩,⟨(R u56 Z1197 56),(R Z5819 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2180,(R Z7512 u28 28),Z2180,Z2180⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5025 u107 107) u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1498 u94 94),(R Z6256 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),(R (R Z7810 u52 52) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨(R u7 Z714 7),(R (R Z5308 u117 117) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,(R Z6568 u28 28),Z1763,Z1763⟩,Z2599,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4776 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5715 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6900,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5976 u68 68),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2245,(R Z7593 u28 28),Z2245,Z2245⟩,Z3341⟩,⟨⟨Z519,Z5228,Z519,Z519⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6348,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R Z2449 u107 107),Z3644⟩,⟨⟨Z774,Z5559,Z774,Z774⟩,⟨Z1819,Z6664,Z1819,Z1819⟩,Z2645,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5743 u117 117),Z1114,Z1114⟩,⟨(R u56 Z2038 56),Z7146,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z334,Z4969,Z334,Z334⟩,⟨(R (R Z1364 u28 28) u31 31),Z6052,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2297,Z7705,Z2297,Z2297⟩,Z3388⟩,⟨⟨Z635,Z5251,Z635,Z635⟩,⟨(R u65 Z1700 65),Z6420,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2486,Z3707⟩,⟨⟨(R u65 Z840 65),(R (R Z5606 u96 96) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6802 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2665,Z3885⟩⟩,⟨⟨⟨Z194,(R (R (R Z4845 u12 12) u76 76) u117 117),Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5784 u117 117) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z7412,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4998 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z6184,Z1391,Z1391⟩,⟨(R u62 Z2354 62),(R (R Z7752 u28 28) u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3470⟩,⟨⟨Z666,(R Z5278 u107 107),Z666,Z666⟩,⟨Z1744,(R Z6496 u28 28),Z1744,Z1744⟩,(R u121 Z2535 121),Z3757⟩,⟨⟨(R u90 Z908 90),(R (R Z5630 u96 96) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1919,(R (R Z6844 u28 28) u68 68),Z1919,Z1919⟩,(R u62 Z2780 62),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1038,(R Z5685 u124 124),Z1038,Z1038⟩,⟨Z1950,Z6888,Z1950,Z1950⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨Z293,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z293,Z293⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5833 u117 117) u124 124),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2187 u122 122),(R Z7544 u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3317⟩,⟨⟨Z473,(R Z5032 u117 117),Z473,Z473⟩,⟨(R u62 Z1515 62),Z6272,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,(R (R Z7825 u52 52) u104 104),Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u71 Z733 71),(R Z5514 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R (R Z6584 u31 31) u104 104),Z1787,Z1787⟩,(R Z2608 u122 122),Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4782 u12 12) u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1081,(R (R Z5721 u107 107) u117 117),Z1081,Z1081⟩,⟨(R u7 Z1990 7),(R Z6980 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z321 71),(R Z4924 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5996 u31 31) u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z7619,Z2253,Z2253⟩,Z3355⟩,⟨⟨(R Z545 u107 107),(R Z5236 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1659,(R Z6364 u28 28),Z1659,Z1659⟩,(R (R Z2453 u107 107) u127 127),Z3651⟩,⟨⟨Z788,(R Z5577 u117 117),Z788,Z788⟩,⟨Z1825,(R Z6704 u52 52),Z1825,Z1825⟩,Z2649,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),(R Z5755 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u56 Z2047 56),(R Z7172 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z338 7),(R Z4979 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z6076,Z1375,Z1375⟩,⟨(R Z2320 u61 61),(R Z7713 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3415⟩,⟨⟨Z649,Z5261,Z649,Z649⟩,⟨Z1706,Z6440,Z1706,Z1706⟩,Z2499,Z3713⟩,⟨⟨(R u65 Z849 65),(R Z5611 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R (R Z6816 u52 52) u68 68),Z1873,Z1873⟩,(R (R Z2715 u84 84) u120 120),(R (R (R Z4013 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4851 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5794 u107 107) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R Z7421 u52 52),Z2147,Z2147⟩,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z398 1),Z5006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6200 u31 31),Z1447,Z1447⟩,⟨(R u62 Z2362 62),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3501⟩,⟨⟨Z679,Z5285,Z679,Z679⟩,⟨Z1751,Z6512,Z1751,Z1751⟩,(R u121 Z2548 121),Z3762⟩,⟨⟨(R u20 Z919 20),(R (R Z5639 u96 96) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1923 u117 117),(R Z6856 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4464 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R Z5698 u117 117),Z1051,Z1051⟩,⟨Z1968,(R Z6892 u31 31),Z1968,Z1968⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z298,(R (R (R Z4879 u12 12) u76 76) u117 117),Z298,Z298⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5848 u117 117) u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2198,(R Z7578 u28 28),Z2198,Z2198⟩,Z3321⟩,⟨⟨(R u90 Z485 90),(R Z5040 u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1591,Z6300,Z1591,Z1591⟩,⟨Z2408,(R Z7834 u104 104),Z2408,Z2408⟩,Z3616⟩,⟨⟨(R u71 Z742 71),Z5532,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z6604,Z1794,Z1794⟩,Z2613,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,(R Z5728 u117 117),Z1098,Z1098⟩,⟨(R u7 Z1996 7),(R Z7014 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),(R Z4928 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1322 90),(R Z6016 u68 68),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2264 u12 12),(R Z7633 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3375⟩,⟨⟨Z615,(R Z5240 u96 96),Z615,Z615⟩,⟨(R u1 Z1675 1),Z6380,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2461,Z3665⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5590 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1833,(R (R Z6729 u52 52) u68 68),Z1833,Z1833⟩,Z2656,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R Z5764 u117 117),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z7270 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z342 7),(R Z4983 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z6104,Z1379,Z1379⟩,⟨Z2339,(R Z7732 u52 52),Z2339,Z2339⟩,Z3425⟩,⟨⟨Z653,(R Z5268 u107 107),Z653,Z653⟩,⟨Z1726,(R Z6460 u31 31),Z1726,Z1726⟩,(R Z2505 u104 104),Z3729⟩,⟨⟨(R u65 Z856 65),(R (R Z5617 u96 96) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z6832 u68 68),Z1879,Z1879⟩,Z2735,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4857 u12 12) u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5800 u107 107) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,(R (R Z7451 u28 28) u52 52),Z2160,Z2160⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z422 65),Z5013,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z6216 u104 104),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2368 62),(R (R Z7780 u31 31) u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3519⟩,⟨⟨Z693,(R Z5290 u124 124),Z693,Z693⟩,⟨Z1755,(R Z6528 u52 52),Z1755,Z1755⟩,(R Z2581 u52 52),Z3778⟩,⟨⟨Z958,Z5653,Z958,Z958⟩,⟨Z1927,(R (R Z6864 u68 68) u104 104),Z1927,Z1927⟩,(R u126 Z2815 126),Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4772 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),Z5710,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1974 u104 104),(R Z6896 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1254 57),Z5886,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,(R Z7589 u28 28),Z2212,Z2212⟩,Z3328⟩,⟨⟨Z506,(R Z5222 u96 96),Z506,Z506⟩,⟨(R (R Z1603 u96 96) u127 127),Z6324,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2423,(R (R Z7848 u52 52) u104 104),Z2423,Z2423⟩,Z3632⟩,⟨⟨(R u71 Z749 71),Z5544,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),Z6644,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2640,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4811 u12 12) u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5734 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z7036 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6032,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z7691 u28 28),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3382⟩,⟨⟨Z625,(R (R Z5245 u96 96) u124 124),Z625,Z625⟩,⟨(R u65 Z1692 65),Z6408,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2475 u64 64),Z3690⟩,⟨⟨Z811,(R Z5600 u96 96),Z811,Z811⟩,⟨Z1847,(R Z6782 u68 68),Z1847,Z1847⟩,Z2661,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5772 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z7358 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4987 u96 96) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,Z6168,Z1387,Z1387⟩,⟨Z2346,(R Z7744 u28 28),Z2346,Z2346⟩,Z3443⟩,⟨⟨Z657,Z5272,Z657,Z657⟩,⟨Z1739,(R Z6476 u104 104),Z1739,Z1739⟩,(R u57 Z2512 57),Z3737⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,(R (R Z6840 u28 28) u68 68),Z1897,Z1897⟩,(R Z2744 u61 61),(R (R (R Z4044 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨Z269,(R (R Z4862 u12 12) u76 76),Z269,Z269⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5809 u107 107) u124 124),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2166,(R Z7491 u28 28),Z2166,Z2166⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R Z5019 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,Z6240,Z1490,Z1490⟩,⟨(R u126 Z2384 126),(R Z7798 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3527⟩,⟨⟨(R Z704 u94 94),(R Z5299 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,(R Z6548 u28 28),Z1759,Z1759⟩,(R Z2586 u52 52),Z3789⟩,⟨⟨(R Z967 u84 84),(R Z5663 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1935,(R (R Z6874 u68 68) u104 104),Z1935,Z1935⟩,Z2825,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4739 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),(R (R Z5676 u107 107) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1942,Z6885,Z1942,Z1942⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨Z289,(R (R (R Z4869 u12 12) u76 76) u107 107),Z289,Z289⟩,⟨(R u20 Z1199 20),(R Z5821 u124 124),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2183 u122 122),Z7514,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z462 u12 12),Z5029,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1504 62),(R Z6260 u31 31),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),(R Z7813 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨(R u7 Z716 7),(R Z5510 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,(R Z6572 u31 31),Z1764,Z1764⟩,Z2602,Z3808⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4777 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5717 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z6957 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4896 u12 12) u76 76) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5980 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z7594 u28 28),Z2247,Z2247⟩,Z3351⟩,⟨⟨(R Z540 u76 76),Z5230,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z6352,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R (R Z2450 u107 107) u127 127),Z3645⟩,⟨⟨(R Z779 u12 12),(R Z5562 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,Z6672,Z1820,Z1820⟩,Z2646,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R (R Z5748 u117 117) u124 124),Z1115,Z1115⟩,⟨Z2041,(R Z7147 u104 104),Z2041,Z2041⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z335 7),Z4971,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z6056,Z1372,Z1372⟩,⟨Z2310,(R Z7707 u104 104),Z2310,Z2310⟩,Z3390⟩,⟨⟨Z644,(R Z5256 u124 124),Z644,Z644⟩,⟨(R u65 Z1701 65),Z6424,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2487,Z3708⟩,⟨⟨(R u65 Z843 65),(R (R Z5608 u96 96) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z6804 u52 52) u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,Z2695,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4847 u12 12) u76 76) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5790 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z7413 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5002,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z6188,Z1392,Z1392⟩,⟨(R u62 Z2356 62),(R Z7755 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3471⟩,⟨⟨Z667,(R Z5279 u107 107),Z667,Z667⟩,⟨Z1746,(R Z6500 u31 31),Z1746,Z1746⟩,(R u121 Z2541 121),Z3758⟩,⟨⟨Z909,(R (R Z5634 u96 96) u117 117),Z909,Z909⟩,⟨(R Z1920 u117 117),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 Z2781 62),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4744 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z5689 u117 117),Z1044,Z1044⟩,⟨Z1957,Z6889,Z1957,Z1957⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨Z294,(R (R (R (R Z4874 u12 12) u76 76) u107 107) u124 124),Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5841 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2188 u122 122),(R Z7562 u52 52),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3318⟩,⟨⟨(R u90 Z476 90),Z5036,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1516 62),Z6284,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,(R Z7826 u104 104),Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R Z5515 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z6592 u31 31),Z1788,Z1788⟩,(R Z2610 u122 122),Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5723 u107 107) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z6990 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z322 71),Z4925,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z6000 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R (R Z7625 u52 52) u104 104),Z2254,Z2254⟩,Z3359⟩,⟨⟨Z599,(R Z5237 u96 96),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z6368 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2454,Z3656⟩,⟨⟨Z799,(R Z5587 u96 96),Z799,Z799⟩,⟨Z1827,Z6708,Z1827,Z1827⟩,Z2651,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R (R Z5757 u107 107) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2050 56),(R Z7217 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),(R Z4980 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R Z6084 u104 104),Z1376,Z1376⟩,⟨Z2332,Z7719,Z2332,Z2332⟩,Z3417⟩,⟨⟨Z650,Z5262,Z650,Z650⟩,⟨Z1712,Z6448,Z1712,Z1712⟩,(R Z2501 u104 104),Z3716⟩,⟨⟨(R u65 Z851 65),(R Z5612 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1874,(R (R Z6819 u28 28) u68 68),Z1874,Z1874⟩,(R (R Z2716 u84 84) u124 124),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4852 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5796 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R Z7442 u52 52),Z2151,Z2151⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z415 65),Z5007,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1455,Z6204,Z1455,Z1455⟩,⟨(R u62 Z2364 62),(R (R Z7764 u28 28) u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨Z680,Z5286,Z680,Z680⟩,⟨Z1752,(R Z6516 u104 104),Z1752,Z1752⟩,(R Z2556 u117 117),Z3763⟩,⟨⟨(R u20 Z922 20),(R (R Z5641 u96 96) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1924,(R (R Z6858 u68 68) u104 104),Z1924,Z1924⟩,(R u62 Z2789 62),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4749 u12 12) u76 76) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R Z5700 u124 124),Z1054,Z1054⟩,⟨(R Z1971 u104 104),Z6893,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5858 u117 117) u124 124),Z1235,Z1235⟩,⟨Z2204,Z7584,Z2204,Z2204⟩,Z3322⟩,⟨⟨(R u90 Z486 90),Z5042,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1600 u96 96),Z6304,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u63 Z2413 63),(R Z7842 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3617⟩,⟨⟨(R u71 Z745 71),Z5537,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R Z6612 u104 104),Z1797,Z1797⟩,Z2625,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4805 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,(R Z5730 u124 124),Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z7025 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z327 71),Z4929,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1328 90),(R Z6020 u68 68),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2267 u12 12),(R Z7634 u31 31),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3376⟩,⟨⟨Z620,(R Z5241 u96 96),Z620,Z620⟩,⟨(R u1 Z1677 1),Z6392,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2463,Z3666⟩,⟨⟨(R Z808 u96 96),(R Z5591 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1836,(R (R Z6746 u52 52) u68 68),Z1836,Z1836⟩,Z2658,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4836 u12 12) u76 76) u96 96) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5766 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z7285 u52 52) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z343 7),(R Z4984 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z6112,Z1384,Z1384⟩,⟨Z2342,(R (R (R Z7739 u28 28) u31 31) u52 52),Z2342,Z2342⟩,Z3427⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨Z1729,Z6464,Z1729,Z1729⟩,(R Z2506 u104 104),Z3732⟩,⟨⟨Z859,(R (R Z5618 u96 96) u107 107),Z859,Z859⟩,⟨Z1893,(R (R Z6834 u68 68) u104 104),Z1893,Z1893⟩,(R Z2740 u61 61),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4859 u12 12) u76 76) u107 107),Z247,Z247⟩,⟨Z1182,(R (R Z5803 u107 107) u117 117),Z1182,Z1182⟩,⟨Z2161,(R Z7466 u52 52),Z2161,Z2161⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z424 65),Z5015,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6224,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),(R (R (R Z7789 u31 31) u52 52) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨(R Z701 u94 94),Z5292,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,Z6532,Z1756,Z1756⟩,(R Z2582 u52 52),Z3780⟩,⟨⟨Z961,Z5656,Z961,Z961⟩,⟨Z1928,(R Z6865 u68 68),Z1928,Z1928⟩,(R u126 Z2816 126),(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4773 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),Z5711,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1975,Z6897,Z1975,Z1975⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5918 u31 31),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,(R Z7590 u28 28),Z2242,Z2242⟩,Z3333⟩,⟨⟨(R Z514 u12 12),Z5224,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6332 u104 104),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2429,(R Z7849 u52 52),Z2429,Z2429⟩,Z3633⟩,⟨⟨(R u71 Z751 71),(R Z5547 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R Z6648 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2642,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R Z5736 u124 124),Z1106,Z1106⟩,⟨(R u71 Z2021 71),(R Z7097 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R Z4933 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6036,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7693 u28 28),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3384⟩,⟨⟨Z628,Z5247,Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z6409 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2477 u64 64),Z3691⟩,⟨⟨(R u1 Z814 1),(R Z5601 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1852,(R (R Z6788 u68 68) u104 104),Z1852,Z1852⟩,Z2662,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4841 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5775 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4991,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z6172,Z1388,Z1388⟩,⟨Z2347,(R (R Z7746 u28 28) u52 52),Z2347,Z2347⟩,Z3445⟩,⟨⟨Z663,(R Z5273 u117 117),Z663,Z663⟩,⟨Z1740,Z6484,Z1740,Z1740⟩,(R u57 Z2515 57),Z3738⟩,⟨⟨Z897,(R Z5625 u96 96),Z897,Z897⟩,⟨Z1898,(R (R Z6841 u28 28) u68 68),Z1898,Z1898⟩,Z2772,Z4100⟩⟩,⟨⟨⟨Z270,(R (R Z4863 u12 12) u76 76),Z270,Z270⟩,⟨(R u56 Z1191 56),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2169,Z7497,Z2169,Z2169⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u65 Z431 65),(R Z5021 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),Z6244,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2386 126),Z7799,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3528⟩,⟨⟨Z705,(R Z5301 u124 124),Z705,Z705⟩,⟨Z1760,(R (R Z6552 u28 28) u104 104),Z1760,Z1760⟩,Z2589,Z3801⟩,⟨⟨(R Z968 u84 84),Z5665,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1936,(R (R (R Z6876 u52 52) u68 68) u104 104),Z1936,Z1936⟩,(R u56 Z2826 56),(R (R Z4716 u117 117) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26927 ok26927)
