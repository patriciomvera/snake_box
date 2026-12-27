import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37440 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 7305793448880598712356) (lf 90117)) (node (lf 6912663591) (lf 6862963500321660567580) (lf 6912663591) (lf 6912663591)) (node (lf 128107668971721) (lf 119860458373196) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 7969687068957837836296) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 119856096296984) (lf 8191327243009885143088) (lf 614411)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1117012562409242714) (lf 14966989007) (lf 14966989007)) (node (lf 202317387923504) (lf 8191237149027105013768) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1269907) (lf 918844280247222279) (lf 1269907) (lf 1269907)) (node (lf 34638710399003) (lf 9150593961442522431532) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287234073) (lf 1130507970409906202) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986733119) (lf 1071978766500872204) (lf 7986733119) (lf 7986733119))) (node (node (lf 10478164998020239958042) (lf 1026906483658555416) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 97926681115941660810297348) (lf 8265060181606887161914) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195727) (lf 118759604789336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 1044928582373425178) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3506539) (lf 1071950180942954534) (lf 1204363)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1026932872340865100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 1026906486007955484) (lf 127556637884486) (lf 112711552966797)) (node (lf 401455) (lf 8486322023603420708908) (lf 401455) (lf 401455)) (node (lf 101553310987325458780586000) (lf 1130485978969063432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 1044953869933281288) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 14227767307) (lf 1237015) (lf 1237015)) (node (lf 1423171021246398492) (lf 7527172402059630149686) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 136354476007624) (lf 138003608223776) (lf 136354476007624) (lf 136354476007624)) (node (lf 3514795) (lf 1044925283570057238) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 1008906378532012056) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 12483117114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 138004682801220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 792724797103849504) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 7674728331454972461094) (lf 11074084997)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 8486511196778003169364) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425608) (lf 1071947979906400264) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 7674737355146901635140) (lf 1695883)) (node (lf 12550824083) (lf 8265042159511796252716) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 138004682309640) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233353) (lf 15033171979) (lf 48930482233353) (lf 48930482233353)) (node (lf 17248542905) (lf 8265096208204882935862) (lf 17248542905) (lf 17248542905)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 130854232965142) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164750401552) (lf 109958276907032) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486430125394151096454) (lf 8043699260418551283784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214430691536) (lf 138004683014238) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195211) (lf 936856480001851424) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 3473791) (lf 909828291207708714) (lf 1630343)) (node (lf 97318390292621) (lf 8043735265026314502172) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 136354475212896) (lf 130305886822541) (lf 130305886822541)) (node (lf 892973) (lf 882806691161735176) (lf 892973) (lf 892973))) (node (node (lf 3288604689) (lf 100064887128118) (lf 1044953874094030918) (lf 3288604689)) (node (lf 100617327796375) (lf 954857686116761644) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368595) (lf 1130496975025029142) (lf 14564368595) (lf 14564368595)) (node (lf 1121531562716496056) (lf 7969786150348663422988) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407060603027) (lf 1026943867054456839) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1008906379203444790) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 138004279935018) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 8191291199919214952470) (lf 3490077) (lf 3490077))) (node (node (lf 8338730055520019054755) (lf 15033171992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 8265123239698251857992) (lf 114912455614661) (lf 114912455614661)) (node (lf 107598678076771388835266596) (lf 6051207670890045292552) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227993) (lf 828753601907441700) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 1044943976207532068) (lf 548883)) (node (lf 819750800901554310) (lf 94568469331996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443769540) (lf 13691076684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608643271) (lf 747672307484590088) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 136348502523928) (lf 127556101013566) (lf 1663115)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1035951066711900256) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7674737322161552801800) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 109960491778120) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051482) (lf 1035922479409578028) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12691900407449987481624) (lf 1130525562596212762) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 25636356158) (lf 7305604289999667413014) (lf 25636356158) (lf 25636356158))) (node (node (lf 10537361549) (lf 900814488306286616) (lf 10537361549) (lf 10537361549)) (node (lf 125907571876035) (lf 9150503897146556252218) (lf 125907571876035) (lf 125907571876035)) (node (lf 123160269373598) (lf 16846225592) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 999900282681540634) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3441009) (lf 7969786164642314584102) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 9150404801462079504412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 1117004865827848268) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870068535266394278) (lf 7674584199774221926408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 85771235967004) (lf 972891881070067792) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 7527109346167288709164) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1130494775062216712) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 5682272791614206427148) (lf 991349) (lf 991349))) (node (node (lf 10256524826167014998022) (lf 1008922871206674443) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228341815) (lf 8265042165009354391606) (lf 4228341815) (lf 4228341815)) (node (lf 52233044189211) (lf 1130496975964553252) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 8191102048734865047574) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 12482723864) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8486484160886587736122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212121) (lf 138004280164422) (lf 123710025212121) (lf 123710025212121)) (node (lf 3547567) (lf 127554489204768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1071965574105972774) (lf 13221601413)) (node (lf 24741897609229) (lf 8412616103305648078876) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 9150611997831264501844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 58830516477995) (lf 7305676339897124077576) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433759) (lf 900819990360948790) (lf 7969903274725300846660) (lf 1433759)) (node (lf 1515685) (lf 112161729380396) (lf 1515685) (lf 1515685)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 7305649320498383061004) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50029859676187) (lf 15435874315) (lf 50029859676187) (lf 50029859676187)) (node (lf 140750240546992) (lf 9150539923744552026166) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510321755) (lf 1130517866820010022) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 7453367393773962166294) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 981896874993221656) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 6124949611188743929864) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 130855037599776) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899151881) (lf 1105931) (lf 7969876238833885413418) (lf 4899151881)) (node (lf 130303739125901) (lf 954848890023739420) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 15435907174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 999900281473581064) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 954865384644313146) (lf 1071978770661621834) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 125355869110316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836821) (lf 1130514567211335702) (lf 14832836821) (lf 14832836821)) (node (lf 958557) (lf 909828289194442764) (lf 958557) (lf 958557))) (node (node (lf 120409073901723) (lf 1117015862219309152) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 1116992771199942710) (lf 15235375299) (lf 15235375299)) (node (lf 15101304989) (lf 1130507971886301232) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 130857454190614) (lf 3244321) (lf 3244321))) (node (node (lf 6778298373) (lf 16643981336) (lf 6778298373) (lf 6778298373)) (node (lf 119311039013063) (lf 1008916274808094792) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108474425509) (lf 828744803935240200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391835) (lf 7969759141945038684196) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1071971071529975844) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8486276978811053899804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769480) (lf 8486484170782192386124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407277777063) (lf 891787497707929608) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 936856486981271620) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1116978477548781596) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 9150621013826612281444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13651122103079349665842) (lf 7674755336560062316552) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1286291) (lf 981896878281670732) (lf 1286291) (lf 1286291)) (node (lf 105015911211163) (lf 7527109351664846848054) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622493385) (lf 138000118136864) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105569) (lf 855766396733489174) (lf 2105569) (lf 2105569))) (node (node (lf 1302559) (lf 1008900880973791256) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8412670162993851039802) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1130512370872401982) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1044949473094664218) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3359091) (lf 891813892429758502) (lf 872488965)) (node (lf 102816082665643) (lf 102265050841116) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 126458065109076) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9076870067985174806694) (lf 6272640657369000624136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 999917876880851032) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 8264979109117012951084) (lf 1499315) (lf 1499315)) (node (lf 1008921229322191048) (lf 1130507969201946632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991351) (lf 828744804203675660) (lf 991351) (lf 991351))) (node (node (lf 819742003734659206) (lf 116557561544788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 7822338321638029361206) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765570287955625000986) (lf 1130514568150859812) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178765) (lf 7305703369191469744150) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 1116994970222805016) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8486511182484352008250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490641) (lf 138004682850378) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260741) (lf 108863999754272) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8191327237512327004198) (lf 1105927)) (node (lf 26941055082509) (lf 112160655638556) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 123159932829786) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355929156955920744490) (lf 7231916385199915925512) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187857) (lf 12214919222) (lf 1044953873959813188) (lf 1187857)) (node (lf 11437512784544503578662) (lf 8486421102795223040044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1130507969470382092) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 828753600296828940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50031738707987) (lf 16643981323) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 126456051843126) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 1130500274902138922) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 1044942875756363798) (lf 3424537) (lf 3424537))) (node (node (lf 11476967587) (lf 1117004865827602456) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 954873079279550536) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789603) (lf 7231754255613330292744) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 972888576092618784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900799099506311300) (lf 102263641554968) (lf 127555698294832) (lf 900799099506311300)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 16040902862) (lf 7305766411889671651336) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027202705) (lf 981886982408585274) (lf 1071978771064275024) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 8265123224305089069100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 138004682424342) (lf 1777753) (lf 1777753)) (node (lf 1711431637323710524) (lf 130854232883212) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8043618172539944263818) (lf 774704900767711256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 8043681238323460374586) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265136760400524181660) (lf 1130517867491098672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227943) (lf 6272631660065350516762) (lf 3227943) (lf 3227943))) (node (node (lf 11611185285) (lf 1035951066443415576) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 1117002666804592712) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307766132901) (lf 7674521149379438624776) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244383) (lf 7453277329477995986980) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1044957170347261988) (lf 1138823)) (node (lf 3288637449) (lf 7379517370382741323804) (lf 3288637449) (lf 3288637449)) (node (lf 58829174317131) (lf 8486511192379956658252) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526599) (lf 999873890375434248) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 10470088732) (lf 130855038550084) (lf 95118293082253)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 138001997799494) (lf 5436448841) (lf 5436448841)) (node (lf 2023603) (lf 7969930263337716285448) (lf 2023603) (lf 2023603))) (node (node (lf 14295474309) (lf 1117004865827602439) (lf 14295474309) (lf 14295474309)) (node (lf 1126002723126591642) (lf 8264979114614571089974) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1117015867454554312) (lf 138001997414432) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 6272631657866327261206) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 900819985864507416) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 119859250413626) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690018337) (lf 1130525565012131902) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178813) (lf 101166075904032) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 999900283486847014) (lf 4630618117)) (node (lf 783720904639398026) (lf 8486340029205837201436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140427) (lf 8412697198885266473044) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835899593) (lf 7674593206973476683784) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433745) (lf 11543863340) (lf 130856783380574) (lf 1433745)) (node (lf 12550856883) (lf 9150422824656682041388) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 1130517864806744072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974903) (lf 6125012663782550487052) (lf 974903) (lf 974903))) (node (node (lf 819742003734659206) (lf 14630838362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 8412634131997808754742) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 1130496976098770982) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 936849887629803542) (lf 3326221) (lf 3326221))) (node (node (lf 10625473221738958618640) (lf 981894675969933336) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127007083520195) (lf 9150620990736868098106) (lf 127007083520195) (lf 127007083520195)) (node (lf 1013431976714764496) (lf 138004280311896) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260743) (lf 15570763808) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3359103) (lf 130857454321702) (lf 581639)) (node (lf 90673421238059478307651596) (lf 8486421093999130017820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 136354072559706) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 7969786148149640167432) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 981884783653765174) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 105015777091751) (lf 8043735273822407524396) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262711230546) (lf 138004682342412) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136904835801273) (lf 7453250294686092181516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897410068490) (lf 1026940568519524363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 981884781439172662) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 1130512369530224682) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 8191246163922941165590) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 1026937269984591896) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 125357748158536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 7969624018563054534664) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 999917870841004064) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138699) (lf 112159514787864) (lf 7674737344151785357360) (lf 1138699)) (node (lf 1062944631225090188) (lf 8265123215508996046876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1026940568922259546) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 7305793433487435923464) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570224147) (lf 1026922976333217803) (lf 130857454780510) (lf 5570224147)) (node (lf 2039993) (lf 9150566939844758159404) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 765696606900404250) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 1044943974596919308) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 954848888546885656) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 9150485882748046737466) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338079) (lf 138001461477438) (lf 6510338079) (lf 6510338079)) (node (lf 3522857) (lf 828753601236353050) (lf 3522857) (lf 3522857))) (node (node (lf 1026915284114751620) (lf 1117018059967332376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 8412670172889455689804) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062977070778040484) (lf 1071939183813246984) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408225) (lf 936849888569327652) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 7674728330355460833316) (lf 155653)) (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013001) (lf 123158993305676) (lf 119311039013001) (lf 119311039013001)) (node (lf 1612353544697692230) (lf 1044919785072312328) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 1155211) (lf 123154362794008) (lf 1044953872617635888) (lf 1155211)) (node (lf 4228259887) (lf 8412724189696705167388) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 8486529217773582450784) (lf 16040730831) (lf 16040730831)) (node (lf 202317387923504) (lf 1044942874816839688) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1466515) (lf 918844284475113544) (lf 1466515) (lf 1466515)) (node (lf 34638576115755) (lf 8486529189186280128556) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769369) (lf 1130512368456482842) (lf 66526963769369) (lf 66526963769369)) (node (lf 25636552798) (lf 693636808134836246) (lf 25636552798) (lf 25636552798))) (node (node (lf 85837127663781805736280076) (lf 1116978477548142616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115943859833552900) (lf 8412634134196832010298) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025195679) (lf 138003206307928) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7305703371390492999706) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3285391) (lf 828759099599880230) (lf 1335435)) (node (lf 58827831877675) (lf 8264961085922410414108) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 9150611993433217990732) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 7231862342004387381256) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 130855172767814) (lf 6346382602072256233604)) (node (lf 401453) (lf 819749697295401004) (lf 401453) (lf 401453)) (node (lf 114912858317001) (lf 1130488177992351752) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 1071975467697504264) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 14228217940) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 16846225440) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 100062672109592) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 136351925076026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517664) (lf 1130514570432561222) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277119) (lf 101166210138144) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 7969876236634862157862) (lf 13221568645)) (node (lf 26941055131685) (lf 109961632350236) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 1008922871877861460) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093896) (lf 6494019600652427411464) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 837769595577647158) (lf 7969885260326791331908) (lf 1302663)) (node (lf 12416606373) (lf 900814490588217388) (lf 12416606373) (lf 12416606373)) (node (lf 5704933395) (lf 1130485979237498892) (lf 5704933395) (lf 5704933395)) (node (lf 136356019617974) (lf 101164465258508) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1261056276323049494) (lf 15301927012) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 17248542897) (lf 8412670160794827784246) (lf 17248542897) (lf 17248542897)) (node (lf 9224362949183415074970) (lf 1130511269750145062) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 7969849206241004863510) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1117002666804314136) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 8265060189303468556360) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859683) (lf 16846274792) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 972885277557686304) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 3506559) (lf 127555698245674) (lf 1122313)) (node (lf 130304007577771) (lf 8265096193911231774748) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 126459138850916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 891813890416492552) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 1044957172628963398) (lf 5436088337)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804051) (lf 1130500273559961622) (lf 14832804051) (lf 14832804051)) (node (lf 1153058409375531192) (lf 1044931879968833548) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073885339) (lf 123154631311456) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 14832853149) (lf 130853293170730) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8191327228716233981974) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 15301640216) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 8412697192288196706376) (lf 119310502125765) (lf 119310502125765)) (node (lf 13134604257418382180388) (lf 6124994647185017716744) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277145) (lf 7305658340891777351716) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 1071965573971755044) (lf 548899)) (node (lf 1035923583015338118) (lf 8043555121041219354652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 136353133035596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608643239) (lf 792708304429383688) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 774704906874748956) (lf 130854635896894) (lf 1155085)) (node (lf 11879702699) (lf 8486529180390187106332) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7969885227341442498568) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 954875280517398604) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 9150620983040286703660) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900403601361141784) (lf 138004279803930) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 210014640521278) (lf 7969687076654419230742) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14832345243) (lf 918828887084204056) (lf 14832345243) (lf 14832345243)) (node (lf 117111747289283) (lf 116560715481146) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 15973417077) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 127555698114586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1044931881713664038) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 7379535384781250838556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 119860995244116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8781695141208057757862) (lf 7969732104954111623176) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980775231620) (lf 1116978478555529244) (lf 999913478834339920) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 7822257251347178405932) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 1130496974085505032) (lf 114912724066449) (lf 114912724066449)) (node (lf 958565) (lf 6051207673089068548108) (lf 958565) (lf 958565))) (node (node (lf 10256632915856673923078) (lf 1008922874092453972) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228341807) (lf 8412616117599299239990) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 1130500274499485732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 6494019608349008805910) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 981886979388424216) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 981886980462428218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212113) (lf 138004682817606) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178821) (lf 792726996127137824) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3375485) (lf 1071967773129261094) (lf 1351813)) (node (lf 33538124898317) (lf 900805694495195164) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 1035944469642133588) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630362445917470794) (lf 7969759126551875895304) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 1695903) (lf 918834388870463542) (lf 7969930296323065118788) (lf 1695903)) (node (lf 12349489316) (lf 8043699245025388494892) (lf 12349489316) (lf 12349489316)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 7969732107153134878732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 15436177510) (lf 50029725442067) (lf 50029725442067)) (node (lf 17181425848) (lf 119858981978166) (lf 17181425848) (lf 17181425848)) (node (lf 6241869909) (lf 1130525563401519142) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7674728322658879438870) (lf 3227927) (lf 3227927))) (node (node (lf 3422904355) (lf 1008918473160097816) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 8043735289215570313288) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181459491) (lf 6272523563778688778248) (lf 7181459491) (lf 7181459491)) (node (lf 3178833) (lf 936857579513495584) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235328024) (lf 7969930282029413957674) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 136354877866086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 127555697967112) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 954865384912748602) (lf 8191327260602071187536) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 126455380754476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368581) (lf 1130517865746268182) (lf 14564368581) (lf 14564368581)) (node (lf 893021) (lf 972878683977744396) (lf 893021) (lf 893021))) (node (node (lf 120409073868947) (lf 125351439925259) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 7527172404258653405242) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 1130511270421233712) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 101165404782618) (lf 3277089) (lf 3277089))) (node (node (lf 11611185315) (lf 1026940568519524376) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035271) (lf 9150593976835685220424) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497681061) (lf 7010438362724686807048) (lf 130307497681061) (lf 130307497681061)) (node (lf 3440987) (lf 1044928583044513828) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 8191327236412815376420) (lf 1204357)) (node (lf 3288653861) (lf 774704904928591900) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443753096) (lf 981896876067078220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 135805324288199) (lf 909801896485847048) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000833945388945089052676) (lf 837755301926486044) (lf 972885284000301124) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 6863008545114027376684) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1117018059967381604) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 7969903241739952013320) (lf 2056439) (lf 2056439))) (node (node (lf 14295474323) (lf 1008918475777507404) (lf 14295474323) (lf 14295474323)) (node (lf 1126004372998078634) (lf 7822257256844736544822) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930389) (lf 138000520839200) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 891795194289324054) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1026915279751708696) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 8486457139288823463994) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051161) (lf 1130514569895690302) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391803) (lf 1044953871141240858) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 909828290939273254) (lf 2483101701)) (node (lf 102815948431523) (lf 8043618171436002656284) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 14227947604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835916005) (lf 828753600028393480) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187979) (lf 900814492802809900) (lf 127557845844056) (lf 1187979)) (node (lf 1532083) (lf 8412553061706957799468) (lf 1532083) (lf 1532083)) (node (lf 8265082710607389065360) (lf 1130511267736879112) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 7231799293808627335180) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 1117009264881107028) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819325111) (lf 112162400469046) (lf 12819325111) (lf 12819325111)) (node (lf 12765570287955624935450) (lf 1130517866685792292) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195149) (lf 7969786155846221561878) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 918844280247222296) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736546106405347334) (lf 1008908578226700346) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 123709890961617) (lf 1130525566220091472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162439) (lf 114361557975072) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3473789) (lf 1044953871946547238) (lf 73735)) (node (lf 33538124849165) (lf 8043699236229295472668) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 125358956118106) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7305703361494888349704) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 12214255627) (lf 1044957172494745668) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 918828889097732140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51132995625029) (lf 1130512367516958732) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185305) (lf 7453232280287582666764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85231410240267290920763402) (lf 16644137080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 12214681654) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 138001058709546) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 1071964473520586774) (lf 3490073) (lf 3490073))) (node (node (lf 12013838499) (lf 14227767320) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 9150539933640156676168) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 972891874627551264) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960357789828) (lf 109960223064088) (lf 130854233178160) (lf 109960357789828)) (node (lf 792728653582860428) (lf 126454307012636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 1008926170412744794) (lf 5436465223) (lf 5436465223)) (node (lf 16040902830) (lf 7674701293364533772296) (lf 16040902830) (lf 16040902830))) (node (node (lf 936845489248239752) (lf 981886982677020730) (lf 1044957173836922968) (lf 936845489248239752)) (node (lf 1515703) (lf 8412697176895033917484) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 137999044313114) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 7453340366678639755276) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 819740897712504856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 8265042167208377647162) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 6493992588950267789338) (lf 3260711) (lf 3260711))) (node (node (lf 15369347237) (lf 123152416636952) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 116561923440716) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474179749) (lf 7969669054559328321544) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277151) (lf 7969786163542802956324) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1071978768111484964) (lf 1204359)) (node (lf 162730942447652) (lf 7527091322972686172188) (lf 162730942447652) (lf 162730942447652)) (node (lf 58829979623499) (lf 1008918473831350348) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 127552475889672) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479126669) (lf 10470121500) (lf 936857586492899398) (lf 112710479126669)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 138002668888144) (lf 6510223437) (lf 6510223437)) (node (lf 2056419) (lf 8191291192222633558024) (lf 2056419) (lf 2056419))) (node (node (lf 1745053) (lf 1117004867103031372) (lf 1745053) (lf 1745053)) (node (lf 4094124077) (lf 8412553067204515938358) (lf 4094124077) (lf 4094124077)) (node (lf 123159866671304) (lf 138002265882656) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260675) (lf 6493992586751244533782) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 918834384642424856) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 123157785346106) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 138004280098878) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244349) (lf 972867685371379744) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 127555698212902) (lf 4630814725)) (node (lf 837765199746654346) (lf 837755299711893532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 7969741112153366380552) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 981879282806915079) (lf 15973810360) (lf 1695889)) (node (lf 12282388643) (lf 7822320301741961707564) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 1130522262853320712) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768329) (lf 14630469643) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292319) (lf 918834386655871030) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 1130500274633703462) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 972878684648833046) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 1008916274136809496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486189767) (lf 1116994970223198266) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564942040) (lf 130856380178520) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342663) (lf 15973416992) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 3383707) (lf 828759099868315690) (lf 1122439)) (node (lf 90673421238057828838834188) (lf 918820093004709916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 125359358771296) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 8191147077034557440008) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 1008906381418037302) (lf 8191291226307494019142) (lf 2214731785)) (node (lf 105015777091735) (lf 8265096202707324796972) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308436063486623812) (lf 1130488178931875862) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153058410315186392) (lf 7969759128750899150860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 102815008792731) (lf 1026940571136852058) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 9150566945342316298294) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 1130514568553513002) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 7674755344256643710998) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 1035944469373550616) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 126457259802696) (lf 48933166948361) (lf 48933166948361)) (node (lf 55531981545509) (lf 8190984947447971807240) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490133) (lf 127557845057568) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 116557561364504) (lf 7969885249331675054128) (lf 106507)) (node (lf 1062946280693858444) (lf 8412697168098940895260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 7453367386077380771848) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3422773267) (lf 102263910383674) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 1130496975293464602) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105565) (lf 1071967771384430604) (lf 2105565) (lf 2105565))) (node (node (lf 33537051025421) (lf 10469212184) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943860034904130) (lf 7822338323837052616762) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376087631) (lf 138001998348358) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 126450951569432) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 8486457149184428113996) (lf 128107668906181) (lf 128107668906181)) (node (lf 1044961022799544484) (lf 828747002958528520) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440993) (lf 999900283352629284) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 7674737337554715590692) (lf 548869)) (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035209) (lf 125358016593996) (lf 128107132035209) (lf 128107132035209)) (node (lf 1612353544697692198) (lf 1071941382836535304) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1269899) (lf 123154631229464) (lf 1071975470381858864) (lf 1269899)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1026943867457142880) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 1071964472581062664) (lf 958563) (lf 958563))) (node (node (lf 1728659) (lf 13422878792) (lf 1728659) (lf 1728659)) (node (lf 34638576050203) (lf 1026915280154820652) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 1130514567479771162) (lf 66526426767385) (lf 66526426767385)) (node (lf 25636552766) (lf 828747003898052630) (lf 25636552766) (lf 25636552766))) (node (node (lf 10478164998020038606860) (lf 819749693805658136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342723) (lf 8486421110491804434490) (lf 112713432342723) (lf 112713432342723)) (node (lf 123160269373646) (lf 122058139672670) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391789) (lf 7969786158045244817434) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3375473) (lf 7305703377987562766374) (lf 1597579)) (node (lf 32438747488291) (lf 8412535038512355262492) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416455883) (lf 1035940071595622476) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805189808295) (lf 7305649318299359805448) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 1035913685262712860) (lf 127556906319946) (lf 7526974222789667537028)) (node (lf 401425) (lf 9150404810258172526636) (lf 401425) (lf 401425)) (node (lf 123709085573325) (lf 137997836353544) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 1044957168468213768) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 1008922871206674439) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 16846274592) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7674593214670058078230) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 1116992771199516696) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 8265123232001670463546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600452128) (lf 1130517868967493702) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309887) (lf 972868784883023904) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155205) (lf 3506553) (lf 7674737338654227218470) (lf 1155205)) (node (lf 33538393350187) (lf 8043681221830785957916) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 9150593983432754987092) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080077512) (lf 828755799051681800) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433735) (lf 900819985864507399) (lf 8191246189211708604484) (lf 1433735)) (node (lf 1515699) (lf 9150485875051465343020) (lf 1515699) (lf 1515699)) (node (lf 14698586323) (lf 137998104789004) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 828752500785184780) (lf 2039929) (lf 2039929))) (node (node (lf 1261056276323049480) (lf 15435874311) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 17248493745) (lf 8486457137089800208438) (lf 17248493745) (lf 17248493745)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 1044939577221431318) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 954875276826345496) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 918844282260521032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6913040483) (lf 630578716770140168) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 999906875724562464) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1677795333) (lf 3539327) (lf 130854233129002) (lf 1677795333)) (node (lf 95119232770189) (lf 8412670146501176623132) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 15301689444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 936849886690279432) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 900822189384204346) (lf 130857454583878) (lf 5436219409)) (node (lf 135801968320663) (lf 119858310889516) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916741) (lf 1130507970141470742) (lf 14295916741) (lf 14295916741)) (node (lf 2056411) (lf 1071953477733056524) (lf 2056411) (lf 2056411))) (node (node (lf 102815008776339) (lf 1117015860944044039) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 138004682588202) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 1044953870872805398) (lf 3178785) (lf 3178785))) (node (node (lf 6778298403) (lf 15435874328) (lf 6778298403) (lf 6778298403)) (node (lf 128106595147973) (lf 981894677043822664) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132963) (lf 6272568599774962565128) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342681) (lf 7969741127546529169444) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 7969930278730879074340) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 8264916049926136627228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 8265123241897275113548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 135805726957799) (lf 101164196823048) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 24740957921293) (lf 774704907143184412) (lf 891820490707484740) (lf 24740957921293)) (node (lf 11879702695) (lf 1026906484061798428) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1117015860944126048) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 8191246156226359771144) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 1116987273641803820) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449987383320) (lf 138004682457114) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249018081) (lf 1044919786011836438) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345229) (lf 954857684640038936) (lf 14832345229) (lf 14832345229)) (node (lf 125907840311491) (lf 8043735281518988918842) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269275294) (lf 16846274744) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 7674737332057157451802) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 855785095410728998) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 7527109337371195686940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 123159530176596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076843046387410583718) (lf 1044925282630533128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 1116978478823964700) (lf 127557308973136) (lf 385055)) (node (lf 1466419) (lf 102266124582956) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1130500272620437512) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 6272568601973985820684) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 1026937269984591879) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 900819988146356278) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 828755799991205910) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 1026922976333217816) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 1130517869235929162) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195205) (lf 972874282441244704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3391869) (lf 7969930279830390702118) (lf 1613957)) (node (lf 59926403964941) (lf 9150485866255372320796) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 9150621005030519259220) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630362445917470762) (lf 8191120055436793167880) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 1695919) (lf 954863185621057590) (lf 1044949475913236548) (lf 1695919)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1130500272888872972) (lf 14698569875) (lf 14698569875)) (node (lf 206716307144792) (lf 8191093036038052151308) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738724379) (lf 1138794) (lf 50031738724379) (lf 50031738724379)) (node (lf 17181425840) (lf 123157516910646) (lf 17181425840) (lf 17181425840)) (node (lf 6241869901) (lf 130853024735270) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7969876227838769135638) (lf 3277079) (lf 3277079))) (node (node (lf 6644129827) (lf 1026932871938015256) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779)) (node (lf 3211601) (lf 972886377069330464) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79174032212100) (lf 100064618266648) (lf 1071975469979205674) (lf 79174032212100)) (node (lf 130304007577765) (lf 119857237147676) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 16643981418) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 130854232850440) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 12483354682) (lf 1044953874765119568) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 11543593004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804037) (lf 1130522263792844822) (lf 14832804037) (lf 14832804037)) (node (lf 892989) (lf 999900281742016524) (lf 892989) (lf 892989))) (node (node (lf 6862900449933387776138) (lf 125353654567012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 7822320309438543102010) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 855768595756744730) (lf 3326241) (lf 3326241))) (node (node (lf 125905692565667) (lf 1035947767908483096) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 1026930673317609544) (lf 114912455614601) (lf 114912455614601)) (node (lf 125909316706469) (lf 7231799291609604079624) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 1071950180808736804) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1044953871812329508) (lf 1335429)) (node (lf 2617548809) (lf 9150359765465805717532) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 936823494652723208) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017446539126980612) (lf 900805696709787676) (lf 999906881764573252) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 7379517379178834346028) (lf 12819226795) (lf 12819226795)) (node (lf 6510223439) (lf 1117019159479009382) (lf 6510223439) (lf 6510223439)) (node (lf 2023651) (lf 8191264170624869285896) (lf 2023651) (lf 2023651))) (node (node (lf 1745043) (lf 1008918476045942860) (lf 1745043) (lf 1745043)) (node (lf 1126004372998078618) (lf 102266795671606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136903762026697) (lf 16845832224) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 127553415413782) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 94565113888792) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 954865382698156090) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690051153) (lf 1130517868430622782) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473723) (lf 747687700647411744) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 936849888703545382) (lf 4630585349)) (node (lf 102816082649251) (lf 8264979100320919928860) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 136353669906516) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 7231871349203642138632) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187975) (lf 918828887084204039) (lf 130856380727384) (lf 1187975)) (node (lf 1466531) (lf 8486340038001930223660) (lf 1466531) (lf 1466531)) (node (lf 941365585509941392) (lf 1130512367248523272) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 7674521151578461880332) (lf 8121147447) (lf 8121147447))) (node (node (lf 100065692762246) (lf 1117009265149542484) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325103) (lf 8043699250522946633782) (lf 12819325103) (lf 12819325103)) (node (lf 12765561280206010400794) (lf 1130525563267301412) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244301) (lf 882806692101259286) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 954873077803057176) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 9150593969139103825978) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141302345441489) (lf 138004280246352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211591) (lf 118759604551712) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3506557) (lf 1071975469710770214) (lf 188423)) (node (lf 90673421238059478307651620) (lf 8265060165114212745244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 126458467762266) (lf 130305886871693) (lf 130305886871693)) (node (lf 893035) (lf 7453277314084833198088) (lf 893035) (lf 893035))) (node (node (lf 2214731789) (lf 12214951990) (lf 130857454567492) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 9150503889449974857772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133264076869) (lf 1130514566540247052) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956185273) (lf 1071947980174835724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590831888008332066826) (lf 1008926172627337306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 136351656640566) (lf 5033730115) (lf 5033730115)) (node (lf 6510321693) (lf 1130507971483648042) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 7674737329858134196246) (lf 3522841) (lf 3522841))) (node (node (lf 15235063971) (lf 981901273039798296) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 119860189937736) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 999913472794427424) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960827576454) (lf 109960491499544) (lf 7305793455477668479024) (lf 109960827576454)) (node (lf 1062946280693907620) (lf 10469851164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 7969849198544423469064) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 1008908580441292858) (lf 1071978771601145944) (lf 1204243)) (node (lf 16711622839) (lf 8486484153190006341676) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1130493676758532122) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 7969876222341210996748) (lf 2056429) (lf 2056429))) (node (node (lf 8043618172539877081226) (lf 837755296490422296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 8412616119798322495546) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338139) (lf 138004279984176) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 7305649328194964455450) (lf 3424553) (lf 3424553))) (node (node (lf 125905692565637) (lf 1035953265466703896) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 8043735291414593568844) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307497435301) (lf 8191029983444245594120) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 1044931881579446308) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 130857454305316) (lf 1335431)) (node (lf 162730271342600) (lf 7822239228152575868956) (lf 162730271342600) (lf 162730271342600)) (node (lf 58829979639883) (lf 9150593979034708475980) (lf 58829979639883) (lf 58829979639883)) (node (lf 127008828350631) (lf 130851010773000) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552868493) (lf 981870490002604060) (lf 972886383511928902) (lf 112711552868493)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 16846274677) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 1044949471886704648) (lf 2056403) (lf 2056403))) (node (node (lf 1745029) (lf 14227767303) (lf 1745029) (lf 1745029)) (node (lf 4094124061) (lf 837769593363054646) (lf 4094124061) (lf 4094124061)) (node (lf 136354476007636) (lf 138002668584992) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 954863182198259736) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 125356808634426) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332555735073) (lf 138004682752062) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277117) (lf 999889283538255904) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 130854233096230) (lf 9463472261)) (node (lf 837764100167843978) (lf 9150422815860589019164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458688581) (lf 9150566961834990714964) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355080093924) (lf 8191102041038283653128) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302667) (lf 94565113888779) (lf 7674737351848366751806) (lf 1302667)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130525561388253192) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 6493947545257412608012) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233367) (lf 14630871130) (lf 48930482233367) (lf 48930482233367)) (node (lf 860289795624386718) (lf 9150503894947532996662) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029675210) (lf 101166210785318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 999900282413105174) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164884652048) (lf 1026930672914726936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486173379) (lf 7822338331533634011208) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153045214564942032) (lf 138004280361054) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408201) (lf 127556100014112) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 3408255) (lf 7969786166841337839658) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 9150503880653881835548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 126458870415456) (lf 130306155323533) (lf 130306155323533)) (node (lf 893029) (lf 1044931879700398088) (lf 893029) (lf 893029))) (node (node (lf 3288473609) (lf 1026920779927552054) (lf 1044949476047454278) (lf 3288473609)) (node (lf 101717107859607) (lf 8412670155297269645356) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 137998775877654) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153058410315186360) (lf 1044928581433901068) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 119856096428122) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 15101305051) (lf 1130517867088445482) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 7969903249436533407766) (lf 3391773) (lf 3391773))) (node (node (lf 12013887651) (lf 116555346771992) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 13422641224) (lf 48933703852041) (lf 48933703852041)) (node (lf 13134604257418382426180) (lf 1071933686255026184) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3539285) (lf 130856379940896) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 196615) (lf 1044943977012838448) (lf 221195)) (node (lf 1433647) (lf 8486484144393913319452) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1035947768177016922) (lf 14027448523) (lf 14027448523)) (node (lf 24696946768) (lf 7674728314962298044424) (lf 24696946768) (lf 24696946768))) (node (node (lf 5570256915) (lf 1116994970222804999) (lf 5570256915) (lf 5570256915)) (node (lf 34638710399027) (lf 8486511174787770613804) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526426865689) (lf 1130500273828397082) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 1044949472155140108) (lf 1941725) (lf 1941725))) (node (node (lf 33537319477261) (lf 981870486713761816) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 112162668904506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087583) (lf 138002266783818) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 6494019610548032061466) (lf 3195179) (lf 3195179))) (node (node (lf 3691307043) (lf 136347495776280) (lf 3691307043) (lf 3691307043)) (node (lf 119310502109321) (lf 954875278302806092) (lf 119310502109321) (lf 119310502109321)) (node (lf 1062975421309026468) (lf 7231817306008113594376) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490145) (lf 127555698196516) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 7969885242734605287460) (lf 286739)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 126457528238156) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407277777123) (lf 738665108095631368) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 126452897726488) (lf 130857454403632) (lf 1400971)) (node (lf 4228243499) (lf 1008892085552283676) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 9150612004428334268512) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7453376393276635529224) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 981894679258415176) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051498) (lf 9150611975841031946284) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691792317210304249880) (lf 1130517866014703642) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 210014640521278) (lf 7010456384819777716246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10478164998020239958028) (lf 837764092583575576) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111478853827) (lf 918836585679126586) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708908190) (lf 138003608961118) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 909828290133966874) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3408241) (lf 7453277330577507614758) (lf 1335443)) (node (lf 58827831894059) (lf 819740901202378780) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 9150621000632472748108) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394310) (lf 7453223270889304653832) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 85770967531548) (lf 130855441203274) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 7379535393577343860780) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 1130493675550572552) (lf 123709085573321) (lf 123709085573321)) (node (lf 1126035161941164210) (lf 130857454075912) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 84022336846697872777953286) (lf 1008922873824018516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148511) (lf 8043681236124437119030) (lf 34638576148511) (lf 34638576148511)) (node (lf 52233044189259) (lf 1130494776941264932) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 7969741119849947774998) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 900822184887795736) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 8412697184591615311930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944727638820388896) (lf 1130525565549002822) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3350935) (lf 999890383049900064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7969885243834116915238) (lf 11074117765)) (node (lf 26941055131661) (lf 8265042150715703230492) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 1026937270387376212) (lf 51132458639373) (lf 51132458639373)) (node (lf 59930564976683) (lf 7231889363602151653384) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695879) (lf 900819985864507403) (lf 1044943978355015748) (lf 1695879)) (node (lf 1466533) (lf 7822338316140471222316) (lf 1466533) (lf 1466533)) (node (lf 14295916739) (lf 1130493675819008012) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7231862344203410636812) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 12752191664) (lf 954863183674900534) (lf 12752191664) (lf 12752191664)) (node (lf 1810525) (lf 1130514568285077542) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 13690830872) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 9150503904843137646664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 127556502716448) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1677860873) (lf 94567060045835) (lf 1071961176327831594) (lf 1677860873)) (node (lf 130303739125925) (lf 8486457122796149047324) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 136354743648356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 972878683709308936) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 918836587893719098) (lf 1044953874362466378) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 1130512368188047382) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 882806691430170636) (lf 2056379) (lf 2056379))) (node (node (lf 120407194820755) (lf 1117015861950873696) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 101166881873968) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 1071975468637028374) (lf 3211553) (lf 3211553))) (node (node (lf 6778363941) (lf 868376) (lf 6778363941) (lf 6778363941)) (node (lf 110514274869385) (lf 9150566955237920948296) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474425541) (lf 6493929528659879837704) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 1044926384021225508) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1044949473765752868) (lf 1106053)) (node (lf 1035927981531652230) (lf 8412490002516081475612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 8412697194487219961932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407277777095) (lf 882780298318970888) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 819740903148535836) (lf 909834889216999492) (lf 42334217805837)) (node (lf 12819243183) (lf 1035913683316555804) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1035953265735155812) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 1044943974328483848) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 13691347020) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 7379535399074901999670) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297449857048) (lf 137999715434528) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2105593) (lf 101165136347158) (lf 2105593) (lf 2105593))) (node (node (lf 120956816408716) (lf 11543085080) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 8265096210403906191418) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610177917086) (lf 1130511271360757822) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 1044943975536443418) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3506545) (lf 882806693175001126) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 7822257242551085383708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 125358553464916) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870068535266164902) (lf 1071946880394756104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647215) (lf 837764092583575559) (lf 130855843856464) (lf 647215)) (node (lf 3959873587) (lf 8043618180232095678508) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 138001058430984) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 6493929530858903093260) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1026937272601968724) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 9150485880549023481910) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625001034) (lf 1130507971080994852) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326217) (lf 7969759134248457289750) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 102261695397912) (lf 14966579351) (lf 14966579351)) (node (lf 12027628456416746422278) (lf 8412724206189379584058) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141302345490649) (lf 1130525565817438282) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227973) (lf 107764488110112) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 1044949473899970598) (lf 13221798021)) (node (lf 33538393350181) (lf 7822338307344378200092) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 1117009263874359380) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630362445917274154) (lf 1071950178929688584) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 7600842271574581133446) (lf 954863185889493046) (lf 8191327254005001420868) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 8412634126500250615852) (lf 34638307581975) (lf 34638307581975)) (node (lf 981901281160872082) (lf 138001058463756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775456473) (lf 1044925282898968588) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (node (lf 17181376688) (lf 125356540198966) (lf 17181376688) (lf 17181376688)) (node (lf 6241869853) (lf 138004682555430) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 8191237156723686408214) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 112157300195352) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 8412670170690432434248) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 828739306377019400) (lf 15369789635) (lf 15369789635)) (node (lf 3244369) (lf 999907975236206624) (lf 3244369) (lf 3244369)))) (node (node (node (lf 900799099506311300) (lf 100064886702104) (lf 972878686393663536) (lf 900799099506311300)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 130307430383788) (lf 7231979435594699227144) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14026940553) (lf 12483387450) (lf 1071975472529342544) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 136350985551916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217476) (lf 1130525562327777302) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 761917) (lf 127555697999884) (lf 761917) (lf 761917))) (node (node (lf 8043492070650799079562) (lf 136348770959466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 109963645616186) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 999883785980084250) (lf 3211559) (lf 3211559))) (node (node (lf 15369281699) (lf 119853881704472) (lf 15369281699) (lf 15369281699)) (node (lf 128107668906183) (lf 9150611991234194735176) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307766132933) (lf 7305586267904576503816) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490139) (lf 7305703376888051138596) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1071975469576552484) (lf 1597573)) (node (lf 3288653833) (lf 6863008536317934354460) (lf 3288653833) (lf 3288653833)) (node (lf 50033081294923) (lf 8412724216084984234060) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608413863) (lf 972852292208558088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136398098442) (lf 918820095219302428) (lf 127556503666756) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 7527091331768779194412) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 137999045009434) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1044946173351772168) (lf 2023635) (lf 2023635))) (node (node (lf 1286277) (lf 112159515033676) (lf 1286277) (lf 1286277)) (node (lf 1126004372998013082) (lf 8043618185729653817398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904298930377) (lf 138001460477984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 130851950297110) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 1116987273641295896) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 9150539925943575281722) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 1130522266477199422) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 792723697592205344) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 972878685722574886) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 8412553052910864777244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915977) (lf 7305658325498614562824) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302673) (lf 918828887084204043) (lf 127558248497246) (lf 1302673)) (node (lf 1466515) (lf 837764095804915756) (lf 1466515) (lf 1466515)) (node (lf 1008921229322190992) (lf 1130514566271811592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974951) (lf 6051225687487578062860) (lf 974951) (lf 974951))) (node (node (lf 100066162565254) (lf 14630469639) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819325087) (lf 8265060179407863906358) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 138004682539044) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 53328528744465) (lf 13422362648) (lf 53328528744465) (lf 53328528744465)) (node (lf 113812943986883) (lf 1035930175990972474) (lf 113812943986883) (lf 113812943986883)) (node (lf 9445746397716005191888) (lf 138004682899536) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227975) (lf 122058139484192) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3539325) (lf 1044957170481479718) (lf 319495)) (node (lf 90673421184014633310388236) (lf 8412634117704157593628) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301381) (lf 14630600794) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742821) (lf 7674638242969750470664) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 981884783385329718) (lf 1071967775276744774) (lf 3288473613)) (node (lf 101717107957927) (lf 116559775957036) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 1130517865075179532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956054201) (lf 828755799320117260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590957989897477251082) (lf 1026940568519524359) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 8412697182392592056374) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 1130511270018580522) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 7969885235038023893014) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 1008922871206674456) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 123158724870216) (lf 48933703852101) (lf 48933703852101)) (node (lf 1035953273856082082) (lf 7674476113383164837896) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 127557308121120) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576452) (lf 112159246352408) (lf 7969876242132420296752) (lf 109960827576452)) (node (lf 1062946280693907596) (lf 136349911810076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8486529214475047567450) (lf 5302214727) (lf 5302214727)) (node (lf 16040706222) (lf 1044939576281907208) (lf 16040706222) (lf 16040706222))) (node (node (lf 1812127763) (lf 1026922976333217799) (lf 130857454731352) (lf 1812127763)) (node (lf 16711622839) (lf 981879283881033772) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 1130494776270176282) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 7674737324360576057356) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 900805692213133336) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 900822187169611834) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338127) (lf 138004682637360) (lf 6510338127) (lf 6510338127)) (node (lf 3457321) (lf 7969732114849716273178) (lf 3457321) (lf 3457321))) (node (node (lf 15369281669) (lf 125351439925272) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035269) (lf 8265096220299510841420) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062977070778040516) (lf 1044917586049024008) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375457) (lf 891813892295540772) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 828755801064947750) (lf 1597575)) (node (lf 162730942431240) (lf 100066027552796) (lf 162730942431240) (lf 162730942431240)) (node (lf 58829979607107) (lf 8486529206778466173004) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805726941383) (lf 6272631650169745866760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 1008892087766876188) (lf 999907981276201030) (lf 112711552835717)) (node (lf 1450033) (lf 8412535047308448284716) (lf 1450033) (lf 1450033)) (node (lf 6510223377) (lf 1130480481410842632) (lf 6510223377) (lf 6510223377)) (node (lf 2056371) (lf 8191327221019652587528) (lf 2056371) (lf 2056371))) (node (node (lf 116558702723204) (lf 14228185172) (lf 116558702723204) (lf 116558702723204)) (node (lf 4094009373) (lf 9150422830154240180278) (lf 4094009373) (lf 4094009373)) (node (lf 136354006204616) (lf 138003205521440) (lf 136354006204616) (lf 136354006204616)) (node (lf 3482023) (lf 7969732112650693017622) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 12214255640) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 126456320278586) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332287299617) (lf 1130512371275055172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309885) (lf 127554354970656) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1122437) (lf 3424633) (lf 7305793449980110340134) (lf 1122437)) (node (lf 837765199679471754) (lf 7527172387765978988572) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 8412724220483030745172) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 1044926382142177288) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433739) (lf 94567328989228) (lf 7969930293024530235454) (lf 1433739)) (node (lf 12550824099) (lf 8043681230626878980140) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 138004279656456) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 15033491552) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819308721) (lf 116560447045686) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029675162) (lf 138001058676774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 127555698081814) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884619280) (lf 1035937872303685656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 927851487757353094) (lf 112163608428616) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1153045214564909264) (lf 130856782831710) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162443) (lf 891820483057057824) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1044931881982099498) (lf 1368199)) (node (lf 97318390292645) (lf 116558702215196) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 15033253984) (lf 121509793800333) (lf 121509793800333)) (node (lf 893005) (lf 855785093397463048) (lf 893005) (lf 893005))) (node (node (lf 5435957257) (lf 1035927979182309430) (lf 8191327255104513048646) (lf 5435957257)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262711230532) (lf 1130493676490096662) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153058410315055288) (lf 828759097855049740) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102814874558611) (lf 1117012563684425818) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 1130525563669954602) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7969930271034297679894) (lf 3440925) (lf 3440925))) (node (node (lf 15235113123) (lf 14630469656) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 136352864600136) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13134604257418382426148) (lf 5682272789415183171592) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178841) (lf 15973810208) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 1105944) (lf 7969930285327948841008) (lf 352267)) (node (lf 3288719403) (lf 981870487788011548) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 9150621008329054142554) (lf 14027448519) (lf 14027448519)) (node (lf 24696946736) (lf 7969876220142187741192) (lf 24696946736) (lf 24696946736))) (node (node (lf 1237139) (lf 1116994971498381370) (lf 1237139) (lf 1237139)) (node (lf 34638710399019) (lf 1008900881645305900) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526963769417) (lf 138001058578458) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754267504860) (lf 1044953870201716748) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 51129505521677) (lf 1008892084880637976) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 8043699252721969889338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756454942) (lf 138002669437008) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 828755800259641370) (lf 3244331) (lf 3244331))) (node (node (lf 3691372583) (lf 6715389547731715719196) (lf 3691372583) (lf 3691372583)) (node (lf 128106595131529) (lf 9150539935839179931724) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070777794724) (lf 7305604282303086018568) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3514795) (lf 130854233079844) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486e02a8d5f2436068c096526b807e498a930d26106790b6e37381ad05b60cf2934c2191a4d48b6073922ca4cf0a7433b5265820247aa8e6c0b7017a4732931c05b00da02ec33b51db80ba06b48ed5243a3520a749219261819619da921d1a9053a1b9c921525f820246ba921c2f3067934a69218cdb032633723bdc8470ef5331e6948cc7199545ae020916aa4bb06c42c7525b8dca356c8b48d58a4b300c404952578426085c6534d2984a2091c69452558ed2494e41c872a826f017409b52518dca32dc8b48cb4a49f0174098c1ad05b604c2926c0e700d9492e09d81b8a4930154058921302591e4642d8790a48f032c19e524581c203746525243832a066c6794cc78486331a920c8490e65449634886f1224a20c291fc8590e0d48f6354919b10b31bc48928858a4774414401523981d648de02380a2a46b1dbc424877ca467122c9115231832605e40588093245f1cec4238730a45b020c01e80a2a3cb11f48f2471d8f7602c438e87448e331c64915c73f016148a641c87b6a44f015c02c8d44a3cb020c37291e4a44b0d5c1da52238dca163a910c027047d487e6b791691ad9474e04291d2a43b45a46d3521b81ea03dc8f58cfaa28701048a15219807e01b290bd2130161484690880b0a42b20e43a552138e9620e439f52118e824574093520f8336067c677520380fa01fc67d51ef908e1d1a8f4c29900be0b64104475b90461d6a8f1c6f3069d46a637a86e723c6480c04191a923de0a648f4827503ae08fa906c1c700fe116c2278da11b6200ec1aa800ca40f1ecc3b251efa35234dc90191ef1a9e0854660803d229146a690191e304d635dc02391ef2352353c10b9206a353017c14c81cf23520822905c19b024d482610b8d76a40f4524660520590921d5a901d1e323d21bd4373827704f6021c14a9200a3df478c37a86e7016602e415491ef04ee09ec900c1d1047d47be8f182a91aee470c37980e7069e47bc66051ff8dca45a4229844f1b5636846db8353079647ec6e091fd890e163a3d9c8470f6547ee2398059033e47e6058873f0e321edc1d751f790921cf28f1d1e31b1947d63b281baa36f1bcc8db51f38372474605891d10ec947c637386e502e302140b851cfa39e05e40418cd8a3df0b648f6c2171a9d47ae0d491ae826303fc09851e78e8e211c39351e3a3c6479c6b2833f1aee090c1648d36a3c71b9c8f18d8d05e6471c19e80b923d9478e8f191eaa3db0a641478d4f1aee085c1098cc11a6e010403651eb8dca2b928f4c33f1b19479e37391d7810e475a8f2c44f085d454e0449152a3c71bdc37986e5016e02f406581b1035237046868d250aea14b48e78db1085e2824573818f089e16f28f0c03d00d9477e42e91dd909e206a8edc2db0261476607482aaa3a71b9c37291d2a3af0a5411d51d587fa01ca8e9c10702e94746423873aa39f05dc0bc8cd9239b011405151cb8dca11ec23c91c99b5645a46d851c78dce030c062833ca38b46ec69b51c38dce470605b91bf81720cf28dec05f053246ee0e7820880e7016c03951b980be0a640e7820a9057218433f871f8e3e20aa8dbc0ed069d46d63588705220e1b1a037c04300dd46ce37b869d072e13ba8d8c49308c546be37386e5235b02140ba51ab8916163a884c6b1221146a616c8d8ca34f13fc24e87faa34b0e443c7c56b09dd1c8e391878e83b707640ed86a6a34718dc36d46cb89b21f6c36587218e4221128d0c555036a168a8cfc09b08d906060a68180a33b20ec392c72510b2466e3588706a32f1afc8cb51998d7e1c3c8cbc2f70dbd46560e9802ca327074402381f8a3231ae4383478b90b61e2a8c7c0cd0b1946362d0918b8faa213c3fc51898ac21bfa41ac8350d21461e3af87d790821f5a3a9c7210ea5461602581f8a3071f4c3f3c85b0fcd46063738315062e0afc11c517f8d4e45f601380290bad45ee2b7809b031d45e634d912aa2ef0a4c11c51758e0619f442c885b10491fee36385a1097720fc42087fa896312c405d84baa2e717dc37e84eea2e3004c01483a2a2df0c5418c808703a20a5411c516d80b603b4036516b80b6101c0395169811212141b08432a2cf1c3437143198dce0c628b2c48b035e161a8b1c3d11d1d458603083bea2bf1ee48aec8230e99182630486130d4d456e15982caa2b30304063802ca2af1bc4403884110a1074e0e981d50d4d45560308485077d454e2438432a2a3123c067514f820a133a8a6c56708d1452e38786e28dc31af4370514980b601b28a3c0ff023d45162b3846ca287016c2028070a283145c371513f8cda1bfa89ec481097144ee322863f0d7a1b7c37986a6a273016c89bc3ff00e144d61488678a26716c42d586fea26332dc2968cbc8b1302241ad91308b0b1624065858480df016c07783f900dd44c6225847d085544be0fb81ef005944b635a85030d9544ae2b786fea25314bc893c6f10fce449642d884aa2470a5c11d512183ae08da88fc6590836193a88ec6a90d92177c88dc83d100b213c40251198de21e1c4168852a22f1a7488ac66d2227159c37f51118d4a1a5c0d381a905d5443e2a6841b0a6944362a48530a217129c25780cea2131b2438291079076441642d8858a207043c0b751018d521ad436550ff898e1324016421183ae0a4c10850fd8402086a363c6a90d8d43ee24c849d1839) (ReplayFast.packedGroup 6 0x3240d9c677235100be09d80db198a0644029802f0366085c3958d011ad203dc953927d0e8e05dc0bc88471b2e3344393806b246e00cc697472b836600bc66280cb01924a3c0c8813b0512085406580c900a61bcc953874b10721e841a683310cee0c1468741b3805e048466281b302760644064805319ee350407b92a70e5649f43a58cc902ee20e43d091cd24b234e41438305066100be01792c8a4ff032c0648676a4b34ad413292691a751cae6628cf700fa04ec06d8191019202f4373817903720efc3b58305104634e439b823b048200c404843bf81ee01f495e8152805f331409d80db0322014c1678d0101ee00bc0bb81b90ed220e43a58128805f0b3c92c81211b2e00bc1df8031006633446979237042e4afa1dfccc51a0203dc03e8121036604ec06d80cb018602f402986f70dca1bcc0358727108e1c4c0068351086616146c985c106aa0d5c6c78d9107c60efa017cd97198a340407b807d024206cc09d80db019602f402986e5005e01ac39388470e2600341a884330b0a364c2c8872a805f02dc05e802f006200d466892c71b1d1cae6628d0100fa036c0c8805300d61c9c395884710721c4c3b4800d03760d549658d8ea4b3032405e86e70386072493f4d97824233140d986e507924b0c6ca92591b1e0f6c6cb85ad0b0949666628d0101ee01f409d80db0322032c05b805302521d1c42387310eca4b2c0dd8591096610d422d925919a14b2e05b80bd02f2334402292c788b60292961c3c90196030c1e983d91b22363c1ac83bea57b1b943ab88490ece06ec941c5910b0936f6300867a9a1f35948f48d36998b4b2c0d580cb01924abc95e8941258e33124a0c6f70de601fc03d80811a22332c6ad91e50b7a35742cd8940998b331495792d0998b4a0c0d48191017a014c37286e7258a36f409d8d151a2e33141438031020202c40b9873b02ee211c398809104920b246875279850e09fc6b44dbd8352064406580c900a64b146de80b1050e4b0a6decdbd2506064402992d30e7d331693c8cc4a58b032c06492c4a5a720e43a5812aa57b06ac06580c90cee3702922c0cb019211dc6d38dc123e7188c33d4dbda3e606ac9228d4b1b7a4af46e051f3a3e64b2e92292c98196032433b8d4ea3e7032c06491f3258f19dc8e551f3835247cc6ce92bd1b3547ce95791f31ac24af46b251f3a3e61edc41c873f0322032c064805300fe0a1c05892c581b64b1a8f9d2c5255e0b3494181a90322032c06480c3017a014c37286e70412009c0158173086605dc68d8d931ab6036c09d807f050e47ca962c2cd2589471616680c901864712962c0c90186014c1078601244a4b046d586171b854b063118da9257b032c06486110cf54916941806325924af406d92451a254af696492c50356064406580c900a6085c10a8d131a564af4411874d0ed64b02964c2152596032c06492c925a619dc69b52d3a3d24b4606580c90cee3592967c8230f454b3668891e91a1d4b2e05b80c901b6034c6878cc504d60aaa964d2c50356064406580c900a64af4411874d0ed64b04963c6771a494b060c880bd00a61b94373813b024e06e407a92c0a58b06a406580c925060b3c961c6771b394a0e0649282a58305dc0b952bf9ad20b3c67152bd850a072403f87410ee602c410186010cf64aee8e58dc0a4030a3c93d51f7801a02c48fb87148f071fd43c14d2b8dce34ac6a88087240147a60e891e8a57301740d781328f5f20e43d752b78f4e1eea95ac0830dce098411d52b3852219da917d22f016147c60c891f11a514ac66a883051ad14abe0439294a3d31b9c043825f047933b60e791e899bb337467652ad860a054a955c05301a6024403592a9a4a61cd2953c0f7024d4a961828228a377017c8dd52a398ee106c60f52a180fe08a267ac6a919e94a563739294a53f21743c9c84f0f2549f602980db032a06e409392150ed149ae09886f324fa33f49358ca3042e33fc67b929b85b20d32935c05b007e01b405c926b1a194a0602d9280a4fb49f4098869f0d264a6c94ec2f305d54a6e098869f0d264a6c17982e8a53704c416e8cfea5331f4494bc7a70e7148de04180e904d648da94ac1d7052608fa941d1d325054a4e1468208a38f1b2468fc6f1107a213c4264777905a1dda098c131238e0ca45a94cdd9a3e33740a08ca09a3f04fc09e8ca499db33b468f813b19754a4605b80c324314a3e33b8d0ca51b0a44921528b81924a0e065867719e1471e3738ba08d971aa425f84fd0a961b2a390c7210fb546ee14691ba99eb1ac43644131a5060b2434f82cb026249948e3833f19ea33f410991a919ee342c14e8611041d04c634f82cb1a02021408091af018604c44f3528990ba1fa642787e8a50f0fac25a4131a50e34048e1813119e604ec90c8ca2a50f1b94373810124ca05cc8d79287022e02dc68b806d027632c2941d2831af120fe420883e8e871d0c05852879a02474c67241318262499466d5285a3a633fa3eac84f0fa94a0e9328cfea50303b490c527f847e355293ec33f19fd49ee0d4833ca3a7069c8e95279810a1b943738101031205ca93bc2af06520c2293ac29d2487120c33b4d2da352490c14e92751a7e084c10b8d2d195e01049315131a262328a93ac29d248619cc3088d88a4e7123c33b52718906033a937c27f050234e2936c48f0b15)) (q (ReplayFast.packedGroup 6 0x44923accd45042e35b21dfcd6f042e351a112d243029f053c37b86f30dce15d42de8b9a82a31b9c043823f003a1bd43738087047608fc06781d12419053e0a68151044a053c1df829d19ce36621dfccef005e1b9c6738d99067a0b3493e8d20829f05340a7807d00a61d6468c849323c609f4148829d052e0efc6aa87a11ad2034c0188247248b48bc0484d35803e033a68cc75900fa1bdc37286f51a6a0224244842f08660d441ad846d0116478c13e829d077e346497351e3a46234d63ac852d044a05440a6802f0dce105c6c9829d067a0b3493e8d1a8eb314b437286e7060a1d6400e8019003e0314063823f25a508961128ce71b320a7416dc2db1b0d339e37383051abe021c94a82970e6708fc69a8d4a844b01743ac822525ce0a74922422580ba1d642968151029a053c03e80530dca11ec8f18ce70926120c93a83bf1b26034c0188089085e10cc21a835101261cd4399883910921c5c39e800d044a02c2673c52d00ba1d6437b86e50dea339c0448489085e10cc1a8835b08da022c922827d053a34c41df52458a5a339c918c4890ced339e6c9829d19cd478e8f18483239e499c6aa51e380ba00bc37b86e50dea48c40448489085e47ec2198d5506b60a7416d846d019e03a48f152319ab6364c14a8ce785b635f23acc52d0dce0c14673925b010e4a5414b823f03a247ec3ac520d81d609ea8fdc6e7010e0a5c11f802b0dca122421947598eb2351a673c30508f614b403e80530dca339c2498483239e356c68880af011210bc06d8031086a48c413e8676a39f120c8e2c2970ced339e296802f0dee1b9437a86e7198a0224244842f086600ac1a8835b08da022c6738d31015e0a5c11f4d3180fa346606f83d323f5339e373827d0506033c11f80e91aa133163738d5b010e4a5414b823f1a8e07443acc2151a611cae66c91e51b6d10662968dc0877f36646ca8cd10a5a4a2a057cd5f1996357429691e51ab500be962802f198a032c06492d5015e340c8f992d8815f064467381b1035e49fc05783bf25d502be93f8ce7035e06c405792d5198a00bc95792030322014c37286e71a321cac6788d9d01ee0c145d581590eb234948e4883902f204ec23884190e2e1d2c66c92a71b6e2dfc90691c48e57346493f80c9019600bc96a8ce703621cac0578cc5255e480c0c880b700a602c439e88490eae1df43bf4d19a4fe4baa673c02f19ce49fc06480cb25aa46a43954ce7a4fe00bc96a9245015e331495792030322014c05891a90e7a21243be87572406064467381571aca0c146ce4ce7832202dc6b2877f9a4a36748e783050482056400382288e8b1d14058441799de14b467440afa5aa00bc0c880cb01924ba40d881af015e1dfc20b91f3077f36741828cf1077e349220bc1af03624b54662802f255e480c0c88d1919ce105c09d92bc8eff4abc6ac91f31ac91cae39582871b2247cc6ce472ba55e35546ac91f325ad105e6738d591b2203dc95640af8e5649fc692802f255e4b546b292c9198a480c05b805302f202bc0a5814d0dce47248e78cd908e2107420b824104d636dc5c3822d1a6e48343bf88390e2d1cae97481b1005e4abc960872b19874b5c6ce472ba5d24b04662802f255e480c0c8805301621cec39e884710921d943be8d25029a05dc0d792c9198a00bc957920303221b940bc872b027616142c881be8e57330c91b872aa5d700bc965d2af1ac94b0696a802f01960324960867aa48b032c06486e50cee472c6d3924525954ba696a927f1b8214b48e4c6e523914b9e3728d911b3245a42968d92a4b7496c2968d5ea5ab49fc8d492d524fe3672972c4eb0a45337e21a842e8e5733846618cdf239a071c39552dd80a604ec09452d5805e4abc93f8d6524fe4b64662802f255e480c96a819100a64b5c058873d10921df418292dd0452090497252dda4fe4b641828cc5005e4abc90192d50322014c96b80b10e82208c3d180c90186070c95792d725ba0822972d2c925c702dc06482aaa5c3014c058874110461e8c39f88390f6e0f3c1a983b125bf180410792dd859a0cc296dc01504154b666628d0ca5af0a1c6b252d5a4fe0eb401792af198a064423d8473257e34346b291a91b8236dc8f28d9d035e33641828d2519e205e41dfc13b077d4b4e2198d5aa5a3494c3e752cd863e449220fc287060a00240058159083e08ba965d1691b5d4b2606580c90cee46a4963c6f3069949f609d927ca58704ec95352bf9b5611dc6d8528f8e7602c2945d1e51b25496693c82831aa900be06580c90cee00ba6bacd750c1e35b290ec30517491e86372847908f6364c8b48d90805f00bc0d687a119e7353c1448d9c8f4333cc01781ad0f42032405e86e71a9e34946ce8dc1243a359411f81d1042a34da90eccc51a1a01f40c88053239602c439e88490efa1d5c06580b7017a1b9418281c9045209048e7815302ae0024001852d1b6245a421784331b5610d41ad92311b4233641e791e523f636da6cbd21d1b5d34d60e882151a6934ae10a8d2a9a5f33dc10b8cfc99e7036c692402f805e4a2a3d0c02f035e4a2a017c02f259234bc6628cf3042a085c16782890322032c06480531a264b340e4830506621e8441c8771040636f46924d2f805e345c01792c9042e345419f8d129067213c41986908e8f0724182872b848208a2017c02f0196) (q (ReplayFast.packedGroup 6 0x11c495991c88f771cec01786e50f76163a6cbc0870516033a217c089085d1eee39d848f19e6123c063807d033a014c058873d10921d5c057802f1a1e0c140ac80f501ee04cc678473b8e761eec6a2d2b3198d334e372847508e2365a3ddc73b2566349239dc7bb0e7636442468cc68e7711bc3dd80af00fa014c0ce873b19e602c43a3c73d10921df43ab819d00fa4724687841f0e7a21243e08757033a11bc05d80c1015e01f48e48d0f08420c1421a84370876055c6d08cd902ee0124052473b833a11bc06680c100fa1b9c244848d1b46351414480b10e761cf442388490e621d5c3be87c10e8e1084002841f1ab2053c11d8cd3048202523a3c2890176030403e8435086e10ec6cf8cd3029e01246ac8747014d1eee3dd92b3198e1eec9598cf307a611cc03e8053033a02c439f88390f6e4b02692c4930de61bdc2de80af0dca1b9c6e08d251a1e166c90e52c1875e0d441ab928b1b611eee3dd8d991a82067c66380cd08e602bc03e80530912364c1ab8cc5252f1c6416d4cc58f6a1edc42488390f821cfc21080b108760a14668814f1aa91eee239807d00a606743dd8cf301621cfc41c87b70e7a21243ab819d07a611cc057807d00a60ebc0048159060a343a3ddc489033a033406083d308e601f402986e7258202c41438289198a34e41ab814f04760ebc66482410f7610ec94b8d42a583014c39e873f109220e43ab87b7256a0eba95ec0c701fe04ca95ac19d015e01f4004835702b20c146625213a4ce331a116c0b1242604a2057c0af0dca00bc116858ea55b19dc14e8ce69a53051c37381931a52345c953c2e306794a2e3729283811210ca93ec2171a89483610b8d48845b08b405791f3891e331a116c22d01b6037468991f32419496e02f828d019d48369598d24a413335c0a78d5ca3ff35940a78cd8a3e708b406f8d73015d479669891c8845b1b94057802f23fa08b28e2c3d9094136be04486e508660d6c00f842f0dea0a3469a80cf01d24512116c0af005e1b94116846f0b1d35d614d91f299bf49540df422d845a337a6b5c28d0ced337e37280af005e337c2c74d578ce2085c6ba4cdf8916123c6d5422f81760334155422d815e08bc1168db1077f123c698422d815e00bc3728d57045908be66f822f077d206e40d884f10ba1c0a66fc0af1b5e0a3411692731b6108b602f8cdf050e01f40ce805301621cfc41c87b70e7a21243be873b108e1f2c18280af005e1b943738d9d05b635ac3008435083610ec96d88fb045a163c12080bb091e029c66c4daf815e08bc3958db0845f337c143807d033a014c058873d10921df439d88470f960c140578d9d005e1b946b5841b045e163c0e4848f1a9d367601786e50b1e35ce240848f1b6d35ae37283d3250612826abc0cd0b1d337e0578cdf1aca021c94a8d4f2412343e6b28087252a353c10a8d0e99bf123c66f8d31853619da66fc48f0e5647148f14ccd999a368c6ac8471239e3692666c47708e6356c8e78dac8eb30a0c1448d3a8e57123c959414f85164ad2057c14f1b8202bc0a787591aae331c0cf807d19be0a346668cdf051a1caa66fcd6b050e35cc395d1cb050e014c058873f10721edc39d88470f961cc437291691b5635dc69880890dca1cac6db824708fa337c6a14d73805e34d48e5805301621cfc41c87b70e76211c3e586e522d236ac6988db69aaf053c3ac8d5701121b94066843306b60d4413e91692396067c03e80531ae635ac0584d738e7e20e43db91cb00a636ac6d083cf075d355e0a78d57198d34d604486e51a69355e0a78759015e067c03e8d571ad7034c06f872a9aaf0a1c8e5805301621cec39f884710721f2c3db8d6f0dca45a46d58089239600bc6988db71a6b11f40788d35086534c602983d301121b942ba83af09420d4421a8430815f053c0578cc699cf350410b8d68998f46a46ce40af8eb202240a791cb033e01f402986e50dea339c066827d085e10cc21a802b002e0d441ad8d6b255e0a3492d8d571aa234c401a83cf01ba02bc058808b0e7609dc42387310f5602541bf8cc70bb207e26b5cce71ad60a2c6b94ccd81ba037c66691e51ae135ce0a78d6fa412353a6b5c14f1ac9339e3ac814f1ad64b2c6734d6b811200bc37380d101ba034c06f80af047e0074067847d1ae24ad466b4ce7829e0c8c67987592396067c03e805301621cec423873119cd350e018809499cf022403e802f0dca1b9c6b2823b047e090401581d1086234dc21a91ff0066025466c4759829e14b46d84225842e35f419f8d6e829f053c1128759246108960a787592486053c112875985220a6c3a6cd73042e352a112c2250ced0b6e238805306ae0b6a399c05305b70f4c1d84225829e36bc6d980c1091a369c3ac8d99044a357c39982db241d1cce373802f067a0f4c0a78daf06ae11c40298733059a36bc23880df00fa014c3db87b91072208c39f874d01620a146a582e31a424b0c20b4759829e12346d383d306ae030423880df00fa014c0ce82251abe0a1c058873f10721edc399c3b10e33180433942258dce4a54399414f829e089414d829104fa033405f852d033e01f43728ce722d210bc8f2844b08660d4466686710c021d64029847b0e32350a666c0dd01a633326a1c0530f6e0ec41e78d43042e35aa8f1cd511a33085c69c4ce785360a441df47a1848a) (ReplayFast.packedGroup 6 0x2eac42486470c921c043ab877d0f82107c0ac8421000e03f407d84390f4208a2113c19f036600bc37287331a22067c0d987330016089c6ab8d40844f01f4029819f03660a0c058873d10921df43ab8227033e06cc3998677052e3462399c48d24f906ce0058d6d091a35d46ab8d3a833f06cc8d4819f005e1b9468881b3198e06cc39992af198601f402980b10e7a21243be8757001635dc39dcd65044f0c141134733801635bc0d9c19f24ce002c0cf8d310366067495641b3801601f402981b324f202c439e88490eae1df42c48227060a085c6a0458980fa014c005927901621cf44248757044202bc01786e50dce4ac4478815901ea03dc0998ce28367002c0d985890eb20a046a045898366067c03e8053016234648fd82971b7a1cea0d9c00b1ad235448fd82970e65067e0d982250016067c95781b3235235dc661807d00a602c439e88490eae1df46b28227060a331a113c0af00fa056400382a3045106ce0cf80cd005e1b9c24781b31a8a4a9c90741b38912123c0cf92af019a0f4c057802f00a61b9437381b3067a0b3417185890e96315c1138b988e970f4c03e805301621cfc41c87b70e961e8a2c4cd5b19c20d5c90d874f256e0eba0d9c489019a002c03e80530b1212240cf92af019a002c03e80531aaa354414181b2844b0674663419f801635bc005848f044a067c3a6422580163274110822524de0a1469d4225819a326c2448ce7044a351a673c07d00a602c439f88390f6e4a5a64ec6e7019a0304005807d23c608fc0e88ce7193a0a049344c9d819a002c64e4ce7819a122402980b10e7e20e43db8ce70ce6180410b82db1a8d339e0668c9d9a5634ea64dc489019a002c6738733801601f402987590365162693c81b39a2a02c2005c02f00160a340d9846f0b1219dc8e5802f1b8248cc6d545898b1211bc14683ad08ee11ec3998d3525664afa399c6e51b6636b46d7858a8b1311bc372847308e2334c8e4858b1aea36bc6d141b380160a3401781b3033a34a20d9c1b30e66002c14692af00be02bc01785890cee331c6b286e50dce326a2c4d2c3090612346d241b38b1206cc2c4800b005e0a34373833d05c60b3439992af015e46a403e86e5090635746758ce501ee315c11392488b13002c14685890cee331c005828d0e66162433b805f015e00bc37286e71a1e326e18288f3019e03c46db45898b121ccc64d8d731b81326e24784831b651626399800b255e02bc0298c9b1986331c03e805301621cf442487c10efa1d5c399800b051a017c05786e50dce343c1828bab25c205640ab87011b42002400380fd01f632746db8589045236c418f865b0c9233cc2104c9b80fa1b943738489090636b46ca8c9b1aba0d5c143830501622eac39e86470c921c0442487570efa1f040ac8d5302ad34462c78d448e671ccc68d8d11005e1b942c78dc09a37346c66385731a49346e3998d119ad6002a3a3c43b12211cce399833f0e8e46a4674c48d1af51d1e399874723511e8e1d7800906ae04b467447478e660cfc2478d870e66002c017828d091e0c8c69492af015e01f402986e50e8e1e8c0588ce5044e315a672c6e50dce2e623d1c4890e66002c017828d0dce0cf417183231a52014c39f88390e961e8c68d8ce9027603dc09447a38e7e20e43db800b051a4a5a3a3c4930de61bdc2de86e51a22166c62847338e661d1c0ce8d45091636423a3cd21198e002c9578d21198601f402980b10e8e1cce005802f0e6606740cd8d7919c91cce6908cc700164abc6908cc300fa014c058874110461e8c39f88390f6e1cf44248757051a017c0578d0f060a056400492df0e6535e66bc805f05ba4a4c01381389a43002c95780af00fa014c37286e7091e12242468d451a42364464c8d591b4e368c1828287175602c432386490e021cf442487570efa1f040ab8159083e354e210855b000e03f407d92cd045135160ce819f1b310cae24986f70de6166c2de832a9a431224247800b255e01f40298d451a4202c468b82871a213516249800b255e02bc03e80530dee1bcc2de8d2101620cac2cd8d99050e357a195c6e50dce2e94639822706563552690c00b051a345638c873b8e7e20e43db873d10921d5c16d8733256a364a005c73b001611bc0d9400b80161cec0d9c28f0365333e35491088eff0cfc68a400b801646a439d400b8e760cfc2418d7f0e76123c3bf848d067e002c6bd477f833e064c690400b8e760cfc69f873b09120a3c19f807d00160a1438c8d7d06ae0b6c19f80af00fa1ed442487c1084210ec6a9814f199d002e017828f0dce0cf4166805301621cfc41c87b70ee21dfc399800b04051dfe14787188e771dfc39d8d4499e7156c892473b8e761dfc6ca8483198d1dfe01786e50efe11bc2c792bb08de4aca3bfc77f0e7636723bfc19d00fa014c8f992b319e602c4679873b0e7a21243be8757033a02bc03e8db71a1e03c4182877f02ad47ce39d91f319e64b02961cdab08fe36da960cd4f033a01f402980b10e7a21243e0877d0eae02bc37286e71b8232746db8d0f08fa36c418281c9083e2eac0ab81590452108432386490e02156c07e80fb259947ce066819d0e7601f40298489090612346d68d491b4a0a243ddc0b10e7e20e43db871924491cee3dd873b005e1b948f9858ea43b1ed46cfc8490f811eee3dd846f08e6)))) (q (q (ReplayFast.packedGroup 6 0x1c65f407780ce4abc9018d45015e364c6cc852d198e366423c8007196203b468b92af00be4a3420b8d9500ee3644195805906ae02c439e88490f82108421b8d8f008601b2057c067015e0b6e16d8150815f019c957928d05b602ba20bc48d1ae90b6e0d980ed051a4abc02f86f50556478413c40af800e32ac18280ae8453021c89142278e8202c2112c03d00b64932033c067258d06ce020916c80cf019c0d9929102a106ce93f8066815f1bcc37b85bd000e1b943739131197a32e4652859b1749019e37380af010e0a2c11f801d00ce05440768224829f03c424080ce80cf1b9c0578087051608fc003814f0176019c1138ca280cf02bc0a7848d01761b9c043828b047e001c03382271961053e145867680cf01f4033928d015e021c14586e7047609040a791e90442489c66681b3256602ec37380870516089c11f41b3800e06cc65b4227803a089600a806c8367001c6548cb9194e327c1448037087603640cfd22f012902be0578067044a3432033c19f1a021cac033419f8e563512057c007015e05669408cb0815f05646d8819f02b2343434f8693015e0bc40d9922309020c1437286e7044e08a458b4227860a054411382299a9e0b3c67842278176031c37b86f50dce2c7420d8b1108d2118c6e1803d226d06ce182841919c9067e6b281598d3e1a4c05782f1033e34046828cfb19ee336c167926b0c92191c64b86e50dce1cac6848b1516961c0417f830302b1067e05781b3044e01841d6848d24664a34148869f0d260bc437b86e50dea067c07680cf010611a41148d9325ce36543a38cd084531b943738305118623cc47d88e7082e106c1678d46844f4a3434f869305e2480c372922725661cac23782271b2635046c88d991b2a0d5c2968b4b04020ed403b8cc4844f1cac373830519ca105c11482271a8d08a637384170a5a352c113c2cf1629067e34f869305e2001c37286e7195232846589131033d06ce34f869305e235546ad8d3919c20b3c372872b1abe14b45a540af815e0544076817580ba48620a8c007198102be95e92b280ef36540718d16805f001c65280e31971002e0218076800f002c932800b015e00bc3738299067a0b640038cfe815f08a40a8800b000e00bc34f86930dce0a3c19e833f250a0bb2005c007005e1b9437381b3001602bc0ba86e5011200bc20f4175891234c2057c0af00161b94044802f0dce05440ba802905b610ca005c00b044d056629585272249002e114800b1a6202bc0a8c0071a5d002e057802f0dca1b9c0608151000e123c033848302b2123423780cd19fa34146838d030506002a114c6e50dce021411445898652269a057c0af044f00bc92f8226883f1b9c0a8822685b71b9c06086e5045300bc0a84227800e3432057c007005e1b9437380af0367055c68040af85224a340ac80af0ced056606d80df1a3902be003848f00ce1234244846f018202bc143928d052200bc37286e702b206cc0a88d068367001c01786e50dce002c0a88d0482b3001c01786e50dce054468140afa51a001c01786e50dce02bc9578cfb02af02140a8c10102e903ee3d98726815f4acc0ac8291000e0304244848f091a054405780fb00ce0a240ab415981a6037c9044157810211bc14880530f7502be003802f0dca1b9c68180af1ab10546003802f0dca1b9c67b80af1a7103ee003802f0dca1b9c6828d5b015f48840ba40678342069467791d31a11002e38c805301021c7416d4007800e036c06e8d130016001c06d877e8017019c663800b000e03740338d77000e034c8ff806780ce120c959800701ba00bc06f80fb001635a2033c00701be034c06e8d711b2a4824005c305000e02bc37286e700ce26aa003c00b2352002c003846f24cd002e00592c681f735c46a8829702a1001e00380fb235103f68b4863081f7001c14e80fb005e1b9c19e80fd02ae09fc20f9243059a01f46a482e319d603dc0cd924882af03f407d800724ea357404392952419001e2c48cc70e66162407d822700fa014c07e800b03664abc92c80b10e7a21243be8757015e1b94373830511e605640ab800702ee08a41208247048636dc66c92391a6d1cce2c492cb0365162607d822700fa014c07e800b03664abc92c80b10e7a21243be8757053616243998d95090619ec3088d9a8e670a6c07d80af00fa1b94373830511e605640ab800702ee08a412082470486490c66b8d331a62012c05d80a28b130a6c9578d5d090619ec3088d60836706cc6a7841f842e03f20d9c1b3044f06740c98d168367089c0d9800b24f203f4057807d00a61b9437380b10e7a21243ab877d042e350418288f302b2055c0038177045209041238243199248e4693422781fa06cc8e78d18836703f407d920c81fb002c6bb80fd064603ec0058d710906484a07ec00b1aee002c6b4819d01f635c48e785891aa103ee005802f01f611bc239847119a6479407e923308e649f20cfc305059e2c5a07ec6e5243d03ee07d91a901fa03ec0cf92af1986331c0ce807d00a602c439e88490efa1d5c95780fb0e75067e07e80fb23d903f60058d7701f7067c01786e701f60a7419e80fd1a620b6467440fd801603f4399926681fb35b4246926681f7067c00580af00fa014c37286e70366089c9578d3124b2123c244848d1a8a32646d18da71b22356405883050e7a) (ReplayFast.packedGroup 6 0x1b1a6c7c4bf0fd61f5c26c4d878ac21cfa6bfc83f09b21a243634d7d8ba2173c0164d7b8fea20da6bcc4f509b135de262853c9aeb020403f8d738caa193a29ac54b0a6935c641f91009adf347c3634d6d85660c4a6b5c1d1047135a6040807f1ab9359641f881c9ac320fc3634d5d8b8e19426acc7110dfd14d625f85349aaf0a54188927a9aab15bc8bd80cf0106063a6a9c5610a8535461ac83e322c11a46302880f0d21211e02480a4825b0154423915f0259353e3a186490661352e06b843f007202526a4c035079e0ec46a3c0fb00d535166a1907b07b641d26a1c3cf07aa41da6a0c03d014934ee1488d39890619d269bc66d08d534d629c87c08b7f02ec05c86768b7316fc37d85b89a670a3c1554d3181da34be021913899830d646604d2b81b200e42228094821f05b40b8810f0a7934a615580cd0969349e2da86fe9a4b100c03a4d2181fe34760d681329a3706c42c642ef88020bba68cc0f10555345e240858c9a2b00a40818105078e186630c861f0d4d344e07f81329a2314942c74d0f8bae1a9a685c0ff25713426254807086cb0d941b186a69a0f21541d14ca184de3282681c4bf0a5d340615882ca99ff0fc40384cfd89160f1a67bc5f30c8933ce01883d9088a33c60358cefa552024a675c1af027133a61a286fe99cf47bc8fa4ce580224522671c291055533861f6807099b701140514cd986861bfa66bc56b0dfd334e182819d02a5334619b80ce829f0a3c0d8814e998b06c46624ccd823e040c1654cc986a60eba663c855074d32b62478cac998b0a748a84cc389160f12660c48b22c132fe2228092997b11fc8b04cbb8b3e06ea65cc47f096532de13886fe996b1e4441b4cb380560e92658c1d303f132be3df91f4995b0a7433c4cab86b20f1a654c2b30631329e0209148994b0d4c1d84ca388fe0f1a650c45d014d327e32e87fe993b0d641f283a699371f2c2504c99872619a48bc85f6992f17cc1d34941835a04da42dc0eb08b6029a42bc359074d21561af835d0d4d214e023827108c2029a428c13b16390bbe36c864285cf0b9c34c82ee8f031e049678330833f01ec0cf484f80fe4a92425c0df238921262b98940908f11e4912484180f64aaa41cc6e722dd20d60ca92dc905b01ec6a14823800e44c240fc3dd22c501ae029806a8bc31aac2f0415380fa054a04ac07b012908ae03f822a82ab01f40aa43b180b20ec2048c07b01210ebe02c83ae876b01641da43b380b20eca101c057040504b602a812c82530154094412b80aa04aa093c055024d10860408420812701ec049409780f6025a26dc6ad09b5137e35684de89bb1ab426e44d98d5a1362364c6a90d911b3635486cc89af1ab426b45e38d56178a2eec6ab0bb9177e35585de9033210441a48139082204a3c6c8410f191dd642087748ea321043a848079082201a3ffc84f10951e1642787848ebb213c3ae471790721c5a3f0c8390fc11efe423928e8e27211c38947a9908e1efa3cbc7a90f2d1e263d487888ef31ea43bc47638f521d8a3aac7a90ea91ff63ff87fc8fdf1ffc3f747db8ffe1f6a3b0c7ff0ec12056416881e901f20b440a4809905a20223ccc85b0f311fd642d88188fcb216c40747a78f4e1f923e8c7a70fa11e6e3fa879a8f3b208c3ce47f390461fca3f1c8230fc51dae411876a8e2b212438a47ad90921eb2378c8570de1213642a86f090972134378483790961bc2418c8530de11e7e42886f08d2320dc348479990621a42190c79906411e763ce83208f371e7c190471b8f360c82006c71b00191c5e38b800c8e2b1c5400647138e2600325ccc305033a0a1c1984b1d81ee01549054b1580be4a4a4d5c08722ed10ae044842a8157020c05540a78106029a104c05f041110b6044842c88630224218420d80be0832105c05f0415083e02f820e847f021c11f4237810e08da11cc087047108ee043823a8f8f021c890423d810e08f218ac6e7062914fe372853e8a831b942a045438dca150a29ec6e50a790f0603083c08273017409c407580b601d2052c0830149028e04180a28153020c054413380ba04ca038c05b00e10c5e373831686271b9c18947c1810a440a0b7c08502dd05b6042816c82e702140b945458dca15121e1c06107850f1603083c48f77001c92847b786c245523d2c0ef2285084602f82108f47001c65e47a1800e32ea3c3c00719711dfe0038cb48efb001c6594771800e32b23acc00719511d5e0038ca68e9b001c650474b800e327a3a3c00719451d060038cb08e7f19a437f473d828206ea09ac05d02691cee41687868e67017407f81348e571c44889471d8cda09d238cc71122291c063368462878f01841e346498fea1e92323c7a70f8d0566058806d867e00ba033c07b01ae094401b8090805f1bcc1a686f3069600bc02f806705e64a4c00a8027235e02dc036802f000e0564660443380520ea220fc0850356053a0acc41f015d02c60038cae805f00bc0038158805f019c940802e80ef016c90c402fa3a602140038ca9196e32946508289032e0b3c660808100ae001c3738291251a32e4017847101621cfc41c877100ee080c0e181c9047e32aa03bc2910e31019e03380771a1a0a6c33986111a15107e14686110ce501de3798077069910660e781f8865702dc16dc0bb0b1d01de03382db00ee019c1469272815f)) (q (ReplayFast.packedGroup 6 0x8c042854f029a0abc18d8f7f1d7e3c1412686f10f2e0c2416782091ef1224645c80190b3a023419282af06361aa432986f91122153c0a686f10f2e0c2444ec3230695224644092cd12792216155834e90df0abc4374881917200642ce808d1ee521ee882870490f30ca48f4486f86524a92435c5dd064f1a2c26e408d82363aa40448087011a15bc2b1891512aa258c111841b20c108b63ed84d6811b3aa4495888511b61ad475e86cb12a9006645c808d045a0064966831b0d52046c44e886b0a9244b441e87ff0cb622a200cc3270032154449145a58ade11a200cc5910636030405f80bd003202146aa88790cce347c43d4327845a0c9606080bf017a021c19e8677065247a4454422d86361aa495f88910236233c2a8884d0fb621bc2a88083010a063c2b192d511b102362ce88bf011a233c96688d9029a021444f886e811b22fc49192b30b3a22e445f86a90aaa0c6c04686650ffe20f489686f10f2e0abc966832906120534440408d8aaa0c6c3548089010601e40438085125e21343ff87fd107a44b44a682af0aaa088c9528f7f1e5a3b5c8308327064a02340bc822d08e211e42d2492f8112020c32986670cb64b6449789310ad60e6c235492f8b22030405e8085125e4b344ad858b029a15d47c448bf917213d42aa831b0d5222fc95f8d7e917f0c6c3549101107a22fc3ff48ef8faa136244fc1b51ed5167695982f912a61674477889f11713bce378879724ed227e0418087113e3dc446e865d2596224418e8ec10ab2153c46792cd11b13b0635891c6913f3b0405f802304120cfc14f8f7d25961ad47d586530cda227c18e8f73259a471c451c55b0a9e244244fc6b50112020c04288a3112e22a436485c7107a210c402871f0bba1a0c22084451de6471c180889e9f57020c04382c904f13df604180871ee319ac9614ec18106021c75cc2c904e53ade28884ee8b3b16744774ea98106021496d4ce58cb623ea4aec0b319c9242e35483292211227e7548eb9059e3b022cec2f912a6242c9748eb712ba0c6c12092dd117e16740a68f73259a255446c855525dd167618d80871122227c35a82a30d92471c7d588430b3a44da4aec22312b93af606080bd011202142c6854092bb25749668f729d6f3dc496e8ebd05923ada7b8c0bf048202cc0418087010a3aec1648f7104a20aac7be4ebd8106021412482431d794bbe35a91c78d52471a976c5c70bbd4bae155834ca5d31c4412092e7817e02f405982ab25c30cf41a652df817e02f4044833d005d4b7612092b092bb2574454490b8106021448592db8ad2063a485c0bf018202f400c80851216355443c4d1f8aa2347a6bfc79f1ae320fc366490b9216199c18d86a9023621ec68f888511b613f46b8879e9a3f1aa427a884d0f3e1f6c6bf487b8d5221ec467892b1a3e44b2485c5570aa6046c495487986361aa443c88cb122a44b441f92d90f3e154408d890aa5b3196c48b52d78836192a96ac4f725a712fc26c52cd811202142af92cc9ee70084008811e9d6f020c04380851d6e3dc41238f72a59b13142a152cb8592020c043808504f24b2637e818e99f3181c3534cb590621c7c33e430b810e02141858cf919691e5640a8794a58f20c440485dca58b205432652c383e609e26bdcd7b0c99216642c8704a54b0c6c952495d829a257245fc6550cc222fa4b6c65d0caa25b2960c14d196a0c2295fc65b11c14af625c8468a57715d429852a9806201ac954882ca56b1c8426c52b3804202f409c52b1817e02cc15552ad8e3e20c26b7c6a91add4aae14981d704154a9e02480a6a54b196c11188370f220c1a94bc6f303bb07740ef86a6a52b1a9c0ef8318a52701fc13f8742a51f073c105528d81e212da116c0f70459371606b80e11b894a262cc859f1d353bce21b84451de54a160748261014d49f60d4831102d949ee35b8704a4f3424c1ec90a8a4eb0a2c155527388fe12d2937c28b04be074411b526b8052484c87f811ea4d319748e952598bc6494688d86c88bc3171c2f0524d8cfe492638f8842a4731f5c40e4d479a8e0eba919d2890a6148be3d3872ea44f00c421d809282a7066c07b8152a44b1ff44265221810e0a54067521f8532082290dc45d096d08b602a822ca433013c0165217838e092495052138ba6483e36086a6a41b17f4334866b0155482e06680bb041600540385209834e041c09c5203832a485c09551ff8c9a47d619182210625218e3f788630fda205432586870e0547ce13791ed81d2029a8f4c22320cd479619982b9062515ee2bd8702a20f0ca488091070e0d478e147833ca3c30d3c0a785c0a3a717142ef51cb8c0a1f9440151c98aca35628e2c56509dd45e6080816ca2ef1ae4382516f89de458e35085f6a2bf13148d25155898a13ba8a8c83922b5450e2ee9139900e20721d5d11309bd0e861d08017075544de38f8682a2631c3c37f512581d6029a891c04908a60d6c1d151218d4617f2889c7db1099440e38686fea0eb15d42a485a29ad3195c6b44dc18faa20142ee868b09ad193e32d88370fea193a6dec7110b6d36de3348dac9b6715cc8cd4db1873617f26d7cd9109b136b62ae86e51ab136ae388834a9b4f0c8c18a4da38ac6368a6d2c7f90b41368e0b1853e9b430e5c8b94d9d8ba200b26ccc83b1b2b44143814d938aea14ca6c8c7db108a) (q (ReplayFast.packedGroup 6 0x18402f805b2136411474492e526354c76745909d26370b2410a931aa5df018402f904725de411298dd00707ba401298cd0dd07ba4382441c62f00d2220a98ac8830a0a259a72bc13d10fd38a61e4905a8c5f164498a849d0c5e395c1e480c7016a016c25c82c91c514c5e2e386570bbd4c5606380b50792016c317849d0972399272bc62f0792031c05a84b91cad4c4e2e685f8a60315ac7d7c01b001e44ac08f4e57893a21cc02d8e5726023a6272bc05b093a078c1e4887325ca3a747d78e5720064c4632286430b9a17f2801c0c5016a191433582aa9f5f016c02f82131c7118be24e83c90c5e3ebc80183cf10e64b9406380b500be12e410a9040a007031c05a806100be12e410a90449f5f0f247d7849d20060f3c16480c7016a018425c9004a00718bc1e4887325ca127480182c91f5d400e06380b50972400a987c5c50bb918be31783d51f5e12741e480c7016a017c25c9309a09a0b2410a900c8c5f21cc980849d0792031c05a806109724362315c62f0d2a18aa7d7c49d1f5e12741e480c7016a4c24030849d0792031c05a83d50972426a986c3d521413ebe1e4887300c2148c275905b260d3cd679a813b1f5d4c2e79d813b1f694c2625c90a8a60f426c848c3cf2121325e00f800f192d4c1609d8fbea6071ac43815203859e0a24901530189fe140444452ff8a76162a97bc3c925ed4be633680a108d94bde4398520a5e30d5c21052cb8abe1bfa95fc5ef07494ace8468e62a44b016c735487385f221cc959489f806a01ac1bf87ad0e51221e332889e90e74afc91280c7018a017c4398637110e19d481e4887a57e40944434873a5e221ca95fd02525964bdc28a92bea5ef4bdc97c92cb0a3618dc4a352fd900a4bee413867ea11b0f4c1ec908ca5f34b2c97b86d900be016c71992cb25ee017c36c805d1e46017c09d8fa2a5ef0be4959d2b3216d4bd635f82f704954afe482922500c20be495992bf07a6427a979c66b0dfd3e9610a8fa49f9b4bc4030805d07a63d5c09d8fcca5e3127444152cb85f24b2c43f50258d7e0bd48a14d4986a635227f1cfe304324092977c06100be016c1e883dd1c6d4ba649f84f312094b9e10982151cb13e9602e805b1f373c7c715813b1f353c9e02f805d00b638ec793813b1f494b7e43f893f0a022412912c2f924494b763d6837c910f221c43652d9827e21fa912d22525664b6296dc061018e02d425c90eb21b60f5448252d980be40e496c86bd0d7e251e4a3820111a14b6638786dea597031c061805d25964b6409f858d1e794b6606380c30b1a42c2965c0c70186016c2c68e68a587399c09e8de8a44b4894959c0c7018616327dbc13b1f6d489691282f925654afe02d8e68a44b030c063858d257e4b0c9128946a587031c06286010cf243e295fc6d9080242aa959d05b2155489606380c500c2017c35e86770c5d221e1008886a3d3158c37f4fb180c2017402d8f371cc604ec7d851d58cd607cc890d1210595450e02f805d05620bb289bc05d00b63ce4732813b1f65442610a8e9ca0c317343164ff780c2016c73182151fed416e06380b509713eae20380749f1300541044f7f8e5a1ee41e983af000a01aa7b8c6a10d4a07827b5c1a702653cb61a983cd075d365601e8d949e0b010c8ea47c388e210dc210837d0f5e1f0a1e0c48d07813b7e13182aa88570d6c2154ed783b6082275fc3690d4d3ad614282029d6701341d283a909d610426cac0e700e1055e0ab818e99cb20c440a864a994720543f6498580ba04cc01080ce92e72614047897292d320f440285dc92c71b9c37f49558d661b1a4a9c40f1946104a4a5c03f00e524f628a91a492630dd4497c5c70bb9248e2b485bc903719542ba89230d161a2440d864a925746a414e8672924715d432a886311a9245634584d891eb19742a884f306ea3702479c6fd11bf063c02280a691b7173446d48dd8cba171c8a1864a91ab15242ba852e919f172432548c98cda028413b489387120e640164433802610ca448c59d00322244387889311be235446e88f30b8a1974041808724d217740f182790cda0b2c465869906e60ddc36f88c90a2a233a479c8911126235446e865d0e1e2014413859d017e02f419e88eb8692236614f867e91ab3df400c48c3a13239b41e790a29127224c4a548b19c6640bc1e790309127167405f80230412030405f8675040240f2448c01911223df431e4891817e16740608675217519ee403882886171af4125c70f0db9006600c889111fe167446186b50d920c2c35488b119ca20f43ff88b1017e02cc041808705560a8c76f824b20b50c2e33d88f51d52224c2a78559061519ee2a88549061723ac96688f28033167446a830b0e223aa400c88d90dbe030405f80bd0d7a19ec19e8329211523662898f728033235400c80c1017e02f404388c1067a19dc43c896e8617006444888d5055e23644b4896f259a257c2a488c10cb6088c966895f06360c2c0a6811b1159236600c8891118225a446a88d91269236e31a85f691b325bc437c5510d5a21ba45fc5f90d460b2a45cc0691cc1227e0f385e291231c3c9734881811202142b18540864b0c9475a84371d650c9621d843f1e95093691285a28033006446a408d9b2a20da00cd2b325be167445c8019011a22049668325112209348e48954849b1aa405f8083010e) (ReplayFast.packedGroup 6 0x385e0308e5b25dd37d610b906e90d338a411b85730e2216ea317c05d00b621a4317806100ba37d484e92d91e6d37d602e83d5261621fa433c06110ce37d41ea83d3215137d684e83dd213516ae02d82810b560f4474e4869846e0d144344dd9a18e0f6c8704927879e0f5486848698ae616ec434428187aa0a02434c3c920b60cfc493886925be350e02d8e171d32166c49f486988f6017c02e805107a60f547e9904d1ebe42fc06d813b10d2480a493c3c920b6018443992df1f9a4362439c57300c2016c7088e8b251224fa2d5c05b1d410a061e990ec846f0f244398927046e1c446fa83d3079e0f542d582810b820f241e983cf07aa16ac3888007018e031405a8f59096916ae6ec90cf0b56432a140c2371bea21cc49387111c9a0f541e780070792031c06280b500be0174028801d0dfe376c7a690431a864b9406e82811f8612d48648195086a19b422e847704723bd474690689c9b0f541e9805f209a085c83f4df590e6249c11b871100c237d49778e4d07ba401484d4e4d80c20f2486c83d91c9a430a6fac237124e01846fa805f208e427410a8e569cb7085c83d4ddb818e02d46ed4df5846e0f6c43989271bea16ac38880070792031c06280b500c212d472d8e951a8a3d6689f82aa9d2b018402f8217207d3a360188f589cb702d41e480c7096a21cc49382371bea16ac3888459000e1bfa6fac711000e0f2406380b500c2437c1ed83dd218a436c72d8df49caf0b248034237924e21cc1e4806100b608dc7468e8b1d120f5c72b8e789d1b016c1e48e8d1d320f2c72b8e7e9d231c442e04e8d80b60f241e883cd1cfa395e3888e4c9ca3467467a4e4d9bb21702718c01f001e3f126ecc01f001e13b42b383a290cf018402d8e631cce0f447324237924e017402d82370c5f37a47338e571c1908de1e480c7016a08dc25a45b19d1e0f34741423790e6249c7268237059210d42d885ab0c5e0f2406280b500c2017402d8051003a219c7458df31c2e38ac73f819500761bfc972866d08ba3a4c15582391bb211dc72c8e3101aa3a340cf4867859216c42d5862f10ce44cc02d80611c4a017c71b80c5016a19b41558dc58426394a433c0c5016a017c02d83cd1c6a388c37f866d0556084c728462f818e030c911423788b2116c225843510e6249c72685b10b5618bc1648963046e44cc02d92d30ee108de14f827b1d22016c6e280c500c20174028801d046e219c74a8e311f5e38946f08e2b1c0e389c0ca8e9b08ee47427d7c05f00ba016c01b80950e6e1dac1098e3b1c12378c74dc13d032a06fa718c05f00b60a0413f8e309d2b016c02f8dc704263722748c0c500b6007412082371d1a371c1218dca9d1b091c1288e1e9d0309247214e4d8792018402d8e9f1d1a0f441e68e9b1d02396c3888e4c9cb7007c007845709da0e8a726c05b00c23a3474f83cd1d020f4474d87a30792031c05a8df58dfe376e22c84b4924f21cc1e4805b124e3a442d685b30b6a39a470c8ea500b61e8c36c8ddb1cb6400c37f4ddb80ba016c6fa819501c2031c05a84b500b61e8c7a78e810dfe10d402d805f1c7a0a040308e8d018a014400e92e50cda117474a82391bb611dc72680391eb3091c0cf4f4f89d6495a748c92710e60f2402d801f001e3d6474887a31d360f2c74084eb07464bdc3888fae9d2321cc4938f59079216a42d78e910796016c00f800f260a3d3c0588fd51cc14c1602f805b003e003c3ac8fd51c69495e97b8fae9e9f031c00f800f24ae4c1498384eb07463ebc94592d3005e34b47a7530780b61df437f5305816a016c00792f71d061b6432286690cd617c40538e23006e374292bc05d00b6495c97b8e831bda383c0ca80e30db211cc02d8051260a391c03f82850f7e1cc432280c7016a016c00f800f0cd219ac2f880a7085a388c6e88e7b049210ec04a5305818a007411c866b0c894bde2758fc0a4af016c37f80af24ae3d3c96986fea4af016c37f877d09d6325c92b52d3818e016c00f928b02b13d3e02d87710dfd3a4643985af0b52016c3c386ff124e016c7328e9d0db20f247a7892700b6399474e92d309d639f406380b5003e003c08d80a51bae4bdc2168e90a5ef10fc48652db9d2210fc6eb52d38db20f2428f4fcf8a964b4a7acc92700b601847318e8f0db2253c6ccc6b11b3233d2493c87300c2017c493836d07b20f3c96d806100ba16b47ac8fcf027621fa972c0c7016a113425a52dba60e4114802c2c9042a40127fbc3c900c2017c1e990a12062325c7fb4927924e21ca7e0c01f001e0e9c33483a29f7f3efc1e98fc09fab13ac7e2c3a7074619a47d74927924e21fa7b0c4b51e9f19a43224927800e0f24030805d003e006c007892709d60e9c1d1811f0cd244ac2da85af1e9e04ec7ac83d31ec13d3e7ea83d31f9d249e030805d124e0f4c9828f46924f249c7a5813b1f81249e2d68f4f02763f12439d2f710e5244e1e4852090e721cc1e480c70186244c1e9858d25b5244e06380c300b64c542c68e9e9107366436348739106249c31788731226018402d8e8f07921912489c06100b60f247318e8f018e02d425c8e890932244c334896785924c42493c62f00c2016c98f8493124e13ac97793152639249e249887312ce018402d892709f24b9498e92eea5cb0f24972531f90e638a498f53158c5e21cc98a531f8792))))) (q (q (q (ReplayFast.packedGroup 6 0x4c162e392f8a60344e42ef52ff89e613d45f852f98d62447297bc83d0d8d35966b28d72a5df127434152e588024b92974c1d7052608fa972c3e90c554b7e27984f517bd4b6627989b6a5ab1adc746c2011d194a7e94f8704a20f197464941578ad2055a802c6b9220d214606d88509eff037c7bf47c386aa1f0a39ec0db0e7904b60d1812c9a2b123468a4dd98cae401236bc4930dad060618e81808e4300dc3904927924e3762969c54b25a924c632b8930a43703ac90d48638caa218a65fc0d9197d47ee07892729b2715246c94cf381b233ca427c287109d210601888409d6f159475b50c78ac64b4a0ecc1d9218d3a562388e948ce706ac3394e29835638a28a0c56f25f1178632b85e09ed7041c7b54d0d8caa233a650c0eb194120b6069882c9a0b1c348a04cfb80fa0204682807f19f647ec68641718dca1b9c0b9802902e2032c94181a9005d349e061805b0dca031c693858f0f4544b6354912c9a6b06ac69a47c785261f1a22ac45504d239540538015002e08e4066842ca5a7058c2a0528982c614fc35283189fe31bf437c92229cab02e405d8239005610b2713ce551c4e085c7f84e558426085472a4d518916354292bc3110699489614f834ca44714442db52038c661b7436d86290c4e0a6416c848b1aa217ec8e8c1cf0411446688c8258a397144426291c4a1b7079c33291d2a1930a3410750c785ae0832862c1cf041941e632e85dca0df359436350698d4618b282dc68324921b32823c2b306293ad60e48eb49fdf152c7f7500586ee1782801c6550cbe19746104ff78cc22b827f7c5590aae294a7f1c97912ee13e44c14fd58cba49a42ef85c718491b5e1e986d69f9b1b042e68626903f0c6412f883885030a0474e881f1d410a0614093189f8b31341bb8c269a83039c6a04fc1807e451a7d7c1d103f13eae262853e9ec306ac8bc41818a9e06027acc6a710aa3d3e2ea802c9e6f1ac44414ef586b232f274ac355086e1082673c31906790f0630783c09357075c4d5462f9fc6085c3174851833604ec67388508ce7121c97f46718ce203343394e8d8e0a217c3c6881305a21a343024e878b8a472c9344e5f8092028a72ec35308e634ac39a9229075d03b60768faa9cb7198c2ee49698d6617144b486c89caf247c27a893e9ca7198c88e4e4d896e102a724c0c7018a19da722c54b097e135a718ce3f1cba084c7164e298a7605ba70bd2a10f064a4a708c4cf0d4d37ee334912a9b9f144c322491386463942439c76b037d16d62da85b30dfd21a60d181288daf431c1ec90dc8da71584234462f842a3fba259c43f0125067e1e480c7016a067c25c84b289cf06dc91544b38c5e139c030805b0966398c73083cb1cc912ce273862f046e067c36984b2876b383c70a83cb1c2108de030805b1d1e3a0c1e58e9c833f18bc27384b3046e018402d819f076a384402d86d71c1d1cfe2f886448daf016c36b8e1b0db216d469386d507921bfc2b988688daf0f2c02d8e14876b067c317805b1c19067e489862f09ce12cc11b83c900c2016c0cc819f0162398c730847b07960d4c73285b3076a1b5c4398dce8daf1ce406380b500b6014400d807b01aa00e43a28289050a12d472f8e45086a024c0bb817924fa37ea1dac05b00c2398c23d80c7018a4adc1da86010cf239b20cfc9130c5e139c25982370792018402d86d50e7e3a3c030805b1cf2385c6e9803901aa1dfc0cc85730dae16d40cf4e178db2016c030877f0ae621cc2de8d438df2259a439c5b51a861bfa0cfc6ff018e031405a806100b6014400e84b5086a19b422682391d0e392423c8285033e091c1558e528e7f1cfc4394d43818e02d422e84b48e7f12cc39f8513046e15cc36a8d43079221a239fc3c90966139c317873f0a3d37c61e58df09a8708dc6ac8d278ae6031c061805b003e006c372928b235e208c49c48698df21bf443485bc90e712cc273862f0e7e13c41e4805b1d0602bc43983cb1d3a16d437f8653129e325e36692490cf91cfe02d801b001e1b6438685131d0602bc48f811f06ea0dc42b489430e7e2432489c62f09ce12cc1e4806100be016c71b8e331c6a0f2c71c8e3f0b6616d436c805b00be1d6443486fe90e7006c00784e9023e15a42914869818e02d47b0472184a2025236bc7110b791b4e36c89128c5f01a443f44e789660f2400f800f09ce13ac1d144e789ce12cc1e4801f001e13ac97b83a7059218bc2fc86d90a3d18be275869b1e9e1b5c28f45ab8e421b32273c5ab0792139c02d80b10966031c05a84b91bb6349a2d5c4b309d6016c1e4805f0b56399481a90ad192e08547fc45ab846e16ac1e484e7096615cc1e992250c5e16f4369851e8c5f016c0588fc10c5e1bfa2d5c0610b56426a317c6d30a4516ae02d80611fee398a273c3c90966016c05884e70df638c2259c5ab0036003c31784b290cf006c007811e896716ac37b86fd0792219c06380b509661bec98048678b5608dc03088670daa21a4439931b25dd21a636a83c900b621a497483d507a20f3448f84ed1cf921a602f8d4307a64c2236ac01b001e18be2b48565023d16ae11b805f00b618bc43488671c2e16ac72c8e3b0592084c71545ab9c5216ac2b983c90daa4b7a714c06100b615cc7448e8b1d1e165c49f86d58b6e1b544a7850510fd385e0308e4d25de385c1ee821720f1) (ReplayFast.packedGroup 6 0x15d4a1f8ff7234e4f4455d45a18566046c9c485a1283616ac5fbcadb1b1e2fda2d5d41b0d6247d427c8d61105213e495d83710b56391295dd42f0cfd47d6a0d82b317862b046c7c41b0fef0a8c8fa867e8b431ac42ba91a7023650fc9f38bbc89e750dc15993cf09e62c04151867f277a47fa279d3cf056615d4a21849d23fe19f211bc54927a619a42b782b309e608dc6c784150b420db42f98e4522b61f4c1a087e7208e051c95d45a18aea152498884631072124c0a385a10fee4aea6c7c5491b1d510e9e782b3158a4f4615193d0a8834f9c5ff5415a82a4aeaa1fc5750aa21ac427a8d610fd6217c95d919b282b051c1919046a7ef10541b68462846f13cc2ba85510566045ca039415028e4aec3f587e90fae1fe472285a106da0f6424985f7046e4fda24bc497185123be25f88eea87b477488293e4a86f50dc38786e705660be416588390be2062c37f543b89f62782a1cc50113a550de08d870f05f2463628d86e2892f0dc424b84f3231a3912417c7fd105d50d644985f6a8670b641894bdb8d6e2f6aa18c3990bf550be1518acca7a319fc8ffc827104a477488287030e121a1c8ff51f5904e20948ee91051ae647d49e8542d8df20d3aa15c6b90e051fee24d87faa853121c21649558cfa49244aa542783a24fb2a12c5cd0bf5507e21d8680a7134e24a0f475b85160d32006c75b0019508e25f910ca843005401583a2a83f507c2a9854917e9507e5fb854d186d460e8c192baa82b505441c85f8a41f1734907541d977a154c5e652bb897e4aeaa0dd41b0cb2196c566541b9836199c57f53f78ba2173c9fb4ff78caa3fdaa0cc2a327b5505e2d584daa82b1a8c2e893b898eb15442a58c74a82731d425f8c44a30302f48c0540b884a118a98dc4870b194af604180890166030495e52dfa8164b7c98d8c34a33b15448ce5411a7e20c4aa07c01d03c208d4067540b985a502c630540d8a9230f2a05c4f917ad50268b0862aa80f021401193b89beb40dc6fa8e668847108c2365405a6e20ccc0ad940382660b9aa00c5c90c99108e21184b8a7ff016c03080b5018e12dc20653fd862a0c5c04393f0a7f702140438316a7f3140c27f89b6a7ef4fc401693f582be4ee29f9c9e10a0a2f5a9f8c2bf058200b29f7c5d103c127262a9854913914d2e9a5846aa7db0a2c11c53eb8d6a2d329f4c35b08594f9e20d881aa78f19549e353e58b9247fc93d53e38caa198457b53cf8caa4f3a9f0d3e10cb2196c56a53e1961a199c61453878d120c8c326910d04424e1a9efc41b223e4f44325822106461a2c18b8147221d4f7625e84eea7b7493467a53d98c5a18a49ebc48d22c1460606481b123014f56334932aa7a719a49c8486390c614ba9e8c64b0d0e1c12224c49b011e11229e7c66116194f362a8854918754f2e2aa855314b54f261ad8430a78f197c3308ad2960b198432e8b04a78b15542a48a7ea78715d462953c18d82175435353bf81d2028a9dec57518c14eee9dd8c750a9e2a229ddc5490aaa2a029dcc319062a0a5411c53b7a2361b1a9dac55f098a13bc1ad804d07494ece3548d7ea76308cc13c53af86da17829d6d3ad14ba154c54453ad8ab6155460e53aba756154c2aa8a56a757305c2ad8a829b4f466c0a38da6a75330fc86d8adaa74f233c8ef927aa74b2b642a48adaa7474e8c2a4854f14c54e8e61b855514c1494632b9251125d4e8646791df26414e7e33287fe901724bc116c22d10154e762b4816f06314e6e25f8c58a72715649c9519f8ade467a9ccc699041218c29cbc37706ea2f129cac54b0aa231ca9c9c54b0aa229e29c8c6e722554e3e1108318a71b0ddc6e0538b83ce44729c4c54b0aae15446065387828e0c5a3edc7db10154e1615c91e506661afc17b938393560ba29c0c55710614dfe2a88a22a6fb1f9441d537b8b8a1acc88e4d9d8bfe17e41ce8d9ca6f31b0417641878116061a3eec7dd0eaa05129bbd1f50e094dd602380aaa513158c9444ebf86ce3afa9b9c4f518b54db632b936ca6e30ae41998314a6df4dbc332866315a54dbe582866718414db632d8659159d4dae25e84d8a6d34da49b58a4f0aa6298a9b5c5550ab62fda9b4c5570aa2156452a536794d6156c5ff536588fa16da9b1c6590cae308a9b0c0eb01494d7e88d86cc8fb71f6c26f535d86d2175a9adc4cd02d614fa9acc47d08594d5e1b0848508594d56204804308214d4e2e3865726a3455c2ef4ce58b8e195c672534f88fa12e29a6c0bb250529260a68a48a6974a0c23e846ca6932fa428189c0a68f2074403892ea68b009c014823f019a4a0a996c0c901964cb29a1c65d1afd4d060a3818ea67f127433e533d8956033a6aec6571ab94cee1b49282a673124c33e53378b921acc4199326a66b13743ed880aa667122414b932ca663449c29a532f86d20d6c2fb532d847e00ac941506f8d6641bc686532b8726236a994c2eb034f069c083816ea64f20f43645239a47213626c7c4f31b1e2352889d11309b94c968ee9323904e19f2990c6b70e054c7e934867f0426181298ec57518554b6627b92d8a63713fc5e448d5897e235298cc97724f349e473347f78fce1fda6c8cd9109bd467627a84de897712ec3664819a33a1b1a328c819103a194298ac3930bf94c2e40a88610e094c261ce81f583ea17f2983c7ff107a33d2378c65d0de1)) (q (ReplayFast.packedGroup 6 0x506e4998551048937661bb87db1bb1077e15994070e0e08dc37381630ac6411c18c883927720cdc19a89ab22b600740ef8c370682063c6aa917b22560894212846108ba354c863851d0d2e33142458631081618f41408bdea47f199432b8b0c92671c1c62282b311ea24cc61e923f169250168f282f31356501291fc575189e171c57193df247e0c8c6b68221270750ac8ef864ca47f1ae42ba85490d564f4491f493385661c1c4998c4f15c64f7c0b19371208e0c6441c8b49066e0cd48ad86b9186e079c6aa8425218e15cc9c154138ae612f46d153f5a532128291cc2b30632088491c535389ea154427f42458cca1aac12287ff106e4d4c41387f50cfe090c97f5347a68e4bfa88dc1e722361b3270bc27f1c2d4f7e332865715c14bb6363911ba2364bb28ffc4fd13c143f628189d28ef320343bc90fc8e0f47fc3839385846e316a43dc87b104947fe8ff870718bd1fce11387f30afd4dbe17a86370dc14b163378962a3ff4e14387870705660be416581e306960c8c32b8b4d0d724dbc38248f5804e4fd22f0c5c70cae217443088050f0a477438f85e104ba192c96286808e0f1c1c9c2870f046e0acc17c8e55280e0b2c0b1815b0312078c08d818b069e0d2c4b1829f051e0c8c32991ff11ea315a9e8c6ed048b079c976867b04891c1e9c2870f046e0be472a814702c6046c1a5832318a64f0c99f870710ba1fa4a118c2ea75f482409a8027270f0b049dc53838e064dbe91d92eca3ff4e14387823705660be472a82cb028e078c0c5811b0312258c1a5832326de47fc337536f8aea4dbc42e87e9284630ca9b7d19116a547fe387834f053e0d2c19185751036105438491ff0d0221742498805275e119247ac66f0b8e23d438491ff10ba1a0440291dd09264dba47ac5c7263a24e45a588f50d722f5438291b110ba20148ee936f8bc2192c1b6841508c94db697f91df0e114c06344910c849f15d42e38709270e1c0a122c5c70cfe0914127930125fd48e691c92fe960b195458252c581160db420a92c4a67f1ae45a7533d8aa24e92572c57515c94ce62ba89dea6574c2c97fc5c70c994a56373929527714bbe2b181631b46150c8c0931aa2af455c49748018aa2152461c47558eaa2002962c49308c923d624e88f526454aee41885c725894ad62e492038d76080430251f589123afc94151b189464cf229ac535234f328c325518390aa0e928a8d36d26dd3cde1b283c69d1b1aac9a94e5585660be48a84e4585363b5a6d2d439179135fe2b98e50846f08dc0b182b31072456c6bf93d30682411a6c7d43b17ad35fe11b8d618566058c41c915b0632411c61bc56302c60cdc1a0896311e602ec72a858d218d275635685511afd25562e692028fd7042c09a44f3864608846b642378fd619a411b932b07262754279895515fe2fde330941892ab046c32a8d8f0cd215bca0c899115fa13f4837895517c310548d847eb93aa506c27987eb28322bc23f5c9d5023613cc35887eb0fef310c36589f28fd72754a0d82b302362fdc27986b113aa506c15987eb1ac213f44e5841b0fee26423f5c7eb103a20a442f93df257527564ea823709e6046c5f08c3715ee4f8ca0c4c378aea50fc4ee85031e6d2f86334932b17c24f8c61b941915b130de9f182b309ea1b3441e88431076477438f910527ca2afc57a4be18cd20e4c2b782b30aea50fc7fb8be093ab13cc08d89d5278e30dc57b8c13192a27ba61bd3c7287e2b845fe8c9513b9275608d84f3278e30dc6d28ad917ea32544ea4da589ea50648fa8aca986f046c61b84f2992b140c2d54c378aea50fc40d841b1e6e140c4e244f389e6317c2798237186e4f4c334932b0e1e32545868c810aea4f3c151882b264130de2798c37190215d408d8c4f18524f3424d89fd09ee23bc6d24c3798ae08dc08d8c33056618e49e684bf05f20b2c8a5883909e2051c8c184d890c713dc4f344f389e6316411b86390e1e4e1417c86dd0d5e1af41a5832316963a3462a44f3846e13cc4318669265630dc5808c8b0566196c6c9c2a30cfe209ca1e8824986f1c3c9e9486389e6046c9c48c37183a504c20d93bd10c530de08d8c2d097e08dc31c811b27121c3c17c86dd22961abc278834b09b20c8c43d87d289e708dc27982b327a61c3c9e78669072615bc2ba8be1903610548ff933908c513ce08d84f3288213cc2ba82b30a92206c20d89d109ee23bc42e942b0e061c2459e86af06464794179938289e708dc08d86390e1e0acc17c86dd0596452c357883909e2051c1a583230a9215d4383885d0fd223bc6c9841b17e5125e243842e846f046ca1b84f3046e125c6398c3b17ca2bdc97f86b10d8e210c38f93e325dd125e11b84f30236125c5f48c430a9612fc27c84ffa56a1b3224bc6b10a9215d4a1f91a717a108de27994370236313c5f88c81191a154411b8575092d13ce2798e45023613fc5f08af1186e196c27c93d0957f0a8c33f44ff823613fc55f52ef85464bba27fd3e309fe1b34421871f267d2afe55f8bcb0cb613d49e8c6cd054649328fac49b192d3916279943718b12b0623e842e8b57126c2d0c2a320b513ce08d84f30b4219a42d586551582363ea0c8ada95832b0432a856f0d6213e46b087eb105246d433e86c70646124c41e90470faa051c72293f70a692b0632a9419158116ae35882b30a92) (q (ReplayFast.packedGroup 6 0x36c63369308925f195c49747218cd236c206bc0d70e4147ee1f591faa8db158ca36526b8cd651f28aac55f22a947ae37391eaa42300ac935495580aa4842233c6bd12a9119623386fd08c9351e1ec803500d520d609d8f7f07a6457441a80090006351a9cfc6ab273d525615482a7019d524e0269171023d524628885baa91f01341d1548d886e3f4aa45c1e30bc5461e2a784bf09b2461c0c054898caa197c614548784f609e4153823ea90b15d48c85483810602242355481924e3a82073c0e7014d50762e7838f0bed188631086a6978750742a88557178551fe360862ca8fb17440f685f8a8f74ef462c5479885e00ba0afc02d02be4ff2829d0151d4208548295477a54a31b2a3ac2b12425095611182549a5b34b43b85473873611b2a2fc085010e0c627f4cfe9188a154c5ff4fe98aa2155c60e4ee18112517a76dc1b106293b2e765905d1dc209247f94ecb9d96090c1288eda9d973b2c1238fe8a8e315442d3546f8f6e18aaa36c16127b951ae145823aa4bf1bfc92f818ea8d30b2485954678646333a65fc039197d51960e8823ca8c706a48d6519b98b2466c63654619a4e063c04291eb02024994026802f28bf0d6c016545d8862173c1ad85fca8b708046205459852a08faa2bc32916d947ae01580270dca46b48f580cb28ab4a2c0174d1d85da347417454538532082aa28d31b0a85513e2138462a89b50a42a1544b93b23162a24c15d0a7d511e088912ea88b1b04a1c86a6a7f30d64a1d53f3a7f24fcaa21c2ed0217042c35354418bf2173c2e8943d822200b2a1dc2b5056e00b2a1cc2bb2871216e024885aa8730af401654378536082aa17c68909ad4c7698e8c2ca84715cca02541b9cd641c410b903aa67307cc13d45a5814216925b3c6b716cd4b6699c89e09b4b4b646d254158d861a9aa09c5692205503e08181050d4d39563588e54a80f15bc69b54058ac614f2645c20119154f7e04c818ea7bb133429f53af8cbe471a668c33519a1328e2b48d5890170b6c0ef856909e21c442dd880b0b8212941598ca30b1d4e2e358925089ab1ac4355925109aa4c1a9c2c3230e094dce35888baa6bf122c2085355986613f44f34f4b9e9630ca27dcc3513d213ec5ef44f989f214144e9532395ae13f44c75153a2be454a7a5c9e709f62f727a3cd6b1ad937b67a58ded07a63d1a977c41126aa45228a9c569072212a48d284c725a61be48a98462a5db19148595153a2a616e2969c5690b814b160b18542a4731914313523386b20f0a912c5c70c950b6e08d82daa337106c60542dba336077c38882db0ad21b9c15986ff0cde328c3588c3318ae152c25f8daea337077c38882db0cae46d48c083232449460692686cc85b70acc16d49eb86ee27aa386c7110e1944b640485e2a18f201499150518ae616e216dc1df05b63d3e388856925891c3633786fe85b70b6c386480b82b64602386cc6d03be1c4491f8f4f13b230d42a5880b17be12a449185730a9648fc47a92391caa051c3864f4f9946316272ac6b916a90b6e6518e5502b60b6a6b0c2f906950b6e16d81de8f9b367c3e6480b86ea202a386d2330e050b6e38682f906960d3c19a8d1905560b6c4914ca382c60c5419a8337280e077c0b193b922f6007406784250b02431a4f5c375178d276625f8c348e0f12b425280ce849f328c88741df849e077c9c242378cb650620efc2b3023623d46b08585046e093c0ef90fd0e0e3d3c28e93af27863d8c828919110be20fc4f5912d287e2762828c323059e35b44d590509ac3058c18c89ab27720c5419b92ef0d4220e42b18237049e501c38386e71ac20b2c28e917b0682503c03b818f0dfe1094230845d218e122c205864505022f6288dc50313c543f69b98c2e9e9f2d0ca1f8b5693d72d5c89689ea849f0acc1274da78ba63d3a2f0d3c10059093e08d824f0bc2317a499c163062917860ef86b1049e178445d8adb09fa26422f0c1df049e178435886c7107a1f544998fcf15b517860ef85e10d62093c4998af08bc31ac40b18563062a0c6419182210bc130de1b693dc93fb1ad445d49f9805607e20efc11b03bd275641e883b0fd244146d385309267195c0f392ec9177171c32b938a90331ac440c4717a6be177a2f0c6c7107a20ec8ee91051aba466c20a85730a81093e08d81df049e154427a943f0bc223d438b8af713de2d64896883d0faa199427a85510d62079c48a911c8e37195c97647178aa213d42f0943f0d6205dc17d865713aa4bb4363883d26a647746e084c1098635a41bc81e711761c6c0f287168bc31ac40b1831506461b1c41e883b0faa441426c94132335093e0ef85e111ea093c61d89dd168e15d489687d390764414981424f8bc24f7c0ef87d30a06093a3e9c5c727be1ac49c5898c849f1ac4363883d10761fa48ee91052236093c56c45e183be1ac40b1831506324ee41918295003a358419b90fd1aaa1b1c212883b218e44146d941df846e1c1c2f08c49190e077c63d88f513f21f4c5b245e192661c1c4fe8c8d16024b4c38388f516c61ae45808c8d0566058c2b19047063220e4191915b186e079c15193d10bc21c12969cc75048927f6383893303be23d44fe8aa5132e1f4c57c48f5856623d4a0249fd9266077c383941b19022da44fe87d3a82a1f4c969421f8546087aa0ac5750aa244143f394152321) (ReplayFast.packedGroup 6 0x1d320a9c11b1bbe33ac3a386d10b2205f406a81c10ece4904902842b0e22159427585c10b76120403886f508b234141a7834d1d020bec1998335096a0b2470280671e12054c6ff83111c021422784cf331bce0f547984e0588b2120402684b505f6481427580d51c0a355c6ff81531e3e37841ea8f1c9c0b490478483a50bde16fc7028091006238ba784c08b04e60e3c3374edf804a0e92740c5650e2213ac2dd85c109ca3d842a18e809d7300c40484e05811638147654e8188b2120419584b49c0b38b41ea90089bbf1d1c388856509d63bd42e04ddb81ee04a2675c17d0e8e046c4bb47478b2205f406a81c10ed2494c388856509d6170403883c907ee53fc268859103821da43f083c90a0e3a82368c5650e2213ac2e0853b889653d2215c56509d610aa284c03700ce3a04048442b8e22342c2dd430f890e14ec21541c3832a04ec0dc417f8a4a05ba0becf7700e205dc0bc874719d60f24a7987110aca1644268804d09d616ec2408d051bbe0bec4b1833506660d3c22c8ddb249e37fc042810124fa0c3c6688e291dea38040e1817d1bee17bc1d288550da219120bec573064605f40bf80d51d3604f43b487e10ca648f428441c381aa37cc7458e931cb2392c02a819508ee091c70b81c30392082471d4e01811616fc70085ef0bea381483e8219201138161ea90f69c033ae43374dff879212046ff8edf06b245826ffc4810cee38126efc5650e2213ac2dd81771ec253cc67583c901aa01c40bc87471eee1204682804d0b22134437f834f08b2493c7858ddf032a06fc3b487e11dea3b7c6ff8e011e1217bc2848f758d8a191276fcedf07aa0b247ba4edf9f063b7c10b8ced1ef53c3619e80b90969377e1e48ddf06b24afc7864f0ba9fa380409d8f0a9eef1c442b28f7709d616ea7bbc1770e221594a798ceb079201c40bc8747090234141a64f07832e3c1a7bace011f0a08647bb4f099f260f547014edf9bfe3dd410c8f829bbf377c78583d51e111d1e0b887469a0b1bfc22c94f099d753cc0bc817700e21c442b2859109a213ac2dd84812a0e0454682834b069a0bcc0788edf19d6540c06a94fb2a0a377c78394ff032e337a76fc1ab22f2365c6b680c51dbd341608a94f32a0e116432985650e2213ac2dd848102fa05fc0bc80710b2234146ed950d29e20d3c17c91db245d53c607884b4a45f0be492795031385476e191857302ee022c042927d029e0d3c75c94f09a0b159438884eb0b7606c4191811529e6541c22c8653090215cc0be817f02ee01c426883f7095e3414042917919a2476c91e894ea3b70be48b34d058e2216ec0bc80d50b22543468294fb2a0a377c0a094ff245e143a682c1b10e2201748ed81391a0a0d3c295814f04da246c04788c0aa1b1c442dd83230ca615cc0be817f2479541606a813d2a0953c691e94f0aa170a243df550987c23bd2a83c5650e2213ac2dd817902ee01c44b18f610e8e1bfaa82ce9b0ed21f842835503a9fa53eaa80c35708ee0ec2a7fc03100d553f60a0813d1bbd53ee06a8e011e1600c40ca813b295352a40df54f98d6a2c92a7bc0b7019612d2a7ac47d27d153ce388856509d61702a78cac5011e2f1aa77c2af0611365e6cb8d6ca9db06ac0b654eb835e04da16ec2e305ba0d1a038c7110aca010c03880ef0b82144403954e980fe01f475d40718e221594021806f00e20ff42e04d2581de3492a73c66b0bed32ee0718cba8527075c1498208a3a3474402080b9229112162428361078d53960258418a9b353642a1853f0bf6538e1ad942885ab015402b82d4a9c319f474a9224a9bf15dc38154dd8536083a9b2c58126ca14f2126c5550499536e2ac84dea9b31a8429f854306d250a23eec7dd09bd5356a6a899109ea2632a6bcae3160213dc4cb54d58a0613f456d54d3a6462bbaa68d30328562d8aa67d0c7262d53368e9927b100a23ae191882711d5532e5d7832916b95326667949b27b5531e382949b8646526aa62c56b08d9353e0d284751a9d526619d8346a66f0c8c0fd82e8a60f203c430527ba4f648ec93452a1863a1ffa3c0c6a9063a156c983452b85e63402181c6b10d52172467a8ccf1b324f6c5fb883d1086069415082a523ba203c38f8d751a1a193430186050cfa11e402c835704021d14a4c81cb0c8e0bfc99b93070a5610e421041cb8606072c3c092a0a93f171c4048815293e177aa61d467069a530614f93daa3131b948c45325a64a192aa5fc04f1dc14aee35592baa97b198c61454bb8462077aa5cc18902dd52de0ed820c9e5b11ec79654b588e63cb2a59c47706ae0eba678c3db087e33c239ec59903321cf2083c1071c513eae2af8faa8f7b1f543de54b182763c7aa57c3970cd6236a7dbcf3d1f6e39a2a56c323103103e607c84d8a9570abc16841b981b606e4a54d25500d54ffe030805b081a11349ff50cd879e433249cc93f0aea24e2a53c19f1209529692486c8a947017c02e94a18d461a54176549fa5fe078c1108274a93b138435351438d82450aa4dc29f06914c7e2e2865d10ba217c430880510261c7c98f54998d66195468685c90c9a19f49ed84790c0a07240728e16a92f08641098e40a8fb1b043185437872e236aa03c623286d3a1e35b8e869eff11cc7bf53a38142501a912c65724494b162b192c4a5ff195c97f53938e22248a984d3932745)))) (q (q (ReplayFast.packedGroup 6 0x30d24e8c9d113d1275e0d591ac93a327448ff89d693a313d44e949c5938a272c27a89d0aa9b1a5c35282eaaa9703241054e8baa420f6474555498cda12d2a00cde123513c3e2458d1a8da31b4478753278caa500298dc66b0bf94b1608d86af264e4b14616931b065247fc8da554786da10549d152c5985a1a6434b9547258a2e6aaa3d1ff18a255162a588eeaa87088c157832906360c1a98dc6c116994b166d192c51db64c6a9d8c1eb276152aea5585590aaa3112a06c66d03bd31d663a940d1889550637d86f908c611aca9fc0eb0145169633685a4a9731a8c34a82e8831b0b2c0818045031a02942b5811ea0bf11d40d287be9feb114c9e44feb820252e267fc03f19fd09267f5905f04923fd27f5c251048e3faaa9ec0db106954ee0e79218aa7318041d95535896a54d425c95378cda3562021c0432291482e1f9861724160f12652c473079632921e0c359078154d625a8567097149c60789270aa670c5411f46218c3a1894353461b8c361882a98c3eb197949c61489270aa5f036c0a0806aaa5b1f44250400580d600141d8552b87963322085c1dd047d0426084810aaa53065c14187bea45701fc143922aa433215490c5527817202ec33c4537890e14da005c3e700155496135885a99f3183467c55238c6a19ac98843c187ca0f02a90d5211cfe0f4c865552187960f3c74c497992f225fc27a8982aa3f0b2ca8ec04b023d546e4c989cd8cce2732925c663131540565cb84f717693c6e10c90149e1f3ed4706813f1e1d3abe06d924a9d573aac12482431d5d3aae75582471e35535ea6a94d6a893158ca2455198ade118a7e2cf351cc132467e28c908257065409552a981a64aa2a8bc169208d545600483ae9ffb3ff481d82151cd5544e81a8fa320723c8c8188e3308ea20d2a88c31903520c4aa87cd251c610436086816caa1b0f4c1e58e82aa0f15642ad8bfaaa0b126c2d351a78cd2469a76cc2231d7702240418087010a023c76c8ebb0836053447d51a78ad60e6ca41452f883619648d3852eaa071b942ae86fe99cb1aac67254fd8cda44aaa7dc6990d46189a710c5112349373633492bd0726520a6e5cca91121371e6e58e211b8e090c6e64e21848e092471050698d3241a2a7ac55d0a85390e0bc81ba9c3f13ac1d34ca9810e02146544dcb9b96387c1288e429b3b19a46ce54f38d320b2aa78c6690bed3e162e68f84a96352c451a8551145d52c62aa8559171d354e01484cb1aa653b429e53b7a76e24baa55ca6b0aa22a22a52c5550aa22992a4fc46d08d20db420a88dca8ab51541199410a8ab00b40b593fca8870e2c2138d36a7bb058c0c753c5884a160429e5257a4ae09da997c66b1ab14c062a9855b146907d6335839f03e94b2e13c92c381d2029295fd3c5150e153c639527d8caa35ba93ac31f0aaa1ffa92cc65d0cfd48f60d9834ea45f19746b7521784620c4a40bc65d24b11c8e3918816a3e31ecc3ef51db82c64dc207dc0fb29651eae3d987aaa2af116c4234d4781be351a892c65722ad41f6620850313b541de27a84fd13e141c627e89e2a0571ae4194831d10b14046382923b262d402e997842ca01304047144fe7853e527a7c2c2930c613e0e0f393169daf0a6476b453786ce14dc9414f81a81e00b27bdc2e905da06b4a21813284ab0c6c12a42099b824bda0edc6a70c62076c1044f7784660c62659c0151965082614c82df04113d0e02280aa9e772c548dd8f33856a0b2a798c66b03e64c4a797c66b0bf13c7e1ec90769e3b15ac1cd84ee9db706ac76d4f09840252aa718ce311e12085c10a8ff49e133f9c10c902a80ab014c02a4e8181ba03840728e1480ab015402c8dee9c7f084c71f4e4ba01611cc808427f80a6037413f82269c0b1b949654e018aea4c0a6ffc55d0ad205ba073c03d01cd37ae02391249bcf51541ad802e9bcb1ad43644de1891e499a6efc6690bfd337608093dc911b109c1b5477b80fe01f47c04747852e08fa215c47f078905f67fe9071042640ea0a9c575220a1f9c9808702815b1ab42ac87fe812352943414071806601aa033c11b00e213ac21581530da205f42c880670482337406a803701221cc439b877b0ed606f40c880ad032e064c0ca8f0b020245e417d92170e8e050479783111e851d1e6f5927d1bc9019e03884eb0856054c368806719b91b46961814102763cea033c06702a610ac2b2871109d616ec2e080710e8e0fdc2c8807102fa13ac38885650b8216ec215815300ce00dc368824901e2223409d813d24ea392a446c88d24ea3792446c1411ec91b4606a888b111a02440a787370ed606f40cb81951bd605047a140678da2054c21587110aca13ac2e0817d00e214240338ceb03820944501821907ee37da675c7110e9b0b241a7406781aa01c4275842b02a605f42c88195027604f40de80671ccd1b4603884eb0856054c38885650b8216ec0be83c90e9a3bd436840678ece0b2492080670381337616481c08a1314240a0813b1e6514262848de68e9b0f243a3ccdd09023412368c6d10e220d3c16481c104a228220e0c1c1028252c2368cf090276142609e8e58838338ac09e8de082a710ac0be80d500e216440e087690ece485492086d10e8e046c0a985090e9a34b4017474d82a64722284c7110aca13ac2e080f10b76120425a84350126000c37f91f10252) (q (ReplayFast.packedGroup 6 0x4ae1d987b922ba04ac58e8f9285c7073c02d80b301723f347d942e1a3a2379c1708f4519da3cfa170c05b05c605d407f82e105ca366c059953a9bcf474402d83231fba05d407f82e105ca02cc05d8de72a753f761648f3e9f9b1b049474d2381fe4a44099461b9a4601040e7805b23a2452405980b9251e1b047d982bd020a186c7ef4fb3858e48627b6c6c11f9a17341b28f809e2350040174f0789ca453a121c6c9107a477492682430c9908ae22f884683930724142822a9e0702ec7d941a1827e3f720cdcf03033606540d08f6c9e073c0c0c9819d1e213c0e7838f02a32b46542de55b58c6a3f32ad9c0f119c6120ca9a55b1816e032c25c55af888610dc3254f8180b600fc7c055ad8c7642ca9b3d3670ab2155c52e55ab863e2aaaad4cb3f133e13f45aa55a7870a13ea978c0f109714876978921d296556962ab83770fb65552ad1d3f313d22f7c2808c60a51706ac24391af00524a2a314c6990d4618a272fc4691cbe118a91fd23f1846199c583523f8cca198c56a4c93a47e2c1c32d8c92ab43557431851879e3a1a843905125836a13dc8c3510d8d561974950468f8d564492184c7930fd20c24347910c9ae3126c341475f836a140c0c08d710ebd3b7e27a8fce8023004476f559f8c6a4c4a428c17910a150d69359434ab3b56743b44c9d809e17cc64e559da42a376a8bfcb810aaa28b2086c10d22fe05b2acdc65517f9566635182bd2869565e13992ab1c6156562fe83e50bf1564e32e865513ed55fe1448287203d54ae34c869f0d4a042aa90c6a30d321a7c35281dd25d21d1c31454ff9e32150aa74c3292321390e0c98e42a71b198c9c652bb8d6e4aea92ac03524a904ae09e812aa887157ca214d53884e354aa30c6550c99095632d82549c7f086471f4eaf832a3aba13fc07f04fd4d962ae9364a89f1b9ca30480b8bb2202a16dc5d905b5454e2889152a5e311dc97853c58e2255fa704c5671c114f06239952aa73b19b48c4519384ca464a9c1c55d27894db606994fe9aef157c6bb534780f653a299ec6930d3619c4316848d0dca45a4933802ea2af03ac8ab5211804a484226ac65709a939761e58e5ca657195c99552b38cae4db28ecc655270511262aa84488b57199c2d54dd98aae376264ac661192946562ae939c89f71584a2744f989f213ea861c5912679430632b93469deb0aec9e04eb98f6e3bd42344cb987c232e2745c04b2329390e06a8e429bb7066c6ed4955841a082c166827d12a91f3613591d888f311e421b859b1d2a1f344254e89848e3ae273ec3111cf30404a314d6b8352488214bc2971ad50f5e1eb952107aa0f441e68e7c87af3a2c73c83db07ae3a2273cd0c107ba39e2745ce8b2185426e959909a9f2f1a54351869b1f2d56462b386690952563e1c98462aad71c3cab5558d880a0ffc8a0558b8532083a104c55306ee13d410444bb8a0612ec8d055058aa654129c8d39103bd56263c682d0a72319b49c85587865246d2079c1d10e8d026604c80f2ab0b104c6558410a27b18dc18550618a2a457a7ebd13d09023ece05b858c8db33f5c36c8fb2a09f197c82743bf8b9a41841df8626a3c31c442b491e11b55493692686c8ab071edc38055818c8a0a029c6c557271955fe2b485baaafb171490152c1863e19843cf50d9855e4b02745ce8b21b132c637284c5009632c2abdc63325e9460632a9180aaf33eec7a0813b1cd955de24184b88273500c09c52bb8b921812863c199032e2062756c2a325753aae35586ad179d369632e90c7125d21ee43d867c89f313e44db84fd1791363e6d28d8f1859387e0268e1e84a309447558eacaaeb083c14c8312aae70a3c15580b723c555c67d18f23027638caab7c2f51a0155b62f7863eaad70be416586990dbd459e2899166849f106c127864aaad31554503556786522ae2419c2af106555964148813240552e628186cca4db52e43144e499c9216fc936482b90561c22ab1c401096155862c78163067920d62398834aabf06540dd526d83623314042818f1d52158c9364d618e1e3582a6ec61129b94fe61c98dde9e930c7c18e8ab89e5701849fc43ab8d5a0eaa72bcedd1cae222278cc16d02e606ac29e4e7b9cfa10ec73d4e23864a3d22128c08b1d563c641288f2a806f00c401b80391c4555761b29160aab70054013811ea843009c01594211b3a0e9aaacc1170222369a91dd23b125d47c6236856125061192669c71112c5166623d8599075e47c4283400d80fa071c0068cd2a4ab0f6c39e92552a5d3c2611193268e473c2439192028f2b19343ca83068bc30ac4a3a85e0aa6f35f40f9931aa89304040b75361808a4d827d0c04501493e5e1b283c29f2b1334265912e9c17160ca244e098d2654da703ce071c12382c10a8fa09c1308641098e089c0f3e5c70382171f29555e013801303f14bf60208072a577198497e90daa2130c746b750579afa17ea827c49b0cf9406632b92baa01f416480e82151d4d38f671e859b1c713ea67d48f9f2032166c8074fa9a09e442410a8fa90b36415a884ce1b0b363a92827d109209d55561bb8e5aa863173431a9430aaa71bec23651ff809614aa83ec2f3069541de2ac8a449dc72c0424d8ad49dbb47fc27e850318593b3e83b907c849309247718ecf04863b72aa8c6f9069147fe8ff8c60aa9f12a48a251ff89ee) (ReplayFast.packedGroup 6 0x24e443387fb036a046c44c47fb911221dc4e48b1d0ff51b5649f82f31a4e017c02d811b0daa19b46748e0710fe06d444c46d5818a02d402f805b05561b5470381b510fd24360a1893f05e6234443f891f0a06253a433c05f00b63e7470c82151f4d1d4e0e0814300be016c3a988671a4e018402d800f003a33a4486840d072e3bf449f80c70186017c02d858d1f51219e06380b500c2016c2078411072212da0e0c1c110cd34de030805f00ba016c69b82151f46036ca894d379f323fec2cd8ff893fb3834734859b1cc9243606380c5016a10041fa921b27fe0aac69b84b690db223c0da886c90e321c4802886c8aff4414a7441c38a0646d2019c033038507062bf81430a3a0702455c05f00b622ac09d8e3c9157017c02e8f290b363c92453c3410dfd07060a18e571e2621fc0e0890d11a115fe0a1805d00b60bcc2bf88a18da221fa445c6692b1d1b56455888b1142223c4fe88a68287050c17981430e22349c02f805b1d1e1b5437f866b1c7e39d4a0d4e8f818a02d415588ec9ceb450c31e4e3fa946031c062806100be016c13686771ffa51f431e4df38e22530a4a1c6b30d95050e0a188d091db1c441a744c1854602420a1c87f0e22349c2608573028613c42d486ff129e031405a8819200a0c8c1a682ab04c635b447641438286250c747894e928713043888d27018e030c2b286ff0b82194c4a18da1a2aa163a4a1c49306da0fdc1cb805f00b6253c4a186b5012238fc40b41438286247e48681c180be017402d82c91c0e14246d081c0921b017402d833f1e4e0b247d28df3059e39d2260c94f0e22243471184c0921b3794421871f092612a4486865f0cf91d4e1648e308983006c0079393023d050e789887f0982253c28884f10792050c88044c18e22349c06280b500c2017c02d85a91b560d3c37f82ab04da19ac1658ffd1bc21a9434c86a303b618f20a1c8450ea620f43ea805d123e050c2608fb08287049479e8199028513062c8805d00b63edc23d84c09e2721fc02e805b0da13bf613681f88fe3381c2848141027a07041098de28aff046c28e44c19f9e15fc3f8922919920ebc26084da9df320144974439887223726d0c05f00b6368276ec0a10cda09ea758d1e71bb5082633182089d3b06640dd4e8f89fa247a73ec05d00b63f12722c6bd0dbd388e2b292229bcf15942db4db58caa19f26d4c54f254136861098d9b843238ea6a5c0a10ade15cc37793410a61348e26287c0963b1ad44684a9386360c7450a4a178dae3a7486690dc8c5b1a8c34c869f0d4a18b472294fa94070c6c18e8a0293a30a54a954955819a0cf236bc6d72a1a3a3a491ca93063e285a36dc639072e145436d86f90df645ba3d5d5af0cf91e2634a86970a2a36821bfc43b1059095685b90a108f60952172d139244909568508fb9215a3cfca9e8e6a825b4b7c859412b8f120952093c3a7074619a49894121812e4bf207ac44500720f2c1a98ca50f560dfa077c08522220ecca24409785924744020914901724a3c36080ef016608940d980f5012e04840e7805b024e482c31b86350c16184420c82c705d60ecc09581db21fe04b4170c32b0b7104b6308861d2169049e020914901de03d404b8121024e073c204940705c903d604b8121039e049c2038041229202e494782c923a21b0407a82c707e206cc17082eb1246106411282e3048202ec1e492670c02189c2e9842d214e428ca8087b5248242648398d4b1de103d6020812723a2452405c928f080e0b1c16483f10d82025c09082eb0c0202ec05982cd25220894201805b12aa274493386270ba6369c07a812d23e210b2096c58d214e04b485c49d1a4ce428a4aac2c9036650b2491c0b3080e16fc7b6477b8d561ab4624409588e210ec250929901291ce6362861d9dba27421d9c6e50d4e0ec626684cb0059025e69191d10082452405c928f012e18dc97a4097a3a20bcc04b436786ce51d2095c6f5255e09da04bd1d10082452405c928f0d82180407780d1017602dc05982250366049c1e481cf00b604ac1d8916b241618d430586110832090415882eb020249940ed802d21fe0d4490884cb06ce05dcac68e7d04ee1be4758858f1246025a1d8c041229202e494780b300b60ec40808da6876301048a491b723a202e494786c1017602cc0e78f8107720c9633b8626825701048a480b924c60b948e88041229202e494786c10c0203bc0688225024e0f2402d95b50832090415882eb23520ecc1a885d328ea484431384c706ce05dc8a0818f22d615a47588097812e0c9471184451eb5025e04b861b1ebe04ac1d8461b9dba27121d8c7350e7248a43e883b109423d5c2cf8f1287674744020914901724a3c36080b3039e3e043058f6885cb4744020914901724a3c36080b3039e016c30e83b928720bac8d48f8085c719b4aa7412787fe049a170d14901721a6c9318626825711cc23890d6824f0ff4037861b05c204ac171812702023e441128efd02f204444bd42e3827a51a2093c12b020203d430d82e1032a474416683fd07ce0f2409392150ed20b8c8708f8f0b3e390c1128ef885c703d40ca82cd024e1d3c95b80e30202073c239953925561dec4aa412b85c24744166861b07fa0f9c03783c9039e016ca5f82e30dce1b946dc8db51b5200bca31813d08e6514c300812a85c7474402082e32291))) (q (ReplayFast.packedGroup 6 0xca400e92de901b2864366883d100a0c6cac381770dca2c8454a880d0e221a0c5964a19ab0e2caa4dccb7516da269c58786b50dde1b34436883d16d620144178b77048a1a0c553482f8dda37ca2c4c589105e2cbc5bc8a4d06520c7473e482f943216244178eab14922f9c6a58bcf13722f2c520865d029a3bca4dcc4fd065220bc32e88370f2253bc4dc814d1fc52f3e5e784fd1379352e2c48a19133229225f3cb7517c719747604a49905e352c35a8be31ade1b34194883d0f2653bc32e8a4897c748bc5ba4a198b122864591831d14822dc627e8fe296472db44d3c4fd134d28662c486d52b0e162436a86b50d8e39d441e46d5961e0c7450c45899d562c8c2c48bd317de2cbc5bc8be70d72197415784bf0a9620dc3cc85c717e1162659186d509e24b7c9e285731332162472846d59d56352c35a86c717c6561c5b686d516e12f8e41e87d5179e3f3c5f14d4b9d562cac73d9342964f3aa46d393c496471bbc5918bd317de2cbc5bc8be706520c6c25f8ac522ee21743ea87e9164e39fc6a589eb09b92c9eaa28bd2964733d441e8d7f164e26642c4c58909fa515a4cccb2309fa2662593cb27065239d63ea8b6d1f9e2dc26bfce751afe39fe27893c525bd007600e8e509ceb33d441d9105107a2c9c35a8704964f1f545918fcf164d29265248be2905f20bc73a8a409cfb3aac5e98bef165e2de45f38a4d105e197486c4e7b9646152c5934b21964608b45904e758ab2153c5e54e698d564b1a3bcc77921b5194611186509cb715548e34e57900a4c5a726c8030fea4bfa40bc36d102d385637e827a9783153c2ad8bc09c27138408a8e12947f153451f4e139aaa1a9a303c6110c0e3dea707ce4d027e04f47098e0f086e3852726ce4d027639fc74c84371d2539367e1948d1fa138fe7af8f4d086e3d726eacdd5087610dc7734dd5a11e1114774405b80b64b6c21b84451ba906e601a81b88a1314247d645278d421a94ad040ef8a4e1f0a054c0e90151003e00780ee8767003c1d943b1801e0ec271ec00f1d15386600794349c1b003cacc4d6b801e35aa6d3c00f23c1368e00790569b3b003c7ca4d97801e54da6bec00f284135560078da69a6f003caac45e1801e1782695c00f297d349e007927099a3003ca2a4cc5801e51125f5c00f1af92c760078d96948f003ca0849c9801e52520afc00f02bd253e0079440928f003c770493f801e511a49cc00f19a1247e007943a8e0f003c3834913801e50e2486c00f2361241600793f091e3003c9fe48e9801e367246bc00f1eb1224e007889291a3003c90848cd801e488245fc00f1aa922ae0078cc4829f003c0a7441f801e107a452c00f225d033e00780ce9143003c885402d801e00b244cc00f21fd223e8ee88108d0724bc98b836d03c61a0a438c4b10742139e5e384e710e22faa444c5590aa2291a43fc475094108b6377837710da1a1c344822d20f121de33691308413155c1bb82090d0e1a241168e5a90e3126c865486da71a4bda417c54b20ed04ae0959316901b2a54a7e8a188ff719b405082788ea71c7c32e8fe70cfd1b562a593428d0745049d18edd01e24d3a095c12b101919e620d88dc8b47126c5e6456d8636471a273cbd313d62fba207c11703850b66417904e8387003c9448da304660ec20e0c6692289067e16c829282130e2c3c7405f801e045ca1e405d821204ca02dce7b1ba1003e00782f9033e24140079025001e44f443f805f00ba016c4a3957083170f3c8204143881a103c24984f10d06492436340c786a60df2062c1f30cd622fa061d549055502d6334872a80cb15cc48940618236028a028c8430e3e413a00fc2a32499003e00794a6803b15cc9e2400f801e253a00dc65925ad003e00f801d0a8e050c49f801b001e0144030887f0a0652e440c883d108a0c8c3ea87fd0b4601942af8563023d019649f850300ca15b4274891f10d9019600d800f023e062c82380651dbe233480288e880cb235c80288f080c321fc0a1893f0a06014400f801d11a224e448f855f0a39014600e8143018e030c02e805b0b1a21fc02889391f6d014602e805b0abe1474368401f828624fc02f805d05e60b9c191894f038621fa00ec87f0daa007c0628e7511a2050c0e086d500c2046c73e80c5003e3ec41a9893f1e26100489b847300ba017c02d957109a20f24028820103fe32943da922924821eb400e843506fa00040328de91c1a0494273401d927e031c06180b5001e029400e858d00b634dc4fe401d927e031c061800f003a07e41208d2b0b1a3b0c2cd8eec80c31b5400f805d00b60fec450401f838203140a180c7016a018402d801f0cf20e4425b8eb28cf3017436a805f00b6506c69381c11ffa003c00e80c503f209b466c82e704be35b40a180c70186018400d811b081e16340b684f11f5624e47db8871111103160a186d503820e5c8ea893f018e031406180b500be017402d82ab283618d42c68679068e0c8c78984f108021d4c89b8fb70b363eea3a9d1b511111b560e08143018e02d4030805b05921b541cb8753230e39323a9c1c105921b54162814302361d4c31a82f308021384061893f1a4e031c02f805b0b1a1b0c43f86a70bca33a470381b511562294100888e8dab07041648143121a13c417980c70186007c2c686d50ff6219e2168d768ff7030c063858d127e) (q (ReplayFast.packedGroup 6 0x26765f384f50a06267273ec6691cf92e967f78ba50ab6153c5fa4a859fce15442ac8a849fcf31042aa8a6694b3152452a4a399472541c52c4fe39fc629a42ab8a5a9fc715642ad8bfc974b3fbc5d28a509fbb0c744cc45a7836a169a7e8d217019d3f369e18c5a9cff411c6b6815b2976033a523c6d11cfd05960148013148e23c41188165019d3f1621685449f2b05944784c178d663e525f3c9a109fa2d025afcc550aea317251fca3f17ce305a545ca8b063e2c0a51cd50714cd284651c8a11063a2ad251cc31f063628e25a2cb5f09ea2d127e1c16b270d3ece0148017023d3ec60d4917896632cc459b855716812d865b08551168d2cc62a9855116613eb61658117123d288e51185550ab62cda7abcf571682155450e499b863e2ab24b9c97313353e9e7d382ca9f5313f45314fa5819208e47d24fa7aaae54727d2c3371ad9288e50d855314453e769e58a869f333e64598855b14393e662ac85571435231ea5288c7187d194615786509f2b1ad45a84f938a9a154c6384f91819a45821cfc39f071e00b2594d3031ae615cc5944f8f8cda335a7b6c32b0b793da61c78f5d856a2c3a59ac55b0a9e2cd27adca7b0a9a295a607c54f181d3d6633491889e573cac3164ac38caa19845614f4781920cdc7a34f578ab24dfa2ffc1f30bfd3d3686193a50a962bc279ec38d29e103a613c827501d23e82105d2ab04153ca6a07811e9e4f27241a64f258cbe566a789c89909dd3bf632a86611611353e6a78c190aae31026a8c34b0b76053c2e043bfa84a0efc1fa93130dfa1be4a1285c11aa216f21dfd3130dfa1be4a1285c10b760f841df4ef38cd64ce273dc5cf1cf538663358e189dcf02e4423420b84160a3413a4ee1851a3462761c0b9019a12da04bc0970bf535466a883be9d67081c33b4eaba51a0d3a749c5bf2aed3a3e2a7855b18212dd65ba802e9d174b6487a4e7fa5b242c273ec39b22c63c7273dc5d1161d39d68be940e9b4f41c46174d7f986213f44f24a598aae29626a7c5510aa62fea6a5d2a3191d09360da831f049932961d8854497df00ac00b81f897d33eac2438bce97cf155c61f4be585620bcc29594e505d12f4e29591ff03f12f46158929c979f13142af8bcba9fe04042a14bc5a9ca2f0668982ec974b1534530412f8d820ba41758207025e26125bbc6e5098a1a9a5bac1591a592dce1dc88991989025e04b840c96e34c7498148d1802e2342587c11d161d2db62c68b6b8356150a595c54b0aa22e92594c4151aed2c960d880ce96470ae4199932926e12c86148862a961f045401645838aba17042dd85831141292e2ac854b14f52926360828f052249b2178c2b905e20c52522c5810a7a4e0c9c9842926b10bc67b582f094830814a3f4a3f8aa615445fc49eb87621782480c0ff05d923be19d80ce918f52942ac8a8280e733d40398bd90d6208b42798bf7158513ce41d9105107a477497f84f30e092316080811e91132264084482f9d42414c78d8b1521051f1644489eb14811ec65e08a3f1489168e2d18bbc8d07046c28f43278ad21c44358801d0b8203be191849310ca0a7c048407381de33d441d910510861c7c41e91dd100a09045ec822d0d521b9c17d865d118a01cc3ff83270cda1d4c52580ad0aaa2f445f4871119ad0c9e3418bc50ab6292a039cbd919ea210c039866d0ea62f72039c6ef045a2f6467a88430e3e197446280ef108a1ff441d9105107a4774402824105f61a0c5258bc5064e01cc5f489c10a061e760da95048d0719743588d9924a24c5c97f8705244a496433e8475038e0cbc07284371202385a039c22d0aca334c67a883b220a1ac408e864500e61a0c9c28d6c8d07099c1318523852638c2193c83d0faa20145e28bd1272e0c9caaa40ef8a4633d4421871f107a47744028bd9045a1aa432e87ff0a8e1e7434184d101de2fa43d8854901424f745f240ef8cba1ac46cc9251262e19f4912803b01dd1ec65f4855317891a0e5e1868317d215445e8479d8cba37ca291c11b105e4b7c67a883d105e231c30086450dde05dc120822d05f6148c08b879d00e61ee439b87b10f8a3a844778435014220b477f48ef874212c486890ed194a00d4870935721ce0d5474a843711de0df2463c63b0ce2148c87b48c585f623144639259199e366433e828301ca353a515c939148d286627e8dae86130c7419494850aea0534184885c93d722242aa8bcc934f0c7c9cf487186364e7a406cbd50aea2f5a36ac0a10ade063a116c22d17bd114619491050f2246442b994ef028e3eaa116cb25101a2dbc36a822d06522f648da84f110e21b94262855f22aa04541b694ff082a4ed446e84511ab24d22438c65d10e126660a6854f1de521c667a8e511d8220f43c994ef0a522f5236ac6d512162dba432c7110699203608d822c8dab08b408d86d4845b08b45ef458990ca1c12116c4f90b1208b450c8bc90cba4ecc2a895871be62ca22c4c22d16ea2db44d38b0f0d7219746b785511be62dca116c589045a2de418e8a4c845b162436a822d063a29045b89586845b2dd45b68a2b164608b418f86cd16d62a9c421866d0ea62dda2c4c589101a2de427c831b158a2cbc19486b917de2f4c4cc8b2f0d722fbc29188710cda2fc438289b98ea621824ccc6ef0dda1c449ce89eb1b822174382480d8b1226e440684f11332) (ReplayFast.packedGroup 6 0x78c4318fe71a65218e34c8c331f4e218c62f8e09200634cea668c6497a70be489e91e705f244f428a8d61263a0c8c63492d516a527f64fe8c6d09e20be48cc956b0e66279c97e86d093fb03b463643718ab212641b849a3a6861912076c70f05f203b461046dd8be63c7497e914281db2f7417c870f265203b429586bf25ea45ac27084e90162074c37f85f117a605be136834e81db0be4387932901da0c2c36e86930d320b2c274816f0dfe09b497e844da18a506a0b7c2f913461c3c36e869905964ca4275869309d21bfc699811d022a0c2c4fe866f10723d1c0b7844d03f200ac1e19188889b11347eb8d769a6719a42588d33215927f617c870f1b1903b69a486cf265218fc07686e70db332a4159811d1c2503b64d18c5f26520be43878733134612741a7834b01da478c7d881b12b623eac4fe86d92156434c79c534f8566456c41c8f47022a32c40b753498d9e0be4387932926724d0c6c64cd78ca6335c9e3534389d6475299cc6e70566456c2f4949ca653268c28d5325a3aa07cc8b74755893a06d403494710eaa0512699c49d0932306a4d1c70f05f2268c610c6df0d7a479a5f6c2f90e1e1b7c35e8697229615948e2956d0dfd268e2898c3305f22fb461085131a66319498e870f1346031479ac1191b1b0d3cab9834a93472fb433882f90a264c74399870f069e0d2c07683232af2268c96a89fa9a6717649cb863f0742425a610c51305f2159c61086691ab219c46c64c218e1e0be431f86dd0d3238247d34bed8a2630cc17c830b0c66144c6998fe31e6a27dc6108bed093201a41b84f3585f20c2c31985131a660e8498e87330e1e4e5c1a780ed1cc23cd44f34d338ace144c17c830b0c664c74387834f069603b4058913f1a663e9c05b82b323c54c7617c852b05621afc8e892f522d6556c08280ff01622f4417686a70c16514a3ded565209d0f7e2e295a486e30dc41ef87bd09bd4c4e372856325e54bde9be86c89f2730042a78a5098233e4c6088549183129e62a9854d0ab629e296dca070ab62b1a96bd2d70ab6153450552d7940a153c5654b7f96fe156c2a68a3296ff2dfc2a78a2ca5a700a40b652c7900a477449793f72449292e5258c390a9e2992121c6b104854abe617855914e1484e262924906b6150a52ac54f0a9a2952695c2b91aa6244a59ad2131aaa3312085cedd0ff60a2c08548cf8dd6233c99084152845057e76e88c9228216940e88087009e0d6c695815f28da4d1250dcb351436153451052a3890a118a54eca990aa22a7287fd0ff0aa2156454351f1a3e2155c2a88c1a90d720143ea886aa53b021c0418278a1b3196c9d94801a1b220042a58c6ea53302ec7d0528998de153c5415271817254ca566c557159936566ca8d3104f52dee2a98b7aa4db07cc7be91d505960e241cc891e986f121420547998b8e177461b8798857f0afc119926386325444a2448e993a222944744ddf8cd24c446ef525991264c6a924c4c5289a3eaa917c1df171d461e32d8659131540968d39187204a3c72628ca6f0a9e314233cc3770cf1488e1cb8cf0a4370db490d52218cd20e3427d521b897a3ada90ccfad03d6017a4a3d1410b4a07ac4a34119aab60acc8ad93b903ee2312089c11902262faa90bd141128e1692908c5552765482e02288c4a3e32ff42a98c42a3db39d408f51e78ce242d24a7cf7d0cd6045c4a74e7b8cb649d26cbc89904663dc252cc721234e39ea529ca5914a533c608a811d1b2d29267be866b283a49ac587488181a633c20b2c02102c90a361468a4880e71b1403941c39102070a207c881081d082627a82089d13034c7444d7d804635f241ac0db10690c0e32a830291d327444744f078e224b4a3c4c6390f110d761ae8f069aa715846a94f3d8dee513a4e8c5cf1e791dee354877a861b0c344e851e18cba538258ec93916391c8e35d8722a3a30ac4a8f51b78caa4c92678c03919e1093e32c824e9afb00546be51b181c254a2297c54d0a5d0a1e6bf8c6a83970a1c0e551918cba533a224c6670891365e7be8d9699a34fec668493f927e3eb28c4d09721420f2c8565183863e2b828b7c04d199928be517831d2b5528be517831b140d453e8a7831f063628ea8b1c31d13fd453e55b831d1425438e5c584fd1351434e09d92d886e70dd41b98bf29d4b434c87183cf1d49450e258927897d32f3c21680cb22f22fa289cc61d216544de3a3862aa25f215488dc04d0751444667a87531085442e08e9182a203430c75b50ff988615545344c2b94be153c61550e78a92155453d4b43968615445ae50e195f6154456e50d7a72a435a86ec4f10b8218725c6cb8d0a922e3a86cc801187d435e9e68c42a19b209c42e94c70cfd432e8658a7f0a9a296a865c54f0ab6304a4cfd3b3238e1ad49f58503133d3e769e58f9d0ab6306a861c387161d429e277908f898e2c3a755ceab247a103283cc5690202063a6c8c6ef1b2141de541831f15f52ace83b8a37063e2aca83bc31b063a283a839cadd063e29924c9d36b0d4d26064c0831f132541c62e68ac1085e025c244862a98b7446c62d505798b61554538504194e2156c602488d8ba60ee41c284cb1119409608a84c711493fee13591ec9ff34e4c1fa93c49fcf194c66b90029eb707dca184c0f9eb6156c6074be78ac219b42368463013e0274212893919a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc1248aee8c0f1c446828501890216ea1bacdbd19820a020edc2f30aca1c44322839b0bde35647028963279200bc8e18e09096a1702061c4f100ba252c1ba80b103b6030c8e284c7197a0a564938e6a8187252ca84930d1cd5019e1b8816f00ba1c4406182f31296181c3068067015e2f6416482c50a024454a7b936116420a5423f955d139218947184295822a2f642b28711015e44549b086ff290216b42708ea5052a0cfc4e482631a4e11f46b690e521aa35dc78c83cf11090a56139834d033e0a54921862a96433084acb84832192403a280c0670c1a2f6408a8565023a368c16282f30e22252c05786ff0ca619bc25684a518421404aae861f0c4a403a280c4930e2214041a68ee116420aaa610c711078a5204308cbed219218425f6d50f17b7562c1a64bd985e632a42ce40678c1a455c0334bd79d422f5678d908280cf13ac77f80671fb5184669d900e8c1b252c17986450c1a0b246788ddf279e18643084a1f8e22120c4d2c58f0b75184624987110c2118660788d288c230d34280c3230a01181e1b8816f00ba030c4a586110c0e02bc50b82c9058a230c50b80af0aca1c442e084e10c32188480749838cde4efc23245238cde148c13948c385e61c446618f971bce1b0ca4e46078e22181c4a584eb0501221674b8e030a5a3162308c0c30c8619142e6805d0e22183430887b70c261b6437a81590e9a4c4236cc565058a5274aae848b1b79184630887870efa0f2c3bf461187ae17342b287110dfe02d432982c5293a1abc2de8573181612648ba460d8aca17bc6ac84eb0f41030e02e85650e22252c05886ff06ea183423f834f069603c414780c28c1b252c05887110c1a0d3c1a580f1051e0aaca9a8483118518364a580b103b6455c77780671f71076e38885650dfe190c32280b50be21794165834f06961a9434c95b323f6076a1bac94b00ba1c441ba82550c0e42b473583d9212d181e1ac9161091613ac6f3437580ba1c442b2894b01621bfc3218645016a4bcc2f783750f6e183c08e90af0156375460545019caa21ea1bad09b1c264244732405d80ba0bb6630850113d10176290837505e6252c3d08a1f00ba149c14090f7091a187c17645279d2643da02ec521143e19543d086450b9a181c25890fb0a4e3a6493f860d0c2201748268e5510f63f4c7af82cf02762692303c2c90e41149e25890fb21dd0dd629091e7216619144a58e6706ea427430790b486eb0f4c1e790a921260e6c25842ed858a55720b7c2f90e1e05bc27891972ad61b7c8a587330d2e1a4c35e8bed0ce2252c1ba894b0c7e07cc2f98f1d09620f5c1e280cd0db905be38782f90c0e05bc610860705f222144a580b10a4e0be435e86d9061618cc387927f1ac20d3c5ec82ed23c5149e3038d6105f2221435e830b129602c436c86330e1e2f647d882ed0e662554704834f1b023cec05e852706e61a9c5ea95791375221638782f90ce219546c58bd7148615545ed90cd21764a84367863f26722dba36ec0bb1109181e17c85131b062fb20b7c70f05f205bcab586df22961a5c34c86950dba44ea0b7cd6105f205bc35e830b129602c436c863317b2260c176c52b23fe0ac419d88d11a260bb40f584e1022a181c8ac91610c16076a4c1c2f91f621ccc4aa8e091f56499c85c957925b105be0b78d6084ab39ac85683d3214105be38782f904aa1b9c159915b066e138427484eb226205bc97e8671107251244c188c284ab0be43aa87330e1e25547048f39078a0d3c6c682a9268601d431f82549b03478c1a74bd98e1e0be45e2934f1b192f1629582b106762f124c1c7b7198614f23aac2f90a560ac435f833906764a3c5e043738ba6175458743718eaa1c441b884f109f2465c17c87330dbe1af4338894b06e60dd67a08e6d027e26da1b9cfd71cd90dc63aa837317be1d541b9865513060bcc1ba89e9186a1ab453b8b550ab201a481583711746302c37380b4979354d41554a1f8ce2190c87b437586ea30d24c1c6550eaa0dcc28f8d8323ce4bb499280b50b9a046485a85bf00ea399c4c189d3a3a21b04a074983a6ce36040348983134a40ac4d8437594ee0dd4633437385f20dcc498c30b103f19c485d437386e60be438889d30c66252c0588bc917b2290c2e38559048a569455e9115177d0e8e10a8ffe86e70be41b9830b2296092c33886930d320b2c97e804b023e00a41e188c3074602d470f43738e220be41b982b322b6012c08f8101103e0d3a1b9c2f91f6a1c441b989d30c661ab432a8a1f219a20144988b9d255e2d3c8158a70943f1ae499f8375143d274e38882f91f6a18fc45cd3251e690dce17c8fb50e22434c319894b0162274c1b991151f4e0acc8b54373874230bc1b988b8a2d72e2c6178ad722870a8c0f3812aa1a718fc9928119167e2e2c61887db86524b521bac55906ea1f6c4984fb5a63a46623aacd8f1f6a0be45ef8c3513d231843aa8a769f6b434c6c7851b21323ed2869cd8f0a361c3c610509993d231840da8a768c7718ec85d508d84462b8a7f3c5590a962a027ebc3db07aa426491990a29e734bc41a74bd58d4a1a7c35181db0f6e151485c857517a9384e84683cb1cc13826066924692ab06c44aa8d1a93fb218c4fe4d338596012c8a34bd3872e18d4164942490c731b417c913d0e1e2f4c278956b229618e436f869318d2) (ReplayFast.packedGroup 6 0xe943608359050233660398bde930b13b44c24ca584be50b465243258d2e131c44c836522b202fc1924ca584be23b412f81f103d601244aa8ca501062264666c4ef0df60d3a652c1f316de191405782c7022a07c40f58277010e226459a829328352dbe3878e4492ab249c2904875809212c4493856b29061484789425f83e207ac024826d054e0aa491b8b6f061602bc8e4852110ea115c136825f03e207cc27682c719b211a46b6910b074a1b041ac895488af12c422b898587164af4587487580920c2c29080af246e30bc25888750e661b444c242eda7e60bb24c2c52122aa161496c90b690eb012415886c111a20454587915906ca02f41eb89850da221d2617c56b08d52dbe024826d03e6191438786bd0dbe0564553c4e92261274e2c28976938318544724987a0620f4c81a4977901a42c24aac2810459249e17c870f069d24267ed8ea102763d92483c2f929e6092a481d279045923c658a921f0699239647292e71c56085c7f948e5a052366c7f248b99c5640341e9900691673c7c83f4895938225dc4c489c3063e4362142c2851c751b7602581d30d4e38f42e781f88513242448188e51166225476c8906850b410c1ec904c83174b7c93c4119850a0a24833404992960122076c18b124d012602480ed1e960464295955b105e012407681192ad614ac7a587a10c8a27f447886dd016a22e236ecf4b0d9a20f43ea90ff0dba29d4988865315da0c7c4cf48f181da0464ab586450c8617340248f4b0f424c6c47880ed023255ac32286430b9a4c6c02489fd1e961b3441e87d50dbb43fc1b684df186504660248f4b01da51a408c80ed00923d2c3d086dd0c8a07cc05a89fd11734f1c7f18f4b27662bb418f8a748dbb046438880ed05f2465c36f86970d321a5489d81f31e6904660248f4b01da0464a3445e985f2452a08cc2c90231147e8a793b2885719844ca4119809210ac32281f301da3d2c3d08bdd0232190c32285e90a3e17cc0fb8f290c260f5c6608527930e0d1a28fc2f313a510ae07682f90e1e465c36f86970d321a5445c913a81db012427880ed0a3d0e9e388833723290dc68dd91bd069101264a5804884574344750948107b210ac8764049874e556c1b886c509f2147c11587a112aa14ac5b788f112aa0dc4362851f09f208ac1d3955b0a562dbc8b78049154e149c36e4b6fa84a083482948f1816a524a293c52705020d649eb90f6874f2dbc11583710d8a147c27c87a1074e14ac03988f107421cac2b3845906e927e610c905a874f2dbc38883710d8a147c27c87a111e2013c1d083a7222a27e2478c3710d8a147c27c822b21a23a844788c2f00e523c617988f096df0dc436284f90a3e08ac75089550a5601cc3588b6f21a230bea4083d921da3ecc65e4b6f8d8e20f43ea836d276e231c26f8c2e94070f6465e90ec92ab0b24478c22b06e21b1427c851f216508ae1b88f750d8a147c27c87a1045602d44aa86432926548c36293110dfa1c442e085bb0c3215cca56834c86871c442e085bb0c3253dc2408f0d069908ae1b88f750d8a190c1a189550456556c4788a03154f0acc9dc804d1189280e1b886c509f20d0c4788f750c86255411586cd107a1f541b682f314061bac26f8ff694071b341b686a914063d5cac394b0940720f43ea883f09be280a4c9c2c51325280e517879e91e30dc4362895526221be432994c288bf0c8c8da422b8b9a4c6c024c36d0cd60dc4362851f09f21e8411588a719d23bcc13a80492246117c462904688bf1b1427c86cd107a1f54358955b047e0324066858d021e150498484df14be19548848b8a845719ac5ec955b0456013408f8029020245c4478845f067e3bca115d4870092117c115912322e215c405b8f0302da32924aac2c906851f165018b6e8dbb1b1427c86cd107a1aa43e28ac30ffe280c5fb8aa686870dc47ba86c50c86173428f84f90f424c944e98343199a34a400b804d26221be432982cb0d321a943d086dd2aa23b5c6fa46dd853e0d2c14786dd22c20f5ca7c924c86870d0c1b88f7503ee4c9408c86c50c86173428f84f90f42274c6e986d1069e0d1c37d87111642255408f8cdd1d15261e70495b1237e12e21a1c3711eea17c42f9932502321b1432185cd0a3e13e491b8cc1130e1c443d083430695261e362851f09f21e846e986d126320d0c1a586fb08da1ac49b491871ade0c7c314c31d130d0d0e4e983431b190ef63149069077a19da6eac0cd052250226e9c733056234ca6e8c5d30c5648c41b54d8384be509a6c0c1f9055600ac05d85bf281134ee1588bc18d820ba419d82b10d822f02694cccd264a01348908ddf0df23082682c61306cb0d948ac955c998319140f98d190c32033497880b50a3e13e43d04c218c320d3a493c9271c712c8614e926085cb0b9498b49279c6a0f2c71b48858e1e1d546c6418b83160f641e9903e8317062c822460d9ba2375c1e58dd28187036c0df406787b20f3c7aa405d86e205bc02e856500ce13c4061894b0c1a471426388851d2232f42d8c9270b6122162788565059204748e284c70d421a5c8aa894b05e6190c32295231bbe48343128cbd0c3253dc36c8aef1b8e287c7c246d989e20f6c1ea8d4504324002312d1c50d421a7434b894b0db20f5a306c4f105e615944a581db06ea455c16484f106ea02bc3038e310526)) (q (ReplayFast.packedGroup 6 0x3400882f9052a02bc0248bd9211e066c29082030e221594674865329860172176c55b134d066e02484ef0dfa066a101c01100922f64847800d00220a5405782f303361be40e2c8f11c6106f63108e308337004417c804900aa4714ad184b105d9015600882f9009214842748d58801b012414a801117b20be417986450c864c4452c95230bca1bd437c86fd023a0b1444c80ab09de33e435384f10a421abc006805503360cfc30c93ed0b7a35b42b9888317e22b1443c8b78833713bc2788119861a046201bc1190a4213c401b4119958a2f1c52682a3011e3b9202acb2f152a08dc596400d80220be4321804917b2191414a93110dfa0b1437a85e5023a2264353861509de148427881151a0a2c3c1b58cf906a22964a9180ab0df2194c30085d905e604d4268805d06e2003401bc34d0b7a0c8c2b98818801b019c076859100aa0cfc9f685bd023238a40cd800d077a183471783b5006e071406a844d059e080c3b787730f5a1dac9678383037a1e04198444d9ce20f2c739442392e60b3c40c43bd879e0f6485e8ef71f1a3f2c1678850801b4d1c0768119077a18347378dfd1c8e38bc1da803701ee05e400643bd9f7e036c09d80c30eca1efc10a8e4a86e313c430c830d88be0d3214ac2c90021097e7b682aa80bb01744fe401192960042115c585009e4b64875416f937e53344de404f893a12644e54011802205bc027852b22b61c446c640f5930e38ca033cded00ce08aa027c011009203d414a8019077a004414a804902de03d402784eb0e220dc40fc82c709ca075489d9167015e074c361825f28350a5607a804902de159414a85f30bea02bc6ac4295809200440b780f509d61c448cb844c81eb01240b787110022045421180f5238a131c1868019114a0a5200ccca900310a568e284c70d2e1a8438886df0aca1a746ac830d0e7e0dc49ec83c3023a07e47d785e90cde008c25684a514560a54116430d8e22471434b84c70d421a748aa8565058e045408e8f7b20fa073c19d9159134903d6186804908ae03d40b7856509c2144c008871108460b1c1b885e903de187c0578d590bd6505230fc01102de1c4402485650bd217342fb86f50d4e42ec30f863b24620a4414e83488c770dac58792b1283517a60578d590cde11943db8a1719b1115e07a804902de138400882c708ae207c2e6920f0dea17da22bc513089b539469d86710c750c36008830d02dd03d6024816f0a260044388856508460c3407a8dcf0be2334c6c640f58c8a17642f886431ab2180469d877d0f0e1d2c07a86170efd108e91b834e861b1c441a7834b051e34620b7c04902de0b2c15a80110a56456c00c8b0f061a13ac1ac8f69071655ac11684b12b010c360b7830d2ad60124ad182cb0d4a1e3c25884ef0dfa1a8c2fe915b0a56240a176d3110513434475083d921d908ae6f88dee831b16141eb897682df0c34024816f031a0044321822b24660bb40f78e7d071e12c45878281259a32a41444325889a260a0c6c049061a2dbcad18011031a0c942fa81ef0be60e3c1cd8457161e03049668ca922c20a04144432596de4bb20c6c18d061a0044024811d022a0b1c21181ef0b9a17a42fb91730dea0c922f4c30d0022063421181ef009204741638b6f0be221d42f495a31be917a62e691550c2e18541eb95a30f421a9c44c8ca9234e0a22211c049023a2dbc3228419283506361868b6f00220124958818d009e097c1dec1ef074b0e3c587425f8c8a07e420c802b1baa36020c6c04900224ac41b99237061a2dbc8aa83a5023a063430c825f03de22648b943a5861a01240088b6f246e04740c691550c32097c0f782c7022a0e941eb95a313a50e963db81591a09097e32281f90832108c50b802b1f2236020c6d1550ad61e3c34b86a1098e4d2c334864508324f62008c04904be14ac165869f056a0044106818d0e221594979863f1ff9063616582b50a56456c4488b0f031a55ac32180c5045608b4919838b09620a020c6d3430a4218fc48340118092097c08e82cb056a1a7c295818d0e22159488a92f30022144c4d1834f0d461a641538b15077a4f620c6c04904be0474165818d0dfa19ac336830d00231a94295956b09de19140088f2a861b14840b7c6c5009205bc4fe418d85960ad48ad9487031a09d41868346831b0b2c15a811d01062c3c351869f0a560a9c1548b15258606341de872110ee191212fc049074a097c0f9863f015e472413695512372506a226c7b7142d0e9612f81eb03e6012431f85e901122c3c1ad822b0a420e9497a826d089917a612f81f30c7e1eec4aa85e9130b568c33890f6845717a411543a58a420e94349824a8f7701240f9825f0c7e09b40ac83a50bd20bb6ad195ac8457455421182ed0455108ead1880d0b0a43ca1d2caa70a41097e024825f0f6e0e940f881eb01122c3c014835b113247142898711134602bc8e485e104da55441b8946f053a37421d2c25f009207ac0448b0f06b6108c91b83a4884701240f581f101122c3c1ad889912aa33321d2c2a9054e09b40f581f1011222641b987b703e60b1c5879231074a12c4211913b0c4e18ac36091ba8847105429084e90e1e44c470287bb0efa1e1c24b83cb101a1e8a1d2c56b0845097e12f8ca5285a23b40f581f3009225545b7864508ae02bc5b781f103d607cc16389852216) (q (ReplayFast.packedGroup 6 0x3478392df00ce190c3d0873317be026c30a88e5053e02447cd409b978653e4363883d0faa264c5e68bbd0b562aea048cbc329f202442d18daf0d162f741218abc806716144068e9f1ec600cc7ec40738dfa259a033c9b3138626ec2d589888093004432185cd001a046c01b8f0725be1e841eb86170c26012497986ff03be17c402dc111022e0b14aae8365019a08ec0f0404982364b7c32183d70c2e0a14309860f0f421bf498881f30586557406680bb05563a8c10b88b2806f0044006811b006e15a43888b27278a0bcc24084f90f4202d497994f7096a03ac0c793c50ad2163c0b18342806f003408d92df0f4212c42b780110cd2016c6e695b1006e14ac8ff82f303e604446608643026617843008d3b040e3674aa681df0b0a518c36888bf25b211bc8408e9f21be433c06e8d48806f003408d84b1002219a44b3800d096219a48ea91211982077c29340118c8a003408d80490e224b7c0338289006e4b7c1168073002245040ef4067801a046c024871125be191437c86fb00b6520466c82f30259016e25887b708fe11ac04d84b880ab11fc25c4049801a046c27c87a1009215bc89580551d522c9c9e28f07090211742568645031e0b240d58bd724b6414a02ac049001a046c27c93910c8a0154144822d00b614aa02ac05500b7191400680492722046c27c87a10ade44fc5f78067045a261417994e51a750156024800d023613e432293910a5608b4a40847f25e22f5a024c00d023613e402493c51e0e120425a864501e23a843a68bd48093003408d84f909621914144801100e600de17990b2802312c4273400d929600dc02a801105e6003417c8cd924d62f745ef8237157900de01b800d056a004417c80490c8a190c0f785ef0bce139427684eb01a2568c3d0805b0d4d00de02a800d002200dc164801105e6009c00a8bd905f2368c66c403780aa012400882f3001a0ad401582f90c8a190c0f7952314b217442fe8ac30dfa00dc8aa84ef0f621a5c07695a3037a54c4a7b87c10232075c18c8bdf29f2066a0dec01105f2568c32285d103de17f437e86f90b81066e3e291c681db003400882f90c8a17440f785fd0dfa012401b84ef0d2e00ac52c915505e6015432195231586005490680ed092654c4a7b84b10c3204640eb94dd202e3b2c75189f91589046650f863081db0034015804900220be432281ef14b200dc8aa843100aa1ec417986432a46009c09a8895177e383c71f403780220be402a8643001a19140f79523009229642e885fd0df21bd400a920d056a13c42708cf9006e186408c4037801a0ad400882f90c8a07bc2e88643009217f437a949d0c2a0784110952300aa005427086af19f214842788a5917ba1bf437c920d006e0a2c2de82ab06562f7c363883d107647748828b2880bb0c7c760405580220b240248011001a0be402a84ed09d603b40cd805d19661164057872b19d2568c5eb405d80aa066c24980ed0092003427584e5056a49ac1cd85d10bf218649e3805d0dea1a9c3578bd70a0a0244151898e833703b40248011001a015427584ed09ca0ad417c83750502568c91987a10c42414a076c0490022003402a84eb09da139417c86450c8617bc06895a30155034617c81da81570ad4013801517b21e8446b805b99d2270202ac00d0056004417c804900b6015403395a30b62159465e8e9080cf4344a408a031d41015602d801105f200345ec80af00920bcc15a852109c20154388806700ba02ac3088370815719b438884f1015e00540138da30056034465e80ab1dc20c32068ca17064a06f2055c5d50c56473c0f0406780b6004417c8bd9015e148438882f300ce0dc4a7b8bed21920e0a033c05b0022003400a8bd9004e368c057804900aa194c27084f1056a019c0eb8621142e1b5c9b0866f04e60ed402e4067801a0ad402d80af0baa00ac02a81e11c62098c14582ab0c3202ec8b08a1680b7003400a801105f20bcc02486450c86548c52c80ab00ba016c03381d70c2e53741eb861901a21b642828dc7131d03467518d450432405a033c01105f24c4437e804900b613bc006802b0c8a29648aa86432a4617940338cbd22c2189406680bb0556568c47240678d2e0f5c31894f7143e12c202dc01105f2191402e804914b2003400a86432a4602ac98886fd0df21bd430085e505e6009c09a82b509e21484270949d19f2185430981e103360cfc30c946b051616f482380ed00ce0aac2b98e2901a2071402d838b089a0b3c54b823716750e2e73782cf1665071603482150846392c7648d491d8d066e278830c801b00340cd81c4852b26cc24d89ba838b01240088bd905f20bcc08a839f19b1066e00882c90092047414a804900222f6408a800d0336071405782f3005a0d641c5828122ae12c427686070a46356214ac04909d600320e2c049002200345ec83a483372f6417c83a50c8900360088bd905f20bcc0248295022a00341018cd9001a004417c804917b20a5405782f3038a0834847819b0f1e015427885210ca60dc402e84931c620ed614f905a8707349c80743718022012416282f91186285a101c11d1b450716024801117b20a54847800d05e60be4a128cd903361e3c2908711038a01240088bd905e60be414a800d284a33640cd80af211e04743c784f100ba01543368653053e0c94249905a8337) (ReplayFast.packedGroup 6 0x147c31dc63b29a5147e9e38c170d8e210c38f880f107a1f5428f8d6f145e284495a8abf1f9e2a6a31dc6610ada438a319d0e72511189660b8624877b4eb41de93aa85b30b64a8246258d8e210c38f924d0cfa0a8c312849b1591189655891091419188669b899289f719b46548d6d19a2545c118890d09f5187e32a91068c333afc2354617a736137230ac6610d5a20dc3fa8c6b17463c246364343868631da309d35f2b091846356835d1ac518369cd91128c0f2fa475f8bce8bd7556c22645e98d5a30d21efca2916b62da4047841b1df50a5656a8b0b15c60f7c583404f809e0a522f3d34b008a54fc051846301764cea2d8c8551c21168e022811e8a6f04744448b0e8a4f15cc9594383820a15741c145238a3a44e2290c3ff09dd144e08a811d005a21548534509a4f64cdc74344f58d0e08b2276cdb517c241ba273d53f08c5139633e8493258d126624c85590a9e2b62267cc3708c512b65c584f51735129635986b516891276262855f02362f2a24cca070a96282a237c551175d119e2ab8b8e88af4d8ca5e444da7720f5ca244423872253121ebc0c9047254421e9c377266a55521ded37b18210ed6974913685c702841c282e2874b382c067439f82763d121cdc4af0b810e2e1fb85c087073374a148bca86eb047412a43718a9615645364365925e4c3c4fd435d989e42345cb43439a96323c40d8c82867b1a5c34a836a866f1b948f443258d721c14ac4885e85bb0b743318665158d0c2e965827485bb2b743338bf8859f3f9c61e854f14d5076e0ed8c4e8513230411188fe850f2e8ca3b8aee850b395442c42818cca273212fc65f0cba308a12ac8992201090e2aa8c0c845b1aac9a8422ba412250418a41e1961a0c7c54841db86ee30a20ebcd530ac23af4016416f850e05ba0e2c6b916cd06f627e8bf28353514429f419b94ce0c7c56f418d8df61be49168d2507fa11b20c5c15b01e105be63f8fcf189904b637d818e823339ac7dc813b1e7d03c619b904681db140c60140eb863e0c6c4ba40d1956609148a740aba3820d3204dca931e9228f2048c6e710ca2c848d440738222045c034c2c517d61a9a033c4eb2925017e41c8f472891016e49c9458806f13bc37e85fc80673f1c741813b1ea100464a5800d00660be4008870f006e046c28d8dab1d52044402d805f03e623a49e986331109017e0068011006600dc17c811b0a36045c02d81111b5623b41478ea900be1afc19d8707128e2f1202fc00d002200cc01b82f90236146c02d8dab11da0a3c3e6800d002200cc01b870f05f2046c28d811700b623b4399856f1b560a3c16381e302223aa40c781a924ca497c38391150ca616f4724805f0616330c12a957902dd017e3678cc70dba14dc232405b85f236ac476828f1d5214ac7d6915b005651643fd920122f60aaa01bc00d00661c3c17c80370ad223b46d5828f022e017c02d81f31ff630840c785bd1c92119c3aa80671b19016e08b852b00b5017e006803305f200dc4768ea90022044408b80690a560ac497a8ffb00be355431f4069801a045c019803705f236ac476828f0ad21c3c02d8ffb031e06a492f826d067a019e0b18c2104bd017e289870f0d9e36ac4768569031e06a4932925f0d4e09b46108bef0b7a14e4267405b85f236ac476915b05961a7ca0991f324024b2201bc00d0022046c28d4033801a1a0c008c00d00220be4387914b2ad6465c36f8b270e661a4c08d8d8f006617c489885630b0a291a019c01105f22dbc31f914a8023003401b82c9001a046c27c8011006635f4295882e806f046c01984f9216500ce008800d00662c9c01b856f0c8a17cc1c68dcd1f5900de019800d164e12c4ad18037136e013c85440378066003400886450be6046c8b8852b026a1b42019c01106da00341798bd90c8a190c08d85ef0be613e43d080330ade0e741c68ce9123e3b740888733006e239430a88d7097a016c4e194171369016e28482a3157900de00680110c8a17bc08d84f90f42328c019856f0be633a476e81df05e60444321803700be019c30b94dd1172016c72c907f07a641ea033c11b09f2239202fcedd0ade13e442d844b2b62063c68b91ad280a12f447282931d9626444c69353132d00de00685ef0f42328c2b785f319d23b745ec838d00be077c17987330bce3e6c28480ab006e537402dc2191d4500de34b805b1ee208a43184033802219142f7800d023613e43d085f30c8645c401b8033068a019a019c00d05e604d43d08ca30dfe158c0bb880d0b0a00cc8094037801a191408d801109f217cc3218037068a1e84033c117058a27046834037801a191408d84f90f4200442f786ff0ac6328c2588643058a0d7467c822b00d23a8a008c037001a046c27c90b3002200dc0068bd9059217ec024c5d10b9e017a01bc00d023613e43d08011006e012429591ff05620bcc0f981ef0222190c69d8d0507ae019c09992e305b9019e36082f317a20c8c36891b513850126006811b006e3c1c96f80110092475400c893f00e61be4033951909f61edc0c64073801a046c01b8f0725be1e840088dfb00cf01cc006811b006e3c1c02487330022475496f86d100cd01ce0068049006e046c783818a8093350c006811b006e3c1c96f87a1002237ec00886430b9a003408d80371e0e4b7c3d0804900e64bcc37f86530be2)))) (q (q (ReplayFast.packedGroup 6 0x13f4ac341c592161852068c6630cca2a5a054c5750975003606880a9038a00345d182ad0ef64d9c5aa8329050d071605480d1001a0ad43528011220248fc04d81c50d56319a0e2d3ad106e2e8c142845116a9034605480d1041d05be4858a9681a3003405480110d4a0ad48808309052a454435891c71216288a054c00d0d460adc15a8011112617f437c82c51b19003600680d1038a0eac9f08011020a04049b3809b0152567c31a86fd284a53641b68c350bd21832054d367013600a4013820d01520e0c0b741c581a200340808105038a083a11ed29100ee4a0405c92e0841f08f412c41c580221ac4107959f0c6a4f1c37e942529b20db45d291c7145e18ec6c840d1822a003606881c5060a047c00683aba47e1dec9b3809b0f3e201c61a83ab29a6319c36b888687570eac36b8c66801b50c40064305838a034408f830500223d6c11ec6b1047a4da41efc7110cde540a182c11f00223d6c12ccba50d6208f68a88ec1145e2acc364883d10d60ddc12c89c7037a442452841c581a2071411e83df174648fc04d849d082a0c149d68a7715de2d5422887c9106e1aac643844918450f7e06881c5047a45441828309052a267c511845110763792184c6a90e7e1b3441e883f06120f7c9608aac87bf0c244ba8a01145a325436c4309a60245fa182c7110e0d08f611e8635001908f6a12838f17d107160e2823d013648fc5d1828594ee319c3558b551332316211ec1c5047a0a1412c8295863a0c6c5044285a2a21ac47608a1b25ae303c5bf86c9107a1e143c994ef1ca2079c15185290d06097211ec23d10a20ca412cc99b146108f68a88ec114360ca45bf41c581a200445e982ca81a31b0c06881c5023e00fcaad823d041a00449e38671041e026c9b388630c2220dc142879117460964182822324ee2a9212cd0211fda0854727420fa78e1ac40fd888f238d07ee51c83031fc507163728606828729dc5d1830916a903460e2814322a20ef400881fb01a2267c12c886283f72bbc3908624838b1b0c0e2811d17d600441cb85fd0dea1be435386fb11323dc4a3591d70699050e0fd8011041e556c08f8fb3041a00fc0268ba50c7a254c27882950c7a02bc8a886c30d6238c414f822f1e6e050a107c0110e2207ec08e85650a220e6c2b2863d015e1c320fdc1fb038b556c7d9820d015310c4008851f278e218c0e28c350bd202a20fdc71100220f7c08e83970a220dd45f591b327de17f466b81fb041e0324066858f1fe2124c4a580110982218c0e28c6b0b92181440988291b690f7e1ef955b04790f7e00882211e8604741cb837517d617f40158653045208ec21880c9019a163c7f8849307be252e04d888f90a2223c8a743df802213044318c6b264e207440992b5154a0f7c59e44c18d62471c26092d688571954215494784ea4aac4724943921a11b21ded3ab077a079c96b40e98cd6556c4a180e90517516414595329287556c77989431f425164938494384ea09cc335804523d923c6112928104e50e6e1cd894a8bf319a447885f88e431c845774941819610b20d9c225036609da0e4d23503911dfe4f989f10efe2682491c62f1b8a38da481d449016e4baa27dccd1070a13ea478d3150c85095e151825691d3198400f48d79c9a4c5a3e0d3b907ae1f02461c1d31a1d22fe2a98551158d22e68278ad091672ec43bf8bb2912b011c7fd4889a1b6535a3afc75f16b92216620886d18311df65c1904f175d1d7e5a0886d166d1d76570877f1531185630a8b928adb15b45704615972a1dfc58944a5894a4eca062d26d0c860312252c4a5238d061e3be81870c2a4c2436693b3107a210c18e87d5101e1d747e78a7d0efe28823aeca67256a287230ad3090d9a4ecc41e831d0faa18520c3c65526121b3441e87d5030e18565348fcf14fd061e3ea86690ebe061c7e789ee830f1f543ae86ed1f9e185463981f3036a061ca43475f988630ec3af89dc8efb22143be899d0efe3b3a3bec88511121b3441e88430faa203c7e7877c911f1dfc508488997521dfc58b4885935e2eac5ca8943176d21e64bc85031f511f164d68baf0a061f1243ac41b0f1d2146491831b22c520be91186431491207e1008ba88daf1b5c61a480d901a2a042a68a5c901b156c2a78c1490131aa43cf8d6f0fae1a2435a84d9167d1fee31a8f308f8b2ebc58d8a37170626b46f281b5108a1ff4a8247bba59a430c8aa473f8e7e2e6a3d8c22320311e3e686888f25691e1e363883d10861f544078fcf256a31523bfcde526fa4ad23becb13256a2e4a3b9c20d218a3cca3b7c97b0a0629ba309c6131c451d5645085c08e970b2c0f58b0e8e7f140c4d44409890a1022328caef011e302a30ad3e31f9e3fda0b7cc6d27c219440b78615189909669f082588e432b9c281898e8e0f19bc70246fba1922f6a36ecf9f1e4204ec71646d786ee302a341cc01011e29b214ac295186a4e6c26c87d91012319c44390db19210e6e1cd91488ca32a945858b010dae2b5212ccc6b0b9205bc5528b010f7a2b520b7c2a30cfe209c41491dd10263c2495a8b1e815329dc577939b01360a8c054822304b21f640b78b552336194212cc73b102a096499386828db32a0c5068871146902a65dc8b1f175a2e245dd82010836023c81380a91da51b5e2e487bc8ca317243284683811e309a28fcba5182e) (q (ReplayFast.packedGroup 6 0x33d441e938d02de0bec3ea84d9094a1a2c261911d03ce079445b88b50e260c820b7c80502de353c5688871170905be86d816f155103be00e809101de30fc5fc85ab15b903be048801d147e1ac467a883d0faa1364345809101de320c5818c1f192a27d2077ccf510861c7c40792030ebe039e8278b3881a333d441e80910d8a4da4068887921fa269ca6b40d1a6d233d4421880f107a201404880e701a20b74252819b0b8a436c9018a9881a34da467a8843101e20f43ea84d9271a1a2c068911d03ce03bc54b40d18cca0344077d20315a1039e0738c3f05ba2994839921081cf4da467a883d0faa136426f868b01ce129483b8a8b19ea210c407883d0d5203bc93a9203144903be67a8843101e480c54f40e799ea21143fe8843101e0a040738c1f24062ce2073c6670886283c2d38afa803b0d7c358809101ce13c42f481871e0e03bc00e418789e2006400880910d8a0034aad820d0c7a061c718841325c608bc2578b1c830f0acc0088077007e02e4462818681cf1c4404886c5061a15a431e80e7045e08f419f866f1b5a51e46ac423da2b63632073c5690e22219447684330646562c073801d103241e40c7950f0ae608f41628311074d0c3600c801106be0244362800d1f6618f4186928125c608bc1e38b1d095e1032186c711061910ce432958b1c610f7e14e834c86bf1b1404886c30bd60d7c30e836d0d62077c8a886c70bf617e441e435f88660e847fc83df0656446c953844906be3cf40d591ad056616c22fcc5f912d2353a2fdc6b10d92210c38f9151147e4ecc3be831b2b0e2a7a2fcc8051b824c3c2f181e715bd17ae0488fb3223517a616e84fd0503546c140924a8bcb1b9496684c5198915c65f58b76812b036404a45018a021702074c04501d114a62af816b2425147e31789231c49144e288875489b747c41818d4e834f47949b892ab034d130632a93da893b2f3c8aa835b17d111262b488de8857163443341a7834e0b9a1ffd4f529c614fa1dfd45d005d0eae199945887170c0c5084383835e3eaa184c97b0a0a290a0dec1bd138d0c161fd838a856f18d41df429587ee0fec2db428b872e18d4a1242858b2a19f2105c1ab019d07161fd851881231b1400f8f7d00e6046c4a78049263600441fd83f71e0e187400f8073129e3df4024931b002249b43fd83fb07fe19ac3d080910ac633a44a3409180e6046c362801f1efa012498d852b00221fec4a783fb24da044416283ff0f420242074c30b1f4202e411f4073803e01cc678931b0b9a14ac0748cf51086203c14a4187862a03c419188a120a23942074c01f0cd601cc67891d526361a6c35180e9041633d441e87d50a5617340c382850ac2071467a883b220a2dc2142c187003e19ac0398cf123aa4c6c34d86a30b9e03a41058cf5108a1ff43508571050a0c8c19f8e5104f609d42b98fa1062202ec7e242858ae233440228ef3053e460412ccc5f14ea279c3ce8c08841733a4453827b24160c520c3c01f00e633d4421880f107a47743ea931b0d4603a4295866b0b9a1a6c2e18cf11b5a02d49318221030e07167e786b116961e1c62b41879e4a19345a39203189503a600f807326361744351866b0b9a1a5434d85c319e214aca4386b1008a231407480b50d92210c4078187133a480c7674187803e01cc678866b26361a542e691d50d46174434d9487008a231407480b50a56071438e83451eb2061a0e2c01f00e633c498d869b0d461a542e685d10cd6521c02288c5051603a405a852b0d621b24421880f044a082c15b4073803e3df4008922307320e2448f88c500e6519c18a4073803e0044911955b0cd60e641c9830b290e3b9c11f401f84b2007c6548049038a17ec0398259003e32a402481c50bf617f437c86fd050a456a177d3c508024e4a142c1df1b3215cc2de82ef0b75083e11a8a2a838b096400f801103be3fe4036c5731b31007e295801f00da5094039c635002101b600f825902361b14008959f0ca601b4ad4890b21c501b69ea836d00da01cc35886c7107a1e4c2ab8b3315923024aa18b7c80e72b5c11b8c3280db1ac4363883d0faa137c4048ad7063608dc5ca401f8a5609643628019009217e400f85fd0df24f1ca61401f8a56096408d801f050a37cc35888e929a9007e12c801900220e2449f83930d620db408d86c7107a1f549e3801f09be46740e28ff929c601b43628259023600441c98019071224fc35886c7107a4f1c00f87d506da136c25e86c300e507161078b30803f1ac400f81c51531024636185b080db01b40484287a55650ca142c42b09fa3fda12cc52b04b21b9c159915b050a0044aad93b9118a00fca18820d19ea210c40782ad050e02d415b428784b20acc8ad82852ab60ab467a8843101e00449dc88c52862083401f85eb1c620a1c2f28dad056f1b1414a851d11c90a1e12c915b050a0044159955b27722314a1893c703f63b0414386e719ea210c407883d0faa1b14361829513250ab69f6833f06250a5636295a926aa4ad46bf428783362fdc3ae428584b2456c15986e700321b1408a811d00222fac1cb8bd30bfa1be437e86c3293a2ddc2899263046a519c481904684b30064362800d14b200449ea85f90b861a6c05a825910a226747ab93b30caa198455142598d621b24421880f038a083c9018a111dfa347a107c77f1166) (ReplayFast.packedGroup 6 0x340f1865d0d62447434585c717fa296c12e89ce89b7003426d85650022078c8a88cf5107a20142f1836d1d6e1a7438644db80be00340f191510d62447434584db14a20c7c563825d1315136e00681e322a21ac407788e908ad017e02f86b50022198c00681e31ca61b242e3883d100a178c1b6837709b603bc27a81eb03e230cc4a6825489eb00448a782b31e8e20e4a2491cb09bb460c53444db9fc6472c865405f8022198c00681e309b603bc02f81eb03e2198c3588cf51ca620f42e3880511c2178c12a8377168d017e33788511b5a0acc02f44db801a078c7cc8a1b0a224554358881689870ddc26e445f892615cc7114457a5b6155c2ac8a04888f14442b287110362170418284a71b41110e2b294908867176422b442b94f2294a207c55f24250ef62af9248874f152452a4109898e04221d2c7890db50d7e37986f70dca16142e084a9158200bc253925c801f1a94007410d82e2043215ec63520e104be15e812e86871954a6142bb8cba5332140c0b31e4d09762ac8a1884b30aec706423da5a64d62106c6fd04de061e73c818e82df3aa42b48a45074902ae6ab92c880cb456c1598d6d067e061a006c0110a5605bc00680910d8a33d441e8843100a477438f90030156046c032820d047a24bc98b836d04b2187428e92ff27b6088414f82190cfa09cc24982251d46104c307840a84b333d441e8805125e171c801883b220a210c38f880f23ba1ac426d8ec125fe1c143d582ff1622480c5c2423d82de02ac106811b0d621b1430e828080cb046c0488cf50d620034032825909e633d441e87d50d621b1430e823c84b301948018cf50d6213cc67a883d0faa1ac412e8326815702440b7900319ea20f48ee88430a56003412c83430ea64f6c97f86f9053e08840554343841a33d441e8f9d067b29d4186d10d17410b7662f850313cd02ae13980ab1f4109660b7820d19ea0044358800d056632a416e8115023a13cc19e8d5504b20afc84790c3161e0ee41b5842f0196512418a83230686394212cc00d02de0b743628091041a0c3467a86b109e600441af84f104b10d9676d858c84b333d442287fd04b10d7e2af91550f76484c1c3823302d210ac94c8272867b003467a820d05ba1ac427986c50122400c295863d0d860cf46cc834398ae15d462f433d99ea1ac427982b3107a20140088091067a2ddc2758d990ae635dc9ab935d06d208cc9ac88f108190cf6159852b045600448aa87bb06da08cc4b4836511e232242818908861b0acc08e8ca922b61b9c008852b068a0cfc94083151ada098c149823312c638146cb90c309d25124065928d0826102c304863c85db32a411082331aba2c3c20a83b906790b761068cf5108a1ff435886c509e6187412c4281986621b4604425d89e208f6619886d1f9e304a0c3c27324160c62074c0e9290d05be295818702de08f408d82ed19ea210c38f809105ba316c67a88450ffa210c38f825d209e20ec882883d23ba1ac436294d10e0a0c8c7e68d6d04422ca211ec16f19ea21143fe883b220a210c38f800d0482024451f828102ee08f487e90031d820c34827958716b90c363588baf11f223dc3cd8d7129be541415082a5218e1d0a11ec091147e33d441d910510861c7c41e91dd0faa0bec1598ca900ca43f4801830d209e4f9461f823d06850c3641e87d5188e3f3c63c428185020bb6048865f05da1e0453842ed81221f12140c091147e33d4421871f0566400c14082dda09e2a0a140d0fd19ea21143fe825d05ba0c54462804529820a0216ed0fd08bd0a0687e8cf510861c7c41e91dd0faa09cc110904f28c2245461f425d990a1e744fb416f82de061a106c7110122400ca61418781223012032c2b3081e0194499416f8cbe37ca077c4f5238d03462ab8377285e21b2006c52b01a2003408d80ef0d5233d441e816f0cca083493a8a5119ea1994421871f030d083660182ed14dd05be08d8ae715922824362872119ea21143fe879d131d03be048816e801b0344358800d01de22ec1068bfd19ea20f440280ef110e19940f3878505021bbc22382a304b90a0667a883d01de0a0433288430e3e21c40c3922e85031b149b489a710f2298c2d58a4e841b1ac40f38cf5107a201444388bb06ee47c410686b10cca447434584fe841b1b1427e89c481df03bc5638adb00a233d2077c6c529ae1ac44368ac8801b034404890fd01de003461f85ab17f1003606880ef012243f451f820d180a33d441e87d50032034400680910cce3b0418d85ab047b4b145d786e70c42456a106c0ef012243f46028a3f0cce3b042d59076830f0a8c6b840d181221b140c3856501a1061e5fb80ef15ae2b24358932310d903be0488ae8803b0ddc2f1400d81de007435880910d8a33d441e88050032046c00682b322a205bc0c388bb21b6079c88e85c30d161b0c5bb83bd16be269c4ea8a7e830f33d441d9105107a477457582b327ca2bb20b7d15119ea21143fe93ab1d8241dc4c0850302de0c7c2d58a5682df283c3ce8ace81df00742b280910d8a034608d8019001a19bc669401d99ea20f4402801d01221b1406890fd11123b3a068c6b1003a33d4421871f107a201404880ef01a205bc44289db17f6325456f416fa752436c8278ac681a303440bb8cf51086203c41e809122a217e41bc836f02de2cc4abe8d4e82df))) (q (ReplayFast.packedGroup 6 0x98635f82f50b4d054634d815103e63cba0a8c6f70dce19ac428826103da17cc132874708da1e940a842618dce2144372869f0d361a4c34e866b0fe20e4c6ca875704c209ec0ac933302a1098637392e90eb20984109877090a31a6c6d886e5016619ac0f98279241a1c747fa8d3102b1169682f8c9a883f15bc2d2841f0a792116373932d235d02ce0598844897318e400840b3811202cc0608ea90b4a4e8c1c984b8908b19ac0f980490bfa0e4c0084841921a169240cc2b322b648f411581188c2b06d430a48178ce2202631e90ba83a30bcc29581d11b0651641a347f786664794179852b1b060d1a317c2f50d7e004489e862f0b4d1fc62fe86f50d4d1f269ea900a8f8b0b24a8747bb89022c923d4cbeb29e11e863b3920501ee05543cec5250b09146696f85192b59069e19982f3034d1e6e3308abe8c2b13dc30a478983e60242178c2b9050e0bc23c3c665157d1dfe41f8de48ebf0ca425690150ebd1df6ab38aa48ebf0ca44d8475d8df2554a3aac517002108ee0ef823a81fb47d407e473981060224234413f827a04fc70d471b969215445b147178ff6004233dc67b1f051c4e1bb8da48e1b1ab49c047078cd24c52138cdeb04e244ca37ec0cb016e03242008bc888f747bc3d9847b2a2a21a22dbc40b0b6e122c79b46f38fe2239236dc05300b2398a309c5110c25148620385208b431a5c2d046d98ce21614a3d90b88da340c423d903885130a244b740af8c7a02ba341cf6b2591025e92180968ccf07cc68042eb85621afc2d3811505d634020fac5d103ea3ada31dc67102a118be28a91988c53027ca4346258aea29b22f5c63925e90eaea4c834707560ce42f545d18cd617440f685fc83eb1a840fa88988c431b942b088768c2b41d48c58fce8a271594289456d865615b2276c6c710861c7c27646118b9235ea306c661255a2afa303c333034f069c3608b228bf7313c2a88c8c8b5734dc0f583b28b4f0ac42d585a703d634022fccda52a8e46da2f5c09d019d0e9e1d38adb0ab228322d5c2b10b8216aa2f4d55705d734748dc928f05d6032409945c18562340408b8111083234722d5d55b0b4f169ca2989011a39169e17582e92a96344a1d5c27704f607441d545a18d421a947bd43839ed60e0c0d44595a4761c122bec493293d11ae3db8eb908d5139e45f8acd15b506a62af81a8885715ac2738c2e848729e412141a9898a06a2075c0eb0c5225c21d3c5512ad1090e21583a7048515b68fe8e5e8a931c6c95f45098dca27aa204c4090e0108362b488ed1b5613fc1068d5904d649940c744bba8b24ba417443958a12353a068c05f072a003425d80d109e20b2459340d180be0e5400685d92006046c0f186cd0e2e20f42e380d089ff1c446d6826d0e9912ee02f811b0d8a18741ca800d03c61b3441e8805262e03463ea8c3301a230221cac6c500be0e5427e811b0c3a13f408d84ba89fb028433680110e22445479e954e897700441e4851d09fa56343d080a1048205dc25d87331cce3bac368884089fb36e425d90b2872b017c008839500db12a4036939289f712ac8cf439580be0e5408d8738872b017c08d85d9160a017c0ef8cf5107a13ec1ca823709fa21c45d044fd8aa2317a1cac05f0ade0e5457644fb8d6213ec11b85a1168e310c5ca90050b2a15b227dca992b0e2aaa272cbb706362c22098c6cd026220f442186f90e3e13921cac6cd236a0c8c1ca44f5884a119226dd27f1a4e48c42d244bb8cda15bc67482c91db90e5641e8805125e0db4421871f23ba489433e867f082a124c14f84630df20d32186c0cf121a502a098c6cd10764414358870529364602054c4a90ace14442e0405f80be33d442184db0cda1d4c26d805f002229d4098830d01520e4419e8c5f18ae15d425d89e6867b32a4008866d067a13d2054c3950d6213ec27e8c3b0152277227ed43f18ad13ee3fb8c72872b32a4008866d0ac20cf4ad38be7072a13ec1918e510ae6337408f433d99520acc00884a3095624e4a8b8fd0861b017c26d8a7502622d4c67a883d061a4afc19e430d99ea20ec1868ba108a30c74228430da1fe33d4186883c826300443368cf5107a1ac42b38711222a445c6d68cd30262388427e814d135e1b2c5ca44fd975630ec2ac910c89eb569c5f344db99ea20ec882883d0d62017c21a86ab0bb22c1426d801107922fdc27a84ff09e613f46d48e01156113f66cc8cf510861c7c33e84750d6220ec8828705034a4f6c14180e5107a47746b492510d5613f48f085550c8e4a84457874489ff33d441e880509ea4c5c2e38bf70022136c2ec8b0510764414421871f23ba1ac435584ff1b5215ec6cc93db09e6518433e857d01ca22bc0e38e1689ff017c2c883c90bb22c1421a84fd8d62494467a88430e3e20f48ee8d9927b619f48f080e508ea1ea464d44f597ee2bb226dccf50d62136c5fb84f31425136e35884db09ea4dcc4858a2689eb242c4ff44db947622ec500425d84ba15242a78a0c84bb2bc42aa8a0a80bf00340f1805f0dda176412e86b1223a171c604405f8bb200340f1805f0cba03bc00681e3260a3e7212ec00d03c6017c3588cf51ca621142e387fd04ba317c16e9505036a279a12eccf510861c7c8278a8680bf004402f800d0d52136c0f581f10cba097428882550f7632a44658911112e3f74473425d80be) (q (ReplayFast.packedGroup 6 0x112c8198fa300aa40dc21a84d1072a3c8c235903b07aa34bc719446b86ae04ac2cc94b3243a40e43dc85250902162c8ae81ab084b376c7bc40fb81f64db202ac43509a213ac8178d251c660e547d180db084a11ac02a88b088d7036c2128035025601ac39487ad018e0df481883511979109601a812b07920fa403590310e521eb4063441fa5b240e2095c12b1f450f1681a83c3880240ea021c39500850aae03a8e32852f0aac148903c81af111439a882d01ae090414b41ad8c120f0a0b0c03f026504ae1ca812b026b01dc7194133872a4522095c063028255c481b80ff02c240e420f812b026a04cc7b58bc101963de46558485078a40bc81983e90a5a11e481a412b883e018c0a0903702c240e4ab890310da21094095846b1a6613ac81788b1006a06b48168f7900fa066406d8053208e0b2c237923725c649bc76882412afe05e4922446f86a601f40cc80db00a6408c14191f888d706b407f811b1b56119e09a851d0d7e0ba2095c063025510960318f6b2ae1107e031957105621cca1d5c1990b3611d4439827e874f11149fa8cbe872b16fc81e438d81ee3c8a19bc59f0282337ca9740dd8282014c0cb91b101b90c3e2389032860f3de41879032852f091c7f0901f052e40f20e9c1791ef107167148f78837f19cc7bc41619a1655c2095cd132ae103763b280dd0b3e06fa002c47301be12843e7922924a60012085c5c70142527c24985f881e70bcc2e0401f803e2fdc079401f803e3fa4008810b01e604ac63593d50eae450c2fd412b81e61e6c41391dd1e1217ea00fc01f025605842ab8c0282c330b4095c5510aa62fca00fc547003e1b94898866905f218bc0858547003e1b94898866901e6004489e812b03a62d840b081318546079c3bc412b8a8e007c37291310cd203cc8a18b43055e151c00f86e5226219a4183410b803e1b940e280f30482151c19b9131071a077c334812b074e004417c862f227a042c7c188030fca4ad4098438d838a03cc12081df08cd0cde0798241038a077c3a34307838a03cc12081df074e074c111870f113a098637586ef060e1e543cb86870b11074e6428551188d05866448551189504c65c98551176104ae0e280f30482077c5ca85511765042e58985511631007e07982410a8e042c295812b026231d4068801f100104c617c91310d3e0b2a095d38901e60714334940d21ae20048a186f682174e2407981c503c6042c334940d21ae200437b82a30255042e008938901e60714375810b100204c4a0c8c7482631c3c31c8c988217151c0858c750e1e0be4898923d0161042e07986b11176435a079c1c5072a098409880b30cda03cc63a8771100103ce2a38ebd038a0e348ed86e5072a04c4050866d01660cdc17980f30d421a8c34a810b03a612ec46482a7025a107c0b0804b166a4d72079c547038a04c41ca866d01420e341798ebd23b603cc05982610756033406584251082146423586c124710eae2a381c502620e541c682f31d7a19b436a83ab02ba27221c6c38d038a0e5409880b304c231d40688800871b0984377838d01a21c6c35c84d30e8e0ca42378147253e49da269c1c502c611be0e283950daa04c21c6c1c5072a04c405982610dde1d5c5a186b121fa1b1c41e8793071a0e9c0b186d4874f11bc5c8438da4ee051c36a413184c207142d581df071a04c44858a9c82630bcc13085ab072a151c375801129ae0e9c098830321c24f5433d42858dd60a14981426189ce15f433d83950e1e07147a686e51bf643842929391071a0e9c17c863f0792134c1308a9c89a7171c37586e9055e1e3c35d8201256a1a444088813100a20a498b85dd0cfa07a426987c28c7f1c3c31f918c89cf139c2bec2f9227a0042273c3950c4207142a3887701662004050866d125600bc20a90d70b8e151c2be91b6872b139c1ca8b310a8e4e2437281c50efe1c3c9798a3f23e21bac75e86b905f2004490c90cd227a132c8ee8d4f263e233a1cac54727121b943bf870f25e60e5451f477f9fd21dfc9c481c50a8e1bac75e87890a5647fc51f81e303d604449bd85091a9d1dfe0688789147d1dc688890d68eaf31242a88c868e8f2e5c2a88bb48b572b8c2a88b00872b1afc2a38ebd038a55bc15882f50b56078c1ca44678e8e119c5c047478aa22dea2d5c6bf2ade0ac402585aa89b706bc68b40f381e60a4426d40f39dba03cc46446f796562e3233dcafd0aa22b7a1d3caff0aa22b821c6caab0aa22ac20e2c1c5071a231c02f94ab26121b949b4854721fe21dc1d3867b0f0d169e14f871c871b4da43348547071a52ac98486e522610e362a381c51eae1bdc19494b10b4e4c2475e93030ae64d6c1c6801700e72294039438d871a151c9849369038a3d5c37b8329296219a42d393030ae64d6c4b18ebd17d617f43c4839d914a109caa0438da6124da40e28f570dee0ca4a5883230d720e341ce8cd111d20e9a37bc1c51eae1ae438285a7838a3d5c3bf885e838b169ca5587470b4e52ac37581c5118e14ac0f186b1223a171c87f41c58d82169ca5593692612151c3348dcd27aa173437b829f05460e9c6d88d2b076617440f6820524d6071496f8d9511c91d1e542830321fd1bde37593da8b4f4bd42d388c70dee18dc00846f7a6121b949b485470dee21dc1d346f79d5a2a122d3c54726121b949b486692261) (ReplayFast.packedGroup 6 0x1644095839501fe4ae481c81751c6633cc81a8fa3033206ec06ec7690ece494c920936d012622c481d843508fe4a1a063cf790002164409583db26da1cb43b5804f9c863e8a001c00109e22c9a000c12b072a0f641e48001000640bc063804f02ee037421a844f1da200e40948e3307da05d48188f23035a024c39a8731242a11ec6ed81bf207106b600080dd018e113c76880d581aa3e8a094d36d01a633ba06ec0010976031a027c0c700020e54027844f1f41013e1ca81351da20004063847d000640bc1ec83c9072a03741f5903106a604a425b804b03c60f641e4812b26da1ca492080d3000640bc01c804f003e34f421a92a90126227c120831f0bb219947d7901f048e086c3ba879e8253034c09583951fc212dc21a92a903ce227a06eced101ba04047bc83d9079204ac9b687292482034c001902f00720004063847d072a12dc21a809302f23e8a06ec063009e04a408f40c7818e40dc00083c307b1031e81d8395018e05d4719903300020f641e4812b07d640c406e80fb1da1037681983d900020fac8188477000640bc1ca80c702ea38cc01a805301020f2404180dd02ee06247d18f7901b654bc92a81930e4e40e43df8481035e09f406740dd808a013c8a380c7a066000c817800107b20f24063840107d6101481b90311c6600d4a5992b70e5e54bc7d140c79e4640cc06e9037018e00fc094c04b1ff9037600083d9079204ac69283e91c6640c407d94b31da21ee4a0d8ffd22ba037491b40c79e4640cc001902f00020f641e4812b018e0fb481894b30f6a1ee4920915d1bb63de4094817703123e8c768803901aa12ca094c12b07b20f2400083ed206252cc3dc915d1bb63de402788c4818f3c8c81983d90792013c0958e33018e04a439391ef1bb623147bc41299c6604ac9b6941b1ffa48dc76840c7800640bc01a83d9079204ac0bb88811da206247d18f791d6254ba001c00107b20f2409583f507f20f84719903100063c8c063903301f652cc76887b922ae457406ec1890849031e7199031206e0f2c25d400380020e54001844b06f5000e02780ff009a047c1ec80011f460f84818903307f238cc1fa9037079205dc23c81ad0e79000681a8001206e031c0dc902f000240dc81a83d9079204ac1ca8fa301c6000c1f3817520623c8c239819500121d9474d40098f6647bc1d780090251000e81a8fa307fa40e40dc902f009a000481b83d9079238cc00180dd03a63b4206ec0e302560e540418fa1086a114c819808108e212843e7925300e23f8491b903d204622ac06e902c800738cc81a8fa307fa40e40dc902f000240dc1ec83c9025605dc0aa8ed103123de40c98cbb00061e84791415581c604ac018936d0e521cb4920876b0126489c7218435060d000e0bb8e3307fa40e40009037206a0f641e4812b03123de40c98cbb0ed21d9c3b59253240a54bc00181550a4a45947bf903083a7013c09588c503a625fa061c76b018506e60dc903907fb000481b90350b2e04ac4f041b99f460db400083d9072a06e479181af02ea102c245858c837306e419bc1611c6506e60ca9035000240dc07183d9079200d419b4001a06a0e5409a8001205e3e8c07183d9079204ac6a3872f0fa206e423383fd2072166c43f4467872a10d42228fa11da10ff60278fb3025640bc6a387270f660f6428e93c1206244f467e41b98256000481780631f460f641e4817719e63b440c48f79032606e2000cfa307b2013c1fe83fb08d6000479180ff1ffa0b1c690846680030f641f1903108e60ff436d8e3307f6038c1e4812b032a134c396936d00d63b44000941b1ffa089c13e87cc89a705dc3b58eae88d70f641f1903107fa38cc0268fa3009e047c07f88351e45107e81783fb207506e609581b91c650f661ec804f1b1e40da1ecc04f0a350f2e095845b08963b442379032835b481ca594103820a040c1ac8d3f03590d567b9804d06aa215a1becd7d078240f21aac359123e2294165404f809e004207bc12b26da1cb43f18507018f167c7d1405588ca1c04916404f809e015481a812b138e126c4f0404f809e457c20f404f80aa40d4268839509d640bc07b804f086a04d41e5812b006a351c39487ad018e11ac81840f780aa40d41aa843501ed0d5602a903509d640bc1e584d102560e5403a8e33006a351c39487ad018e0df481883550f6e40ca1e5c39507960f648188cff1c6503de275902f072a1114768811b1f41013e275902f00aa40d4268812b009e0f24235903106a6134c0b08e33006a03dc6a344d389d640bc1e48395088a3b440228fa11f4605dc0c48f7909a6452471944d3832604ac0dc446b87de40ea027c055009e40d207bd2dd0e51013e095804e80ab03dc02a9155083d015602a84e109d2107c2358d7680ab015425dc39506f5107e0958585083d12c695c903881ef01541ca80f706f711f425b40f781ee0f2402a8395197240c4275903709a240cc1bd9039090212da235cb6b1a2d0dee1ab812b0b323e8a07bc4b100ab015407b9031021254c481d4191a8f603447e640f780aa40dc21a84d102563e8c235902f22aa0f341a98599002240e42518587032206c40d581af05ce3de479180f702521d243a787ad0f4e0dec068850a88d73e8c02a903709a204ac225903306ae11ac0378e3307aa166423cc4db207111be1ea80fa88d7))))) (q (q (q (ReplayFast.packedGroup 6 0x47c025915a806b00d4a974043801640bc0029037000600042c8812b079a010c268856509de04140278f230a0e1f7c3d991ef08f652cc6ed9039038a40ca027c00100861594005800509de0414268902f06a640dc1e6812b1f461664258404380860e54000800500160eb400884a900ee102a021c04320660e540018fa11da2002c8178005206e0f3409580fb0269010e1ca80031f423b441d680010b2204ac0278f2300861b447d1806320123de2031d59d1c85013e0029037001640bc1e6800302563f04719936d0e4e1ecc7969039020e031a021c39500063e847688043206a001481b800b205e0f340008591025633243dc92b70fc61cbc286936d001a38cc3d2903a8087001481b800b205e0f3400180010b2211cc23380d909421f3c91494b48017001481b80030256013c818800b206a455c76880632066010c2378e3280c7002c29d90348017013c8188005206e000c095839507a2002c3e7925300ce40cc0318ed126da04d2031c4531f41002e027903100c601ac002903707a211cc249804d0002164409581611c66037c00584a11da210d49b6948f07521cb420887e30be60034286406b80063eca033c005206e0f4491494b280c713448188005206e0f4400180010b2204ac1ca80431c66037c03187cf24a61f8481d936d00e2143c7688fe10d8a3e842f983910c89018e002903707a2002c07b8ed0809f40f41e0903a806304ac002903707ba4db439787d10e5a1dac069800300021644250847508e240e48198e29009e3de2005c00322ae40d41ca8fa1000a40dc000859101be0f7404540099a7e345481e4005802200241ca80771c66002c768803101a6001409583c907d20f8c0359035205e494c06b8297204500260058ed1000a0e5403b8e3302560904031903500120f241f192a9088a40ba004c00920661edc002400980c640d412083950002000c03b8e3300163b4401880050b2211c404a8009079240bc81d84eb02060d52031c3950002001469f847f07d255242da400b872a00040018d3f19b63e84336800b0b6a40d2005c001072a000c7d0856719b60014249800b0a2213acac1400b80020e540018fa10ace336c03b8e331a7e002c817800908ea40e42d7913e8017002c0018045000a0d641f183552466040c093400b80020e540018fa119b619b403b8e33025634fc91b826500de408c80f85b520723a0481a83ab1f4500161ca800100ee38cc2c8812b1a7e40c40058063206a03d423980df001240bc2758067086a001425086010f9e494c81d936d00e23b447f084610ace17cc881864080df16a42d78cb680cf002481780df000600042c8812b072a211ca478ed106b64db4819872f087654b2031c00b00c640bc00191571da213ac02680010b5a40e47d185b30256019c462811f08963de466e903302f214b44be406380023e8c2d6903903320e5403b8e3301b640c42c8812b079e00d4a54403b81861cb2005d031078a0e5403b8e3308e6107c004c0030002164409584671a8e4b44425400380021644095817700063b4402281891f463de40c98009205e002c81a80e303761da49298d47026638ca005c009205e000c7688fa303123de40c9800102ee164409583951a7e002c719803501b606ec3b4925300d60f241ed88b1206e11fc25a845d0b69002e0018ed1008a0e5467080031da20114000839520623424004902f06a6349481b805900063b447d181891ef2064c03e804502ee00041ca8d3f014e002c650826b250a44cc7f0901f207200ec0e38f2d0f6a1c540ba838c8017164409583951a7e408c07081bb0ed248a4796903904e2120425a840502f900260018ed11f4606247bc8193008a05dc00083950012116c06a800b00de38ca005d0310b2204ac69f80db03761da43b5925300163f84038821907aa408c81b8ca10b69002e42d845b1a7e549413282712046407c368827e8013000c7688fa303123de40c9807d02ee00042c8812b206a038c0dd87690eda494c3e8800b206201642398caf001238cc07a807101160a847f088952045002681a800b206211cc7d180010b2204ac0bb80e3072a3c1481b83d10011002e1ca8063001638ca031c0031da23e8c0c48f79032600042c8812b02ee40d407181bb0eda1f443b492530ad20e5469f806300ea01c47f088532206022c44a941b07ca33da045c43508a60c3c250407586b2000c7689035008a020c1e483dd207640dc2758c9d02060df40164003800205dc2c88003205e01d47198fa301163de40428093206a03741e480f507ba0d6481b893f1c3d0376069812b26da055439690390ed63a72049c08b1ef23e8c03a8e33000640bc0008d3f012640dc27583f50b6a11641d085ef0bea3ff2049c08501a605dc2c8812b072a024c06a903107aa4db4394872d24821dac0dd873d032e40e481684811ad6053c80f8e89204503561f09272812700c40698d3f086a116404991330e6e40e43b5873c8117022c0008569268101d67d180d5206a0004001902f00ea0e54782903702ee1644095800b20620f442398009801205d47914009832a557c004876481ab000c037902e80eb03640379034800703540bb80010b220e54001903702523c8c06e8d2519fe01d481a9031079211cc1d340dd80720db40bb859102560e547198cf3206a3e8c06e955e825300e41b6800102ee) (ReplayFast.packedGroup 6 0x3b0435486b119ea13cc41e883b199e2ab440282fd0375008600986c50042091439040218b8e195c01080130d6233d47608d9924a220f4421803d25b2477438f80d50f5603b201ec76f0b8e195c3628031004213c418f831d0e421cfc65492f903c6003415f853680634d5401e8da70b8e195c362861d25f2078c018810a807b4d5411b87892645008602686c50c3a00f401081bd0cb21574085ccf510764414421871f0d8a187427893030cfa15cc2498dbc809b0044278802122aa4b342af8397009a316c00682c90e2206ba026c4f122aa0db49c5803d804213c49aa915500220e5c6328cf5107a20148aa804d259a0e1c2078101005a0e5c1b6800d03d62c14a45402189e200f4010856109e21b1430e84f90952059c6d3866907264f54085416782ce1ac402f86570b8e09e488e41678d8a187427c84a909e23c1a010c4f1004100f69aa8021a2be0042009c2bd09e2004c37583268027004c0b380130dde008401e854f0382141413041c1926e24ec0b0403d8026008401e82bd14da15347c98309026a065e3369110807b004c2788167032e29b4538854d007a3e4a0cbc1670ab6153c600803d18a5059e1b88c2a820725640b0403d8212469c78e84c900e5008653a854f18ad004e00883c909e2075400992af004229d42ac8c3280431bbc26a8a5f124224740b0401389e2075415e86e5020600f40108013005213340b381fb0b9a236c662866b1f32083c22b41678dca151c254866927aa0704267932f245900f608182bd0a8e13c40b395910952109c33493d501120704267803d245a00b45f581ed2419059e27881d5032e059c31a81fa82cf3f8c0b385cd03f5040e15e84f103aa151c1c9800d1fc617cc2f6810302ce065e44d855b121d059e70c823708ad040e1c984cd032e05ac0b38d990ae6040c6de41d58dca4b34262915522be09c4026836d070e0e5c0068529005a38f40ea86af20821bac02f92510bca25a463442bd857a0b0427886c52b46007c8aa836d098a4b34372915f070e0e5c1388f9d001a14a49d58e3d0d5e494215ecd99057a0b0608d801e857b164c62842ab8556097411b92be85571aa4366883d055629bc573831f2766196c62f42ab8c4a15d45728e7b18ad0a5e7a98e8502763f22143c1f30595068670e81a11e2d0a0e35e91a285031aac64f427f8aca430c853427da62e09e60f1852a84e313148d2849c84d707ac13d426193be153c4bd41618caa33d435884c11d82210c72d8ccf1b320a0c2ad871f02c219f2123c32922ed08f617a82ea844f004410dc5eb0c5d06669ea819881b7517c06d420f8d6a23a20fac6e51089074e06c9226839f0e5c0fa41c78aae130a0bac71102e907162a58d02837f175452040199efa00620ddc6570f3106e632a90cc835f35441a740bf817e083a0d6c6a50f81068e01f839a833b520c4a14199a2d20af20cbc55d07fd065616b82868327155c1e9417d8caa21ea0bccca91cfd05d605b828082c3039423a85a482ab322c5b1401b8b92006a061c3290185053e6728cb5086e39a209ac39109523adc28880a90eba13141708cda826747fc29582f31132073c2d0412b8ee601aa094ce3d252e09e2093c78b1005047e1c981c081af035c552405180a214544f440518a2227843588051023e0e5c27889c713ce15ac33493d509da279208fc4f113c621f44f386b10d8e20ec88294df10861c7c41e91dd100a4c5c03a92ff260646043828285048a49f424f81c705fe15e470b410f9dea2c3a028c4f100a21b32085d145044a133a083c293237a09d2081c23d021d03ee5488a810836297207bc65114ed03d61898317058237fa071c5cf0bf903860138fc281bb4c8498392ba81b724e418940d783ce2d9206ac56f0cda042a069c0110aca14448d98d58818f456c41c8101009d030e1118261254902560d89560812708c419a831681174d2c051934d085501d632a8c9680d7080400040438d664bdc302403b808600ec56d806b05ea199c317406b968201aca2d803b05f201c63b9800080df12e4483406b8afa00ea033ce77073e3ef201dc067187e311401d80d080cf3114021878915b500ee622803b18861bb4166804315b624944948cf5098220f44218d99199e477438f81a5050619f423a80e5044e4b3c19882ff25fe019a01dc04315b6311401d865d00cf1e2461f406385ee1afc008852b056215f42f585e88087018c622801f0086198476040638086018c17b8c43003e091461f957b0ce2362c30640438482010a031cb41003e15f417c867128b61dcc6a6860c80870c7c18d922f14c500ee00f8ec0806b4824a7587eb0a7d00c62b3800c801706749154009a10e3a9c10c901c800b0c44a2c400396da1612000c00100060014005902f008640c40048f2301fe00d481a846700763f0471980310b463b4201dd1550b7206bc8d54035808640c423f803522c2010c818800b000a000c0008363238a3eca01ac04320620fac81d4009806a010c0049030806b002c8178005206e0e5401a83c907b60aaa01ac03b1ef20cdc7d1800b205e001481b8003000216440958395006a1cb43b58e431da2020c0228cdb1f42047c0848f5d0e9500ee03190390346001481b80432062002c81780010b2204ac1ca8fa30b72019c719803b0069019e01f8ce080c7002c0028003000234d47b091c5009f)) (q (ReplayFast.packedGroup 6 0x4dea0fac5c9049d038e1c780e283a74dc4388925682a3159c0a8932e837f0044179800a833308dc86540578cd251ca002c00500ad058600281608317001482f4181800a1fca0b3c00523ed0486002874481bf00143df4097800a1d0a020cc2915aa088c5c4400b9a0218d402081810016120c2e681668017173431a804128fe048485081bf03021044005840c808318d40c08623077601041f880968083010431a83e70302188c1dd8097a8360a3433b40418c6a1b8402c818127aa4d5c8528097215a188c1dc83bb0d82509484b8413086e010448d891324ce0ba204bc6230c6a4f542e683e907da0f84370942529ce425c6f58eef087e506c48d92e31a4d01660c0818b0b9a024431a81bf28fe428410380132166025c005c635024239ac1fa85f5215a002c85284890f91002e06f84730c6a01641e486012a020d5c3da92291b3e49040cc82b904b2548416f808520c642240058f8a83330e5c31a8d890b9a1b040cc88930b62020c2928eef08420dfc04781d283333624a07418b8c6a06042e686230002004c85983e307e217dc73586530d9a210c38f82170cfd060631a90ba82cf1b04a3f8eb30c4d0506862816681f719ac0a883be81b30be42be8070811b099c7d740819e5e496432140698902082a01ccea90e2200440c584af094e24e458e834c805f14940178573007251ea017c14d063a153c292803713d201a42c2832b0a2201dc6858f0b0302319c3b1802e80d305340bb8f6f213200e63888442806f488c08d8037259a32a48d388c1115a257c48d82891d7500de1cb811b2446047408a803717d61a5c34e86a5098a131c27184e1114a4094145920d0bfa4f84338880d18d61be435b8039034616dc24991750ae616ea01cd3e128f6161487a901b1e0236fc3908253011900de1cb8eb7006e51ec01b8573072e3adc08d92230abe14f401c842708520d847a1806905920204a1b86350df23aaa040c67101ee3bc2034c397006e157c2b9853d007231b4911842727c2105408a82030516148463586710d6e1724325881d1026181403483a31cd900e608a811d010100de08a811d006e00e4040c8a5123e01a41654039872e045401b855f023a2fac01c82030516148433883971d6e0e0c4f480692af100e61cb8eb70706157c4f4811b24461764164803901020dac1db800281030e5c75b8f030852346c040858c80730d448aa84f10abe3adc1e484d10a7a361484a842706c24f847a1909f1dda00e41c087af0e6a1f3c07d90ab1dc611cc06c8445197e093425040fb88063eda01bc3971d6e046c9dd811d17d6488c2c28141114a247c52c8203051600dc21893e10ce21fc4ab190e91b7e1abc87880fb011a0c7c7714141872e3adc2c2811b2776488c015819918d6050435b8a5927c219c436c8dbf058a113404d808c83330e5c1dc819906d505061cb8eb705921b62034c2f30022131496686e517a61b0c08e811500d102066b089e9194e0e0c93f957880ff032419d928f05cd01f695a8811101e477443093e480f74464386864f0e3e507a03cc1a1027a05046fc400f8caa1ffa002c261000a1b243588260800b001441e807904c203444b582610f12003a03cd1dd1ae9003e41e91dd010201fc6b9826101a220f43c2896b117a1984130809103c608fa002c83d0f0a001429581e304f1001641e880503ea19748ee8d69117a001403c807d010201ec8ff82f3056214ac0f581e323a6177c4a485c30d821a9c12b8f871dd206240074005800a09c212bc6c1281e0d9c01641f5907a1e1413082570f1214ac0f1827903ea22f213cc661047d095e0fa896a847f01ec03f825683eb0984040807f1aca33d2017c6ab0de10016040807b00fe1b9c3728cfb000a332c0fa8cd4800b33ec8f586e50dce028413c8005047e00bc066842e84f333ec040807f1ab621249458d5e84eb1d5401841f5a68a07d2138c17119f509864a8870f05f215f41138021129201ac46942118bc218f2107c58516be42da0fdc23d18d503be06880ef0cca09042ec81fb0a560bcc15881e329ca4dec5e08a7283f7046c06882410bb214ac17991ff03c653947d791e50562007c33286b119ea3b0488e937b107a0c6c34587d5095a13645e08b9281df079c0bb805f063e199412085d901de07ec2aa82b105e6539497c805f26f6171c5e08c8883f714ac02f41ed86720d1a0ecc33911dd0756911863c827f00b44828f768257242409f812a8397048405841c7a5360d3a0e0c7110a2506f657780d115d106ee49c83148013403c8648008835f53ac2dd41678526432413a412b9bee050478a410baaaa1a2c0e3403185f200c202bc0572a1503b610881d92ae902ae13d80ab04e501761948722806301740188b6f233204aa02ed56b03c600c438782bb0dc6004431c9199169d00f642c87ff11d500c638786e30dbe1abc5b780112ad618e40f18c6318d2395c0dc4021ab1643241a4401380261b140188021007a03b462d811b0f121dbc390865b00b903b601e804d8e220d0a01ec03105ba13c4008802118ca0e5c8e284c9098e02444a688a48043004c5f1802100220b74018894d01a213c4295811b04fe29d40f5831f15d9008601e8241006200842b285c701a20b3427886a90d6233d46cc883d1076333c40291dd037606940e59460807b004c1228013006200842b2865709e2) (q (ReplayFast.packedGroup 6 0x30e8a9813480df1584010406b968e287473d8a9880bf034436286a914e24b040de403da00a2e72010c011004200f42f58b4b05f215f43b9805e80c7145c0184021807a1c3c31782f90afa00845a5805f80d6048a02cc2af018500f602c803d0086316201ecc5900b203442ec803d00be018c36080f280c7016432e8c5901a233d441e87d5100a1ac401e811b05e614ac3fb820d03c64c5c88e868b003e27bc61d8c730a06136202fcc5900b200f402f80d10bb20bcc29587f7041a07a202fcc5900b21ac457a88bb18f90166629806318b233d441d91050d621c141948c5919ea210c38f805f0f3601bc12c801105e60162031cc5300be316401e806303be2eac11b8aae80c7316467a88430e3e017c38883430f362bda02fc78918b101260f98049022219ac159915b00221fec92c823327de06540a0404f9946077a01ec05f0afa018c02f8011009e0be4018870f09e2145428b801f05021fe401e8a7d13da31c45af91a0807b197435586b70079018e02f80630c5e2d5c2be828b18ed02b610c867e80bf017c62c406380c607ec03181f300be013c05680110ff64fe431c82cf187a31ac64086ad001e195430888270442169c33f40ad8022040c05680d88207195432f8c1281b3018c0f9805f187a18e448340ad80c602b402f804f0d5a1e7c3eb80d90c72316206cc66b03e617fc1b689070c2d018e02f804f0022018c57c8037059e30f4356860c80c7004431c82f90e1e018c483824b03de1a642268d8c815b3fbc5fa855b14c1017e02f804f015a4f8c76040ad8206017c056819900224f5406c41998206017c3198a4b026a0042056c6eb0206017c3588cf5002220f409080ef117604d4056410380be040c0cc92d68207040c0278ec08207017c02786eb0d624ebc3308aca80bf083c0278ec104ba017c081866d0086444463e410380863a3c53e405f809e3b0412e8cf5107a201402f80fd801a078c98b90ca80bf017c0278ec10a8e097467a883d020619b407e9111015b013c53f80ad187503f600884a90cda1ce436082b10a2209fc1b991a50722081434e80fd0e01097602f82b10022040c3c486c5009e256c1078ec10a8e303c52584a90722144413f84ef0e0209741b982050d2e1a7407e425d8c7a1022107c1b300bf1e2402f41038f12040c02fc05f18a5040e3c481030d5233d441e820f174e29ec31981b32541083e358804f0cba3b04295801303c615220f4c63d041d048612e92d7026a1262081c279009e00441e4828912ae29ec0818c7881b34f8ca0c825880df2d6411b8a9a809f09c403780d903d20c7c579804f18f61b9c67a883b220a0484006866d0e5631bc9e19302824307a418f806f04e22bcc0f581f1009e31ec67a883b220a210c38f883d23ba1f5437680d918f2069c5ab80110d62255c65486ef09821c1433e930305420a94191832f08ea04846b68647044251846b9868b1d2a004c7e684d704aa30e2138c28d009e03640d38b5b0d720acc3768c8124c6088414992ff11ae09c499542b9a62e201c126428d81b209e60d3805e84e30c8c8ee9047104e512433f927f2522525a027c0d90dce01bc00882f90afa00c428a804f1cea1b3c49840d980de07a418e8271175a18bc06c857d103e2c5a138c1e9063a01bc5d3827900be14ac1388baa83d301bc53d81e91502017c67a852b107a078c402931714fd07a6037862f01b215f4510820114f901be0f4828d0f1207cc15c831d00de2a0215cc06f17590a3613c8a0b063a2aba13cc31b063e28ca0f4c1e904f229fa145c20101b109e613c81e9063e2bda13cc1e905661e2414382f9190107a613c871704f20a2415986ed03d231ac3fb807d16b507a615981e884f30a2415986ed051609e41468d9314150a3618f8af900c603641008a9a85170a2c18f857d15f10a2e2be8a8085130acc048878903de113213ccaf5063e29f2138ccf5107a20140f1931704e2069c5d342718f121fdc557425995ee0c0c57a41b38a5607cc4b6852b03d647fc12c802d05e6194c13885090c0e0744179852b056223440d980b084e314ac0f9862f05e6205a12cc52b03e618bc17991ff0ca600a4082810101fe04549b8900303a206cc058872b2b26096466282618c7a148a12cd17d2942182c08c4257806e0042129d36f0021053e2e3814e849b207442f937725fd08fe199810684370a441ef421590aa1862105c39108c908262f890b2817b02f4060858c840f15d45cd41fba44600420f4c2f9050d07260e48eb48247080c018894500220be428b821b0e6631745a880d913ca07fc0fe81fb03c60854483863908020fbc20383fb18c639947318de91cc207a424a849f06a60494091816683f7080c00889e504360be43878207173e206431c8c6318d2080c01880110a2a30c428b8c5d09e21c3c32b8dd903f6301c9c88a72840f080c008821b16a21ae401885151862145c62e82f9065231a44378aeb24da4044631420398d231ac1018c630f1208dc575420398d6034467a883d100a14ac0f1931718d107ee1018c070bb207ec0688c6b0b22007c61889e50c2a31543108aeb048a31a20fdcc310d5a164400f87f7173e4a8441e8cf503f5080e61883770406082463542038bb2164400f8c31006218bc4f284f101b206d4a6d87dd0fb20854896409781ca11d404b40438b8a197402193db0426) (ReplayFast.packedGroup 6 0x33b40e3819f01563fac6734061802200cc01a806300c223b443284fd0e22184c034848b081a0bcc70486c3056644ba034c0350132219401981b11d52163c0ec803510ca00cc6f084ff0011019e2b9832300c616b40958e5113d100ce0088063006a23b47548865272612bc25381d909263fe417787110886493c19184fd059200344f48c671caa00cc0be81da80c334b443240358022018c27e82a7006a1a4c34d80af00c2019c9c982ef07d2490c31340678dca125c0ac406186be4f1201ac2a705523aa42b48d5904de063c01a8f0700d24f1201ac01105520a9c2b48d5904de063c030826d00ce0bcc01a40678ad236ac8ad8186806b15a46ac826f00221a0c28882a9054e063c030814720f2098c13684fd00c60cfc0068c671ada27a40ab89d727263fe437e944b004200cc36e80670bb600d41278c0a80c33aa40ae816f114214e49c9405f8006004202ac4c50e220044880811d0a224d942c1802b017202fa023c013180a126c03a403d8792004201acb6906522eea00bc39722aa4ecc2a680208007000c28a80308007005c023805501a200d4001805f18b6064401e8b4e80bf011c001858500aa046c00b8391234e4f543349025105e296436184f103de07dc587889908560da44e882c70556101c3d186a680ab011c08d80350006008400b814318c1011e02386f90151011e1c88eb70d3a1caa01ac11b00060e4401a8511026a0424336805e806b000c00b80350cd2011c06886b100263f344414047806a19b433486530006005c9dd947b13d2319c355806100aa13c402340558ffe1fe442e94d1234229da023c0350cd227a463386ab002e000ca3d83910e664eec3368653004215ac27784bd0d4a06b4a2f9263002a02344d5823522b60184894884d082a1fbc2988147208e03c419f890d00aa1bca01ac035056615ac023800328f64eec2c286e7002e0e44931829300be00ac08480730462319c0458423042a490c97286c28117042400b856b12c6000c01083912326456c1a09047028e3fac93f808b08c6100487c408b85661b9c20a8ebf0a661b0c3f6881505da31b2039c2b30899017e08e856b29062c3c15f808a808f00dc01ac0170d62034400180130d8e00d47e687d2806b15ac1c894830dce005c9ea86c3105e296401a82b303ee3afc215400380064f54023811b22be144400b805f18ce06f463080730aaa29da039c24518d901866338061063e06f2030c1e127a2285202fc00327aa011c8af8511023613c400b80d10d9a20fc03086ef00bd01863588b0520ae471a023c391067a1b9400b915f0a22046c7c78003111a4f5402884f1259a015c02380d10d621b1c41d9291023a2c3c48f81eb0e960d1438e92e91c0e01845ae8a8308a22e6a030c1b514e1011e8af8511023642640234057a2f206a2023c6e522be19b47c78003008e0d1402b842304d609dc1f484010769015e3728f8f008e0d14001888d259a005c58781eb0e3a08941498e06808f000c446915f259a011c022891f0e95011e336801708460fa4200862d0e95009625184f48007000c8af8401004a109c966863d006b046c08a8073006d00962b5888b0c79000e8af8511072215ac01a8225000600942064003a2be1444262856b0946113c0018d76806b457c28884c507224b3437280170ad6046c08e81150d8600d4336833d0dfe510c09481d6806b0e4408e92cd022a1ea408d801722be14443618cb1006a4a448b6818d03520d346ab8249037900d61c8811d259a04543d4856b22be1444012811b002e00d420684ab0946144437284c50d8652dc02892cd02321f1497181a9163a043200bc047002e128c2558391023a045429582f300ae469c3d484012049015e0fc94e500460764a0192e3068d011e00b84a909560e442b5866d2906046c08e811524464524023852b05e606cc0f181eb0fee02c484790a703ae178420085850db207a485b937b1f99011e911851504a608f200bc0170cda108c11283910ad6011c26780d9081a14540ea4047802e19b4211809f044a15ac1c894830e02011c02b91690815015e08a82b109c22cd417980b0808f005c336856b0722520c37284c52b4e043a012c4c5090a35dc2458002802f14ac00b9061098a4b34372804b05620b2408a8b350ce2202491088a4802f005c2b5802500ae222c94180bb01c6011c03040e38cd2469c1c8856b0e0e044c2f34025802e03cc0fd8391004a45a4941840d019618f468980c3856247fc29582f308324de2012c017072215ac231820b0dea009406180830265030e041810e804b0e44105801701e607ec31e840d078e02ec0ca4017802e042402884f101e607ec06180250cd2038c164811b04ae16148e682ab1a263eda012cbef0a55005e26380170052009407981fb072215ac211805708ca1bd48b48211081903ce07982050722089423292830ad6131c29082f32175081605d807683f70e4449e84c703f600fc1129149269a11920fdc3a50a2a0e442098637047903ce1c8856b01e624f428a86bf0d3a1a948fa84630df20a0c338419985620bcc5e040f381e60e442b581990846015c23286f50c7a12241b39282833316fc0cac11b19b503ce0798103807e16fc8a440f3872215ac209840d09c245a4246841708c6082c99e86f90106011468a821b0cea355477a8b7281b30e442b583e92545)))) (q (q (ReplayFast.packedGroup 6 0x160008091008600340028dad0be200f400786b1000e00440128017278e471c9ba82c91dde05ec4628f8a801b0004048801101a6144400982c9041100163588001007a010c0038011004a005c9e391c7000a0c7c006400580421ac4000803d0086001c0088025002e4f1c8e3809103de00142608054800b1ac48e381e300220f243888cf510764414421871f0eee20f48ee87e90b220a9415080550e0a4c0c33e857b299206941618005043a014c0c580970f961e0c250841b009a447c32585cb109d001667a883b220a1ac48e3805526061c140d2857b10861c7c33e883d23ba1fa400287cb0942011c02681472771015626e86cb1329013620d910f0d16192a023c6b1238e28bc36580ea802f1c4433485671eb20e4caa784a9014616f405b856c800f02440f180110e2233d44218777002e19a43958f59000e087c09040178dd61bbc04881ef004a004402382550a22004c96688a3002e225a023c457046e3f8a021c789000100f60008789007a4f1c6f9403d80da0042007c711001a0d0c509400d846e29d2000c011008e00f40078043000600345f78001009a0ef2000c001000645446078ec0809b004c007803d0006010c0069557009a15cca7681ab289232c402586af1f5e1b1c6b6883b06461c92026c00f008600f4001800d2aae01346bb94491e8e05ca026c085001e010c01e8003001a2fbcaab9151008e0004218842d019605b402a93ab1d81011e007804300021b1455987f7037a0c7c538403d8086003c0008011079200f45329073188e24b40b0403d800200f45468237141d00f6000855915d20c7c760865b18c9003e04a804d008600f467a883b220a003c7008020801f00040088cf510764414421871f107a477435886a929be4c0c26086550cfa1c1414280470ae615e41528493001e000c19186550482019c20a8d730c96088417f81cd1ada23dc70b40678cda158439c86d30a7a027caad83b0807b33d441d910510861c7c41e91dd0d62010c00089610caa2a0c98184c10cfa1c140d282a5054211d40c583230f9600f400894cb079212846b68221223e060201eccf51076441498184c1054200044b086b10e0a0694421871f0cfa025c32482a503161f2c23a82cd06621e0401e84a08087000463280430066019c67a883b220a210c38f86b10002130432a867d26061c1414f84930ae60c8c0af800d03e2011c5cd81c31f99011e000804680cf010c033809580023192033c2fb19ea20ec88288430e3e1ac401980010982195433e93030e0a0a7c249890b0ae60c8c0af806701ce532a033c2f3068d010e000804305462ba2021cb0527b500960fb80908003019c33180d119ea20f44028025013200340f193170086025426284c70d4a00040d3809d11521e0447d409d85e61d2a04cc11b0085025606880430236019c3318cf5107a2014012800d03c64c5c2ef85c323a61fdc0468a8f0f022eda046c2b105e61b040cc81cb0d4d019e021811b01a233d441e8805004a00340f193170fee019c52d910d170d019e0688043022a00948ff800d000207ac67a883d100a078c98b8fd501fa245c284404381a2023467a883d0faa2014085804319ea20f44028025000200340f18067262e099c8f28b8680cf009467a883d100a02342ec900300861f5400081e3262e177c5c3868b0dce479403382651b06074c6bc8c1a80cf151c6ac801e808700940468cf5107a2014033852b03c6007400081eb05e647fc15885d9200633d441e880503c6177c2e182fb0faa1aa448b8043184a1b041d980211dbe36a460d820d14b5023667a883d100a14ac0f193171865022e940822504f5009606880250022000c36285d9000214ac7d98385000619b417193a309f6329c17980b106ce0982012c025032e0002012c0d10fee000433680251b5a0044001808d19e9009600080d1012a026401280a90a55009600080d1012a02640128001013a0044001866d0116158429582f3246e07b4a4c830c804b0004008800301a2025404c955b0cda521c054954f004a1584045c021003e1b14158800119ea20f40e881b301163b0443c831d09590096336954f03e200b49a5846d004a12ac17981d901fe3374097807f1a2d02a600081e319ea20f4402836d0366178a04cc2f3243102560088003000219b40428083011225745ba8f73025a44aa046c013107a1f540108fcf1865022e3ea85251f9e498c5ca910d14d1019e67a883d100a09f2000c0d119ea20f4402827d00ce034467a883d100a0b342ec86c50a5647fc17981e329ca3ebc93480010392418c31e80758d82030c5f2833b1a2501a629e802080cf03bc0688cf5107644142ec80110a5647fc030955703f20c8c19d8339004622846d9806385e61c449c98e2323a10186388852b05e60d24a72955705ce4b8c09c40359f56008200ec663003900ce008871100664c4c2b4932f0cd600d4acf892b01f500d60f980338e2215a40198225031e068c01f8d2522da45249c9886511da02e405d82f3012900ce27e8035001a00ca01ac03519d500ce019801100c615a401a886511da01842238711060a378427e924f13d2319c36b829680c300d44328033036200446f08ea900ce0264030806900e9019e0198011006a2194476924f00cd01d62c780cf053213fc718406990ca06c44768711019a16041dd94fb0c56) (q (ReplayFast.packedGroup 6 0x3a2030d2f3125603ea00ac0090cd6017400d81510066080c669816f001e067c33880150552058413d8323066608fc6a080610836389c825401580360024335805d253a334c0a88033127203d40b280630616544400a86a30101018e004866b00ba4a7400d8cd301ea24e40b28011039e080c00785c902de054400c822104661934040881d0d461f5c76d85b909e23f3c09880b080c34b54057401b801201840f9801a80c3080c00785c90182002400881cf02a215cc0c580ff0a5e037410080af05e6031200dc203001e172400884a70012054433587110ce2018434d85cf1ab205bc0cd8491075a1adc301881123ba006c0544061894e19ac79785fd2b2a0a541c48491033605ba02ec1f30013002431e805d0e3219c46e1405d8c7a080c00786712176018416282c9203a035c089805d0fb601f4033405d83ce0002004c129000218f400482030b8a080c007867121760bcc16280af00fa0172004c63d00c619c485d85650e22004417982c90a22068c0044063800218f403180332ab603b4043867121760bcc5ec82c91f6600242eb86c31f0103b610185c501da0342098c7f703420242076c4bf0325018e31e81290002080c03086b700c63ab402640638022080c2e28711240620444078813100a218441481310156555433e870308be01fa030c52b00c20bccaab8339217634e46568062807f1fdc01f816f19a6194c00880ed007212a40d581ad0cdd03b61598011007e05bc66986531caa05dc076800f035a4e4c0b183150ae6063c18c88390646115411081950d2e0adc10185c90c9a2054430870a835b003c1598011007a01f4101955b1eb623149dc41778022000c0bb40ed800200fc076805f012a0914007417782de06ac66940ed800205bc38890dd05b500fe00787f7007e021c05a800102ee017c063c245008d00fe0bb80f702ee05bc669801105663d0c0d580c72ab60ab49dc88c5007e19bc7ad867101da3b946ee82171da906ae00880370cdd023e026808f015d06a606580472a86030a07ac0cf0e220cd43ad80f4834f01f400741a1840621d4007406982ea01a203cc07903423d9c09d8ea2833f1494217419b8a4a10c20b9c52502e5008629f8020832f150401041958a8600820c8c545004105a60b48020831b10a4010418b8b0200820b5c16b0041058e0b18020830f132c010417d899a00820bdc563004105d62af802082df157401040878dca008202dc08700b5018e0318010813b0ac404e4049995201220b6c03308910566268815881f71b9407d4161817605d201bc3a5006d057e19982f082bb15d4882815306021c220acc01f0a96055a03dc55700f5055e6d6802082334ddca30410d8e2e080a077c7170001017e02f80430ab602a202fc05f01de00040ab810c81df003c0ac81e701de02542ac807e81df043407781190dca1c620acc1190dca04340779317100a209c3cd81590ab21c6404a41598e3201fa0abc0ef00be36dc08c40ef81de017c00f415581220ca402a4143805e010a02ec0af00ba01aa09cc615026500060008c66826b00040a1404180020102017c001005d00de0008036826700044f440d78002035a097c00102a903de00080f6825b00043be412b800210ca094c00104bd0486000835c8233000416741138002324a04dc0010135043e0009098821b00049b3410b800248fa084c0011dc503fe00089d881fb00049e740f380024ef2077c001275903ae000861e81cf000448d40e38002238a070c00111590366000896481a7000449a40d1800230d2065c00116a9030e0008ba2817f000463040b180022ffa057c001167902ae0008ad48153000460540a38002307204fc001123102660008a5c812f0004544409580022852048c001169101fe0008ae280e70004580406d80022d8a035c0011711019e0008ab880af000458f405580022e5a029c00111fd014600088fc809b0004552404b800228f2023c00115dd010e0008a76807b00045144025800229aa00cc0010032054430f40198002522200bc00110164f4c633401384023532007c00118d90036a368020800f131401040058ace334a000c001001e06fc006811b001e1fdc003800f001a0014000809105e60e0c03f8056800f1ac400680050086004c0088003000d004e3fb800f80021e24006811b0002003400880030122003c35880050d8a004c4488017000f090c9e38007238d005e3728bcf03de0b1c58786c31d7d004e0078001001a0244362801301c24b3402586c3056615c2009c001012207bc039400f800200340088091000a52bc31a8013001e006400b94370df218d41cb915500a20b2440c4019801a004400094370df252bc5e98d8c802f0aac2c28bd3216d003e08d800d8002003400286c50022024431a82c90a4500360068005003e003c00b80431dfa33d4252883b09ca441411b8ab5048e2a8200bc00f001a00043c48bf706062a8c4858ab6801f00043c4800f001a001400081df002e006401e8bf7004a2bfa01ec01903be0c0c012823715f90096373801101220094a1f83930042361c070839c802f33d4421871f002e2fdc569904f15fd005e67a88430e3e0c0c11b88b915f9003e0068005003e1aa401d8cf5107a210c407804303be01ac7fb87ff03364ad426e400d80220004179800b0ce2001436280130a3a42d2003c38b229d) (ReplayFast.packedGroup 6 0x1a143bd80b103e61c5c074852b040600ec3de8090800b19b400286ad0ef607cc38b852b040605043388013012100160028019082a02ccaad800d00de006c01c8083005a00a40c380c0805b00b40be806480730034007800500321054059955b0cda521c05c81e303e6124c8c88000803719b40f88628801b006420a80b30cda00440068719095205c47888823044a4532006c00f001a078c0f980010032107400280b300be19b40678753262e3a3446b88611006201401c88270cfe0a9400d857502ba054c384804b00a205245cc86492525006e5cd831d012d0036007852b000a02cc3368133001a006c00089b90073091c103942a80371c5c10180f304020372006c03d00ae01b48928090800b006420a80b32ab619b400880cf05661fdc002800f001a006c031806100ce04cc0008717040601f405686150121006e00782b3195201bc02281f103e6000400d90470632065c19182210a4d006e0378ca902d205ac01683850e02006c486401980720064654804503e600040f182e5001d0066059805f019e006400780c3063a20c467288150002343408640198166012c0078019007a14ac0f181f305ca000200cc3290fb61ae4101801901dd00e6059805f0cda00440678049007200940258077016a1c6425485670002003c2e38ce50a6a0b9406c949f0602078c14f8213044a1d0429581070eb101de04b881b001d0126059866d05661fdc002806300c2019c0078001103602b408640398166017c0678039016a000400785c719ca489418e881d1042477402a8051100e1fbc41388dd262e46dc33f8535038a0dbc1bc81e508ea039415081490296059a01cc05f019e00e401d80550aea0c748938076807300e418e80488073033c41b80930fce053401c40b3801e02cc06a8000818b2e6c24d806a80e7080c0398b9b00da04bc19482af05a2049c86d40b5802202d406293d5044a18ea074c7170029036e02a855700d5036696392fa819f195400740c58952047a010c0a70041030678c81948177171c05d867d236e209c21e8ef88177110421c40a58ae600d2006c00d008501960808194808b01140b480f0808b006c0224021832a50a40104045801a004400780a50e2e00dc10180650d6e08842e48037056619540609327102a21843828323208e231402288d91de502b6036865500f9029600080eb015a029405f81c1002102960088003015205d400785c700220034052822104664bfc8618821214e1ff427895050b22043a052c5910a563954008800305660474003800f059600341898323067e09cc0528f0300d21054985864a815b000415982cb0a56003c008800d00ca088406280bb015a033a05cc66d00de11a2056c0eb0002003c099805f0ea21f5c06884f709be0db406c80b9036a051497f91dd104e02b446b40d98cda01bc0ce40bb844200347d9955b001e1b9c1348045005a231408290470646229c0378fa1017610b42938190819f207497f40c58442003c00085c701d60acc37380c50e32033c06680d0819f395412640cd900e555405440c58b8e036403691d90d724cac0d280c1065a19fc33e82a508ea0602060c827104a47748828118817300941bb8098816f03f400782030566364a050c2b30141016e159955b27723e9402d408f811e00f2053c1011e3225048bc40a1aa2205fc18c408ba7ca003a040c2030c22003a03bc1c50a660534012404f893600ea024c139173500e65cd88d500a9005e00688f50092045c006804f002e077c05086f900ee00e409b8133007e4e4c04080bb045e123c0b680a722922194188874d04a2371c09d8e070df618d47ef404f8dce0034027404981160122050c0b702b623ca045c0a1002e022a044c0890b7502863738ca28127152c998408b801a3d3a044c5011a21021e0038035032a47140c593e8802f1be4006801681030acc76d8d1080ef0034023404983be0036019800c80331c148ef9224801b0064040801902f6058c0068077032a02f4045400d81420c8c00c816302f6024c9ef937100920004095800f082a02249ab9231274e24e4101818d090e021c00686970d4204fc7c4863081430124000812b001e00640bd8163062a1a940ca8021010e10542b993a10405006600c80bf001e4f9c054408b830e05f408b813e810f05ec0499371032a00849ab92312852121c01585d327320d92040c1630da901de0b1817b032d019e00786550566019c6b6831900ba0c8c0c48273053e03cc4154067801e195411088d725fe430440e91dd0fae204c4138db50cfe0a7c10982192576080c179829300ce38c4081905880cf00441798293056608ac120806704d2020403b83f30b7e412472e8ed4810339046e4860f1cba147a033c13305661b9c0458de31c82381c379813d19f23f3c27080d080c70064164806185660b2c143805d03c6000411088d7001d0176a88831900b704040bf401b8462033415980b901b50066654866d0142045c08893b1242e004425184ab02f2006406788cd051e232200cc15b0da9005600481f30022005425780090cd6055c00d815100661c4494e8061039e003c00c805b0ba24c6c351869501fe03a4101893903760d2c0a3815f03ea01f4057405b8cd64a741cc83f70712211c185926b1c2a521c449805b1f2a272200ac01500220024335805d253a073c01981512ab6))) (q (ReplayFast.packedGroup 6 0x4004870f06920a44845400b82464b545a6400980020c8c387834a800f089c000400584ea0002001c0310003001400880370002001c00480750406171408d87f70136000c085805f0a56078c1164009800e0bcc0028011006e002426388170a56174c0464009800e001408d87f70022000c04e8019010a014c01780e0800f001400880370002000c0058dcb004600840038015003604a431e8009008a19c4079879d21f10026159820303c6003488287f50115001e008800500161b0c0108037004a001c5f780090dce20e47a38d231185003640191d2800f0094011800b0022002400980050042000c7a180370216080c0078017000e03cc3ce800d00fa023a00bc6e70d86008494a8017014205fc0ee83d6802f001436186e70d4e003c01b80030216080c72a8001002e0c8c6b681dd26ba08e400e8068802f1c1442e880500fa436c026400980160014008803700120044002800b0042026c01b80030216395400086ab0266010c00f801700e50096008800500160084101803700060ad400f91851e860b140388ec50402035a00dc005000600dc00086ab0252010c02f801b004a00d40a380c3063a20dc3c8927701950096021805f0ae6030c18e88370afe032a00dc01b0009008e08a80048043046c0024017836a017c0028837109a44143b08183028e030c09a80cb014a53a2006c0011d9a079c023400b8022003400b800b000a000c01b8001001e04a40118021008e017c15986ab063e20c4426873b0ec206140f38147271e096a010c01700be001401b80210001008e008800b001a005c00f4021848a025200fc0050022000c07b400d800a0044001803702520004355801e801700140088003006e04a400580010d56003400fc11b00be010c061902b019500360028037001e000465482b3001a01140f18e55057100360068005023a32a4847800f022a430c5878d5507720dac20a881b017d00360028023056a07ac08d800d000a009c08d802b0006006400dc1730286030a00cc175000e0082005c0050022000c08d85650a22004c007800b06ea00ac00c8007014e021a00cc0050aca00442888711034606bc099808924fe01e2005c0130e22001472a8011006e0004029859d01c6002c0dc4013800a159408d80110006334c0d5800519520dd415981eb001b08cc02e80448017171c35588051066486c49740058022001400d82f3003e002c00686ad1b1601fca938ce30546359a006c01b00220bcc00f800b04061adc00982fb000a006404d800d019e1ffc42c8827064619fc14f8346803f006c15882f3000a00647d3401b8026032c194800505f6395400c809b001a033c42c86ad01a10066007801900350076064918e80330064009800d0022033c28e861d003e0c6c111801d00024f543388dbb0101007e0028046803b0c6c3d8401b8032004c17d8005003a147430e801f004a006ca3287c728d6405c82a82132109009630e851d00260bec0028229053a19c4148829b03320094084822305464172012c2fb20d642fc111812c803f0064002851d0026007400680110476006c33885bf0cee0eec9778635018e000200ec0051d8608ec921801b800a147430e906d0446011a00cc00f000a00340688047048a006405a80008033001400980cf0d5a011c054831b04460a8c03d40138186001402380130022005c00280d10d5a033c05b801900024f54151801b24ea010a00dc0cf104e1a0424d80a88033003c00682448027004400b8005017e016c01f400d800a007c00680b50022017c0048075001e005c25493930ae63954381885d0f2606a2006c01f0e22017c00880170dd2001406d800f002605642ab866f0156010402c800d015d004e007801100be005c06d801f0e221ba4002807f0242450c02c80010122003629582f303a21d340059065045e44d2002c00f001a004c29581f30002078c3fb800511ae464400d801f018a3a3417f80192021006e009852b03e600040f19317100a003417980050e2206e400cc01b01510036009852b03e600040f187f7001a001406780b100aa003c8c880bb029e013c18e80330049004e00981e303e6000400c80910d72003c46b901104420c8c6b681548033032c00c801303e600040f186b90652404400740198196004c0f9800103c6001400c806b0d720acc15c800e8033004c0f181f300020074403801b0186003c159824c8027001400c87170002004c04880af0052015c007809106ee155c389868f09360c740368033007900a607180af008a19e400740138032004c01480d100661c5c000800d000a033c016800f06ee1ae42ca8329018500b602f8099205601aa014c0d10d721c5c00080050566003c2e380cd0499004e35c8005005202c401d804f01a6033c43d917500260552014c0190e2e0004002802d01ce00a4022806722b500a604f80a3003e1ae4067806b00520ca415782470faa0c9443d885f03fe07f424a849f0f1a04cc30d82d31b82049407c836f06f2059a016c0190c3a1c5c00095a50b8e003a014c85d104e033c33e82470189006e34386890325006600a82030d6e032c099801f001a001412080cf0fb64b5400d806b17361d7c00c401b819e0acc0d34019a5aa0cb419787db209e126c3de82d9105232d48ba868d036a06dc3c6857705aa037c19040138aea0112006c0050d5a) (q (ReplayFast.packedGroup 1 0x3c0c05e800321163d043dd8f0f215e42ec85184071cda20d47dd400b8c02002400290bb2172002c00184011f76166c857400d800200341478926801b) (ReplayFast.packedGroup 0 0x417c8007000215f409180110006180433840038e66003400480050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37440 : (runProg 6 (evenMask 217) (s37440,get4 s37440 0) p37440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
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
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h80 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37440 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7539,(R u1 Z4 1)⟩,⟨(R u20 Z926 20),Z4923,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1861,(R (R Z5717 u43 43) u107 107),Z1861,Z1861⟩,⟨Z2613,Z6775,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4020 u76 76),Z7727,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5833 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6860,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4469,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1450,Z5296,Z1450,Z1450⟩,⟨Z2260,Z6260,Z2260,Z2260⟩,⟨(R u63 Z3230 63),(R Z7035 u55 55),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4745 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1736,Z5535,Z1736,Z1736⟩,⟨Z2429,(R Z6553 u28 28),Z2429,Z2429⟩,⟨Z3522,(R Z7341 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R Z7577 u55 55),(R u65 Z28 65)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1893,(R Z5739 u117 117),Z1893,Z1893⟩,⟨Z2657,Z6795,Z2657,Z2657⟩⟩,⟨⟨Z293,Z4098,(R (R Z7752 u28 28) u52 52),Z293⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5217,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2052,Z5964,Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R Z6879 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z4555 u43 43) u107 107),Z493,Z493⟩,⟨(R (R Z1521 u26 26) u32 32),Z5443,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6340 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3337,(R Z7213 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R Z4806 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1759,Z1759⟩,⟨(R Z2475 u64 64),(R Z6628 u55 55),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,(R Z7412 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7607,(R u65 Z64 65)⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨Z1935,Z5769,Z1935,Z1935⟩,⟨(R Z2716 u84 84),(R Z6817 u55 55),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,Z7798,(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z5251,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),(R Z6028 u55 55),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z564,(R (R Z4595 u43 43) u107 107),Z564,Z564⟩,⟨(R u96 Z1639 96),Z5466,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3386,(R (R Z7256 u28 28) u55 55),Z3386,Z3386⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4845 u76 76) u117 117),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨(R Z2506 u80 80),(R Z6708 u55 55),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3663,(R Z7463 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R Z7646 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨Z1969,(R (R Z5800 u43 43) u107 107),Z1969,Z1969⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6840 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4356 u117 117),(R Z7828 u52 52),(R u7 Z342 7)⟩,⟨Z1381,(R Z5273 u117 117),Z1381,Z1381⟩,⟨(R u74 Z2166 74),Z6188,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3121 u122 122),Z6988,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z632,Z4649,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5490 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),(R Z6488 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7284,Z3456,Z3456⟩⟩,⟨⟨Z859,(R (R (R Z4869 u43 43) u76 76) u107 107),Z859,Z859⟩,⟨Z1845,Z5680,Z1845,Z1845⟩,⟨Z2585,Z6750,Z2585,Z2585⟩,⟨Z3727,(R Z7491 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7550 u52 52),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z4928 u43 43) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1865,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1865,Z1865⟩,⟨Z2642,(R Z6780 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u76 76),(R (R Z7739 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5843 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6864,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4500 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u61 61),(R Z5303 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2265 u43 43),Z6284,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7181,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4772 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1741,Z5540,Z1741,Z1741⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6564 u28 28) u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,(R Z7359 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,Z7584,(R u65 Z32 65)⟩,⟨Z1044,Z4964,Z1044,Z1044⟩,⟨Z1908,(R Z5748 u117 117),Z1908,Z1908⟩,⟨Z2661,Z6801,Z2661,Z2661⟩⟩,⟨⟨Z297,(R Z4108 u117 117),(R Z7759 u28 28),Z297⟩,⟨(R u96 Z1222 96),Z5224,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z5980,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6901,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4563,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1566 63),Z5447,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2299,Z6356,Z2299,Z2299⟩,⟨Z3352,Z7224,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4817 u43 43) u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5561,Z1763,Z1763⟩,⟨Z2481,(R Z6648 u52 52),Z2481,Z2481⟩,⟨Z3620,(R (R Z7421 u52 52) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7617 u55 55),(R u65 Z68 65)⟩,⟨Z1082,Z4996,Z1082,Z1082⟩,⟨Z1948,Z5777,Z1948,Z1948⟩,⟨Z2738,Z6822,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z330 71),Z4324,Z7804,(R u71 Z330 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5259 u43 43) u107 107),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2119 121),Z6052,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6952,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4603 u43 43) u107 107),Z603,Z603⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5471,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u62 Z2351 62),Z6432,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,Z7266,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R Z4851 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z5663 u43 43) u107 107),Z1818,Z1818⟩,⟨(R u57 Z2518 57),Z6718,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,(R (R Z7467 u55 55) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z3939 u43 43) u107 107),Z7663,(R u20 Z161 20)⟩,⟨Z1112,(R Z5017 u117 117),Z1112,Z1112⟩,⟨Z1974,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1974,Z1974⟩,⟨(R u126 Z2815 126),(R Z6845 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4382,(R Z7841 u55 55),(R u71 Z363 71)⟩,⟨Z1389,(R (R Z5279 u43 43) u107 107),Z1389,Z1389⟩,⟨(R u74 Z2175 74),Z6212,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u62 Z3189 62),(R Z6995 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z641,Z4668,Z641,Z641⟩,⟨(R u65 Z1704 65),(R Z5504 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2390 126),Z6500,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R (R Z7292 u52 52) u55 55),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z880 20),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1849,(R Z5689 u117 117),Z1849,Z1849⟩,⟨Z2590,(R Z6754 u28 28),Z2590,Z2590⟩,⟨Z3735,Z7508,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R Z7560 u55 55),(R u65 Z20 65)⟩,⟨Z969,Z4932,Z969,Z969⟩,⟨Z1869,Z5727,Z1869,Z1869⟩,⟨Z2646,(R Z6786 u80 80),Z2646,Z2646⟩⟩,⟨⟨Z268,Z4064,(R Z7743 u28 28),Z268⟩,⟨(R u71 Z1165 71),(R Z5052 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z5855,Z2024,Z2024⟩,⟨(R (R u57 Z2948 57) u61 61),Z6869,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4524,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1487,Z5420,Z1487,Z1487⟩,⟨Z2279,(R Z6304 u80 80),Z2279,Z2279⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7193 u80 80),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z705,(R Z4777 u76 76),Z705,Z705⟩,⟨Z1749,Z5545,Z1749,Z1749⟩,⟨Z2454,Z6576,Z2454,Z2454⟩,⟨Z3589,(R Z7390 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7590 u28 28),(R u1 Z36 1)⟩,⟨Z1051,(R (R Z4970 u43 43) u107 107),Z1051,Z1051⟩,⟨(R Z1922 u117 117),(R (R Z5756 u43 43) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2665,Z6806,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z4200,(R Z7763 u28 28),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5228,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2077 u120 120),Z5996,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6907 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4576 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1574 u32 32),Z5454,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2318 u61 61),Z6380,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4824 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5567,Z1788,Z1788⟩,⟨Z2488,(R Z6672 u55 55),Z2488,Z2488⟩,⟨Z3637,(R (R Z7446 u28 28) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7627,Z88⟩,⟨Z1088,(R (R Z5003 u43 43) u107 107),Z1088,Z1088⟩,⟨Z1956,(R (R Z5789 u43 43) u107 107),Z1956,Z1956⟩,⟨(R Z2744 u61 61),Z6831,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z334,(R (R Z4334 u43 43) u107 107),(R Z7813 u52 52),Z334⟩,⟨(R Z1363 u28 28),Z5263,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨Z3106,(R Z6961 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z618,(R (R Z4615 u43 43) u107 107),Z618,Z618⟩,⟨Z1659,(R (R Z5476 u43 43) u107 107),Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z6452,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3434,(R Z7270 u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z843 65),(R Z4857 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5668 u117 117),Z1823,Z1823⟩,⟨(R u121 Z2542 121),Z6723,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R Z7475 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3994 u76 76),(R (R Z7695 u28 28) u52 52),(R Z190 u84 84)⟩,⟨Z1121,(R (R Z5023 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6849,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4390,(R Z7847 u55 55),(R u71 Z370 71)⟩,⟨Z1393,Z5285,Z1393,Z1393⟩,⟨Z2242,(R Z6232 u55 55),Z2242,Z2242⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7000 u28 28) u55 55),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z649,(R Z4734 u76 76),Z649,Z649⟩,⟨Z1723,Z5524,Z1723,Z1723⟩,⟨Z2396,Z6516,Z2396,Z2396⟩,⟨Z3501,Z7308,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z907 90),(R Z4884 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1853,(R Z5703 u117 117),Z1853,Z1853⟩,⟨Z2599,Z6759,Z2599,Z2599⟩,⟨Z3753,Z7516,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R Z7564 u52 52),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),Z4954,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1874,Z5733,Z1874,Z1874⟩,⟨Z2651,(R Z6790 u80 80),Z2651,Z2651⟩⟩,⟨⟨Z287,(R (R Z4086 u43 43) u107 107),(R (R Z7747 u28 28) u55 55),Z287⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),Z5926,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2957 121),Z6874,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z484 74),Z4545,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1498 u94 94),Z5424,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2289 u107 107),(R Z6324 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3322,Z7203,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),(R Z4801 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R (R Z5551 u43 43) u107 107),Z1754,Z1754⟩,⟨Z2461,Z6592,Z2461,Z2461⟩,⟨Z3598,(R (R Z7401 u28 28) u80 80),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),Z4974,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1926,Z5762,Z1926,Z1926⟩,⟨Z2706,Z6813,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4220 u43 43) u107 107),(R (R Z7767 u28 28) u55 55),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),Z5233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),Z6012,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6919,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4590 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1584 96),Z5458,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2334,Z6404,Z2334,Z2334⟩,⟨Z3380,(R Z7252 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z779 u32 32),(R Z4841 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1794,Z5579,Z1794,Z1794⟩,⟨(R Z2502 u80 80),(R Z6696 u52 52),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3647,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R (R Z7632 u52 52) u55 55),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨Z1962,(R (R Z5794 u43 43) u107 107),Z1962,Z1962⟩,⟨(R u62 Z2780 62),Z6835,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4340,Z7823,(R u7 Z338 7)⟩,⟨Z1372,Z5269,Z1372,Z1372⟩,⟨(R Z2159 u10 10),(R Z6100 u55 55),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3117,Z6976,Z3117,Z3117⟩⟩,⟨⟨Z625,Z4627,Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5484 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z6468,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,Z7275,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R Z4862 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R (R Z5674 u43 43) u107 107),Z1831,Z1831⟩,⟨Z2560,Z6727,Z2560,Z2560⟩,⟨Z3712,(R Z7483 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z194,(R Z4008 u76 76),Z7713,Z194⟩,⟨(R Z1127 u94 94),Z5029,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5824 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6856,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4399,(R (R Z7852 u52 52) u55 55),(R u1 Z402 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5290,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2256,Z6245,Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R Z7020 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R Z4741 u76 76),Z654,Z654⟩,⟨Z1732,Z5530,Z1732,Z1732⟩,⟨(R u63 Z2411 63),(R Z6536 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3515,(R Z7322 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z913 u84 84),(R Z4892 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1857,Z5711,Z1857,Z1857⟩,⟨(R Z2608 u122 122),(R Z6763 u55 55),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3759,(R Z7526 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7541,(R u1 Z5 1)⟩,⟨Z943,Z4925,Z943,Z943⟩,⟨Z1862,(R (R Z5718 u43 43) u107 107),Z1862,Z1862⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6777 u52 52),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4022 u76 76),(R Z7728 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5036,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6861 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4472,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1458,Z5298,Z1458,Z1458⟩,⟨Z2261,Z6268,Z2261,Z2261⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7173 u80 80),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z676,(R Z4749 u76 76),Z676,Z676⟩,⟨Z1737,Z5536,Z1737,Z1737⟩,⟨Z2431,(R Z6556 u28 28),Z2431,Z2431⟩,⟨Z3524,Z7346,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨Z1032,Z4959,Z1032,Z1032⟩,⟨Z1898,Z5741,Z1898,Z1898⟩,⟨Z2658,Z6798,Z2658,Z2658⟩⟩,⟨⟨Z294,Z4100,(R (R Z7753 u28 28) u55 55),Z294⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5218 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2057,Z5968,Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R Z6880 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,(R (R Z4556 u43 43) u107 107),Z496,Z496⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R Z2294 u76 76),(R (R Z6344 u52 52) u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4809 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R (R Z5557 u43 43) u107 107),Z1760,Z1760⟩,⟨(R Z2477 u64 64),Z6632,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3610,(R (R Z7413 u28 28) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7608,(R u65 Z65 65)⟩,⟨Z1077,(R (R Z4993 u43 43) u107 107),Z1077,Z1077⟩,⟨Z1936,(R Z5770 u117 117),Z1936,Z1936⟩,⟨(R (R Z2717 u84 84) u120 120),Z6818,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4316,Z7799,(R u71 Z327 71)⟩,⟨(R u90 Z1316 90),(R Z5254 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2093 57),Z6036,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6936 u28 28) u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4598 u43 43) u107 107),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u96 Z1641 96),Z5467,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2346,Z6420,Z2346,Z2346⟩,⟨Z3388,Z7261,Z3388,Z3388⟩⟩,⟨⟨Z811,(R Z4847 u76 76),Z811,Z811⟩,⟨(R Z1815 u107 107),Z5656,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2507,(R (R Z6712 u52 52) u55 55),Z2507,Z2507⟩,⟨Z3665,(R Z7464 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R (R Z7650 u28 28) u52 52),Z141⟩,⟨Z1106,Z5014,Z1106,Z1106⟩,⟨Z1971,(R (R Z5802 u43 43) u107 107),Z1971,Z1971⟩,⟨(R u62 Z2789 62),(R Z6841 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4364,(R Z7830 u52 52),(R u7 Z343 7)⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R u74 Z2169 74),Z6192,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3123 u122 122),(R Z6990 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z635,(R Z4660 u117 117),Z635,Z635⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2384 126),(R Z6489 u55 55),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7287,Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R (R Z4870 u43 43) u76 76) u107 107),Z864,Z864⟩,⟨Z1846,Z5681,Z1846,Z1846⟩,⟨(R Z2586 u52 52),Z6751,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3729,Z7494,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7551 u55 55),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z4929,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1866,(R (R Z5723 u43 43) u107 107),Z1866,Z1866⟩,⟨Z2643,(R Z6782 u80 80),Z2643,Z2643⟩⟩,⟨⟨Z247,Z4054,(R (R Z7740 u28 28) u55 55),Z247⟩,⟨(R u71 Z1158 71),Z5042,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6865,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4516,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),Z5305,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2266 u43 43),(R Z6288 u52 52),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),Z7184,(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4773 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1743,(R (R Z5542 u43 43) u107 107),Z1743,Z1743⟩,⟨(R Z2451 u127 127),(R (R Z6565 u28 28) u55 55),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R (R Z7360 u28 28) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R Z7586 u52 52),(R u65 Z33 65)⟩,⟨Z1046,Z4967,Z1046,Z1046⟩,⟨Z1919,(R (R Z5753 u43 43) u107 107),Z1919,Z1919⟩,⟨Z2662,Z6802,Z2662,Z2662⟩⟩,⟨⟨Z298,Z4114,(R Z7760 u28 28),Z298⟩,⟨(R (R Z1231 u84 84) u120 120),Z5225,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,Z5984,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6903,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4564,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u63 Z1568 63),Z5448,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2306,Z6360,Z2306,Z2306⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R Z4818 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5562 u117 117),Z1764,Z1764⟩,⟨Z2482,(R Z6652 u55 55),Z2482,Z2482⟩,⟨Z3632,(R Z7423 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3873,(R Z7622 u55 55),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1084,(R Z4998 u117 117),Z1084,Z1084⟩,⟨Z1951,(R Z5779 u117 117),Z1951,Z1951⟩,⟨(R (R Z2740 u55 55) u61 61),Z6825,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4328,Z7808,(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5260,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6955,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4604 u43 43) u107 107),Z606,Z606⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R Z5473 u43 43) u107 107),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u62 Z2354 62),Z6440,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z7267,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z828 1),(R Z4852 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,Z5664,Z1819,Z1819⟩,⟨(R u57 Z2525 57),Z6719,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3689,(R Z7469 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R Z3976 u76 76),Z7678,Z163⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1975,(R (R Z5809 u43 43) u107 107),Z1975,Z1975⟩,⟨(R u126 Z2816 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4384,Z7843,(R u71 Z364 71)⟩,⟨Z1390,(R (R Z5280 u43 43) u107 107),Z1390,Z1390⟩,⟨(R u74 Z2177 74),Z6216,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u62 Z3191 62),(R Z6997 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z644,(R Z4679 u117 117),Z644,Z644⟩,⟨Z1706,Z5521,Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z6504,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R (R Z7297 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u90 Z895 90),(R Z4877 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1850,Z5691,Z1850,Z1850⟩,⟨Z2593,Z6755,Z2593,Z2593⟩,⟨Z3737,(R Z7510 u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7561,(R u65 Z21 65)⟩,⟨(R u20 Z971 20),(R Z4933 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1870,(R Z5728 u117 117),Z1870,Z1870⟩,⟨Z2647,(R Z6787 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z269,Z4068,(R Z7744 u28 28),Z269⟩,⟨(R u71 Z1167 71),Z5208,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z5858 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2954 121),Z6870,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4526,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1495 u94 94),Z5421,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2280,(R Z6308 u80 80),Z2280,Z2280⟩,⟨Z3317,(R Z7195 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R Z4778 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨Z2455,Z6580,Z2455,Z2455⟩,⟨Z3591,(R Z7393 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7591 u28 28),(R u1 Z38 1)⟩,⟨Z1054,Z4971,Z1054,Z1054⟩,⟨(R Z1923 u117 117),(R (R (R Z5757 u43 43) u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2694,(R Z6808 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z318 71),Z4208,(R (R Z7764 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5229,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2078,Z6000,Z2078,Z2078⟩,⟨(R u57 Z3020 57),Z6909,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4582,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1580 96),(R (R Z5455 u43 43) u107 107),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2319 u61 61),Z6384,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨(R Z754 u80 80),(R Z4838 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1790 u43 43),(R Z5568 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2491,Z6680,Z2491,Z2491⟩,⟨Z3642,(R (R Z7448 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R Z7628 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1093,Z5004,Z1093,Z1093⟩,⟨Z1957,(R (R Z5790 u43 43) u107 107),Z1957,Z1957⟩,⟨Z2772,Z6832,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4335 u43 43) u107 107),(R Z7815 u52 52),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5264 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2141,Z6076,Z2141,Z2141⟩,⟨Z3114,Z6965,Z3114,Z3114⟩⟩,⟨⟨Z620,(R (R Z4616 u43 43) u107 107),Z620,Z620⟩,⟨(R u1 Z1663 1),(R (R (R Z5477 u43 43) u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),(R Z6456 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3437,(R Z7271 u55 55),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,(R Z7479 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4002 u76 76),(R (R Z7696 u28 28) u55 55),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5024 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5819 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6851,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u80 80),Z4392,(R Z7849 u52 52),(R Z386 u80 80)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5286,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2253,(R Z6236 u80 80),Z2253,Z2253⟩,⟨(R u126 Z3195 126),Z7003,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z650,(R Z4736 u76 76),Z650,Z650⟩,⟨Z1724,Z5525,Z1724,Z1724⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3503,Z7309,Z3503,Z3503⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4885 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1854,(R (R Z5708 u43 43) u107 107),Z1854,Z1854⟩,⟨Z2602,Z6760,Z2602,Z2602⟩,⟨Z3754,Z7518,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R Z7565 u55 55),(R u65 Z25 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4955,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1879,(R Z5734 u117 117),Z1879,Z1879⟩,⟨Z2652,(R (R Z6791 u52 52) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z288,(R (R Z4088 u43 43) u107 107),(R Z7749 u28 28),Z288⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),Z5934,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2958 121),Z6875,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4548,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u62 Z1509 62),Z5425,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6328 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R Z4802 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R (R Z5552 u43 43) u107 107),Z1755,Z1755⟩,⟨Z2463,(R Z6596 u52 52),Z2463,Z2463⟩,⟨Z3601,(R Z7407 u80 80),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R (R Z7595 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),(R Z4975 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R Z2713 u120 120),Z6814,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4221,(R (R (R Z7768 u28 28) u52 52) u55 55),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z6016,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z551,(R (R Z4591 u43 43) u107 107),Z551,Z551⟩,⟨(R u96 Z1585 96),(R Z5460 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2336,Z6408,Z2336,Z2336⟩,⟨Z3382,(R Z7253 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z780,(R Z4842 u76 76),Z780,Z780⟩,⟨Z1797,(R Z5582 u117 117),Z1797,Z1797⟩,⟨(R Z2503 u80 80),(R Z6697 u55 55),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3651,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R Z7633 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1101,(R Z5008 u117 117),Z1101,Z1101⟩,⟨Z1963,(R (R Z5796 u43 43) u107 107),Z1963,Z1963⟩,⟨(R u62 Z2781 62),Z6836,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4344,Z7824,(R u7 Z339 7)⟩,⟨Z1373,Z5270,Z1373,Z1373⟩,⟨(R Z2160 u10 10),Z6172,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R Z3118 u122 122),Z6978,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z628,Z4628,Z628,Z628⟩,⟨(R u65 Z1692 65),Z5486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z6472,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,Z7278,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),(R Z4863 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5675 u43 43) u107 107),Z1833,Z1833⟩,⟨Z2570,Z6728,Z2570,Z2570⟩,⟨Z3713,(R (R Z7484 u52 52) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4012 u76 76),Z7714,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5030,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6857,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4408 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,Z5292,Z1447,Z1447⟩,⟨Z2257,Z6248,Z2257,Z2257⟩,⟨(R u126 Z3202 126),(R Z7026 u55 55),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z660,(R (R (R Z4742 u43 43) u76 76) u107 107),Z660,Z660⟩,⟨Z1733,Z5532,Z1733,Z1733⟩,⟨(R u63 Z2415 63),(R Z6544 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩,⟨⟨Z917,(R (R Z4894 u76 76) u117 117),Z917,Z917⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨(R Z2610 u122 122),(R Z6769 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3760,(R Z7528 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7547,(R u1 Z7 1)⟩,⟨Z958,Z4926,Z958,Z958⟩,⟨Z1863,(R (R Z5719 u43 43) u107 107),Z1863,Z1863⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6778 u55 55),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4024 u76 76),(R Z7729 u55 55),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5839 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2935 57),(R Z6862 u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4478 u43 43) u107 107),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1461,(R Z5299 u117 117),Z1461,Z1461⟩,⟨Z2262,Z6272,Z2262,Z2262⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7178 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4769 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1739,Z5537,Z1739,Z1739⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6557 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3528,Z7349,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7581,(R u65 Z30 65)⟩,⟨Z1034,Z4960,Z1034,Z1034⟩,⟨Z1899,(R Z5743 u117 117),Z1899,Z1899⟩,⟨Z2659,Z6799,Z2659,Z2659⟩⟩,⟨⟨Z295,Z4102,(R (R Z7757 u28 28) u52 52),Z295⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5220,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2058,(R Z5972 u80 80),Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z6881 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4561,Z499,Z499⟩,⟨Z1564,(R (R Z5445 u43 43) u107 107),Z1564,Z1564⟩,⟨Z2295,(R (R Z6348 u55 55) u80 80),Z2295,Z2295⟩,⟨Z3341,Z7222,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z4811 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5559,Z1761,Z1761⟩,⟨(R Z2478 u64 64),Z6636,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3611,(R Z7419 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,Z7613,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1078,Z4994,Z1078,Z1078⟩,⟨Z1937,Z5772,Z1937,Z1937⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6819 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4321,Z7800,(R u71 Z328 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5256,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2115 121),(R Z6044 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6949 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4601 u43 43) u107 107),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u96 Z1650 96),Z5468,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3390,(R Z7263 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R Z4849 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z5659 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2509 57),(R Z6716 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,(R Z7465 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3886,(R (R Z7651 u28 28) u55 55),(R u20 Z155 20)⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨Z1972,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1972,Z1972⟩,⟨(R u62 Z2790 62),(R Z6843 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4376,(R (R Z7832 u52 52) u55 55),(R u7 Z344 7)⟩,⟨Z1387,(R (R Z5277 u43 43) u107 107),Z1387,Z1387⟩,⟨(R u74 Z2171 74),Z6200,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6991 u55 55),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z637,Z4665,Z637,Z637⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),(R Z6492 u55 55),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z7288 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1847,(R Z5683 u117 117),Z1847,Z1847⟩,⟨Z2587,Z6752,Z2587,Z2587⟩,⟨Z3732,Z7497,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7557,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z4930,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1867,Z5725,Z1867,Z1867⟩,⟨Z2644,(R (R Z6783 u28 28) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z261,Z4056,(R Z7741 u28 28),Z261⟩,⟨(R u71 Z1161 71),(R Z5043 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5848 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4518 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5308 u117 117),Z1484,Z1484⟩,⟨(R Z2267 u43 43),(R Z6292 u55 55),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3302 126),(R Z7186 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4774 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1744,Z5543,Z1744,Z1744⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6568 u28 28) u55 55),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,Z7378,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7588 u28 28),(R u65 Z34 65)⟩,⟨Z1047,Z4968,Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R (R Z5754 u43 43) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2663,(R Z6804 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),Z4116,(R (R Z7761 u28 28) u52 52),(R u7 Z314 7)⟩,⟨Z1235,(R (R Z5226 u43 43) u107 107),Z1235,Z1235⟩,⟨Z2071,Z5988,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6905,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4565,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1571 63),(R Z5450 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3355,(R Z7228 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R Z4820 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨Z2485,Z6656,Z2485,Z2485⟩,⟨Z3633,(R Z7440 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3874,Z7623,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1086,Z5000,Z1086,Z1086⟩,⟨Z1953,Z5781,Z1953,Z1953⟩,⟨(R (R Z2741 u55 55) u61 61),Z6826,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4330,(R Z7810 u52 52),(R u71 Z332 71)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6956,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z609,(R (R (R Z4608 u43 43) u107 107) u117 117),Z609,Z609⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z5474 u43 43) u107 107),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u62 Z2356 62),(R Z6445 u55 55),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z7268,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z830 1),(R Z4853 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3690,(R Z7470 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3990 u76 76),(R Z7684 u55 55),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R (R Z5021 u43 43) u107 107),Z1115,Z1115⟩,⟨Z1976,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1976,Z1976⟩,⟨(R u126 Z2818 126),(R (R Z6847 u28 28) u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4386 u43 43) u107 107),(R Z7844 u52 52),(R u71 Z366 71)⟩,⟨Z1391,(R (R (R Z5281 u43 43) u107 107) u117 117),Z1391,Z1391⟩,⟨(R u74 Z2180 74),Z6220,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u62 Z3192 62),(R Z6998 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z646,(R Z4680 u117 117),Z646,Z646⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨(R u126 Z2393 126),Z6508,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R Z7298 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z897,(R Z4878 u76 76),Z897,Z897⟩,⟨Z1851,(R Z5694 u117 117),Z1851,Z1851⟩,⟨Z2596,Z6756,Z2596,Z2596⟩,⟨Z3738,(R Z7511 u55 55),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7562 u52 52),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z4935,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2648,(R Z6788 u80 80),Z2648,Z2648⟩⟩,⟨⟨Z270,Z4076,(R Z7745 u28 28),Z270⟩,⟨(R u71 Z1169 71),Z5210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2038 56),(R Z5864 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2955 121),Z6871,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4528,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1496 u94 94),(R (R Z5422 u43 43) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2282,(R (R Z6312 u28 28) u80 80),Z2282,Z2282⟩,⟨Z3319,(R (R Z7200 u52 52) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4780 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,(R Z5547 u117 117),Z1751,Z1751⟩,⟨Z2456,Z6584,Z2456,Z2456⟩,⟨Z3594,(R Z7398 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R Z7592 u28 28),(R u1 Z39 1)⟩,⟨Z1060,Z4972,Z1060,Z1060⟩,⟨Z1924,(R (R Z5759 u43 43) u107 107),Z1924,Z1924⟩,⟨Z2695,Z6810,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z319 71),Z4209,(R (R Z7765 u28 28) u55 55),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5230,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2079 u120 120),Z6004,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),Z6912,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4584,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1581 96),Z5456,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2320 u61 61),Z6392,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3375,(R Z7249 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z771,(R Z4839 u76 76),Z771,Z771⟩,⟨(R Z1791 u43 43),Z5570,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2497,(R Z6684 u52 52),Z2497,Z2497⟩,⟨Z3644,(R (R Z7449 u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R Z7629 u55 55),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1098,Z5005,Z1098,Z1098⟩,⟨Z1960,(R (R Z5791 u43 43) u107 107),Z1960,Z1960⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6833,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4336 u43 43) u107 107),(R (R Z7817 u52 52) u55 55),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z5266,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2147,Z6080,Z2147,Z2147⟩,⟨Z3115,(R Z6970 u55 55),Z3115,Z3115⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨(R u1 Z1666 1),(R (R Z5479 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2364 62),Z6460,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3439,Z7273,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z847 65),(R Z4860 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R (R Z5672 u43 43) u107 107),Z1827,Z1827⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R Z7480 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4004 u76 76),Z7705,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6852,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z387,Z4396,(R Z7850 u55 55),Z387⟩,⟨(R u90 Z1424 90),Z5287,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2254,Z6240,Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z7012,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z651,(R Z4737 u76 76),Z651,Z651⟩,⟨Z1726,Z5526,Z1726,Z1726⟩,⟨(R u63 Z2404 63),(R Z6528 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,Z7313,Z3510,Z3510⟩⟩,⟨⟨Z909,(R Z4889 u76 76),Z909,Z909⟩,⟨Z1855,Z5709,Z1855,Z1855⟩,⟨Z2605,Z6761,Z2605,Z2605⟩,⟨Z3756,(R Z7520 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R (R Z7566 u52 52) u55 55),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z4956,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1885,Z5736,Z1885,Z1885⟩,⟨Z2655,(R (R Z6792 u55 55) u80 80),Z2655,Z2655⟩⟩,⟨⟨Z289,Z4092,(R Z7750 u28 28),Z289⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),(R Z5950 u55 55),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2959 121),(R Z6876 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4553 u43 43) u107 107),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u62 Z1510 62),(R Z5427 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6332 u80 80),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3328,Z7208,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R Z4803 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R (R Z5553 u43 43) u107 107),Z1757,Z1757⟩,⟨Z2469,(R Z6600 u55 55),Z2469,Z2469⟩,⟨Z3602,(R Z7408 u80 80),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R (R Z7596 u28 28) u55 55),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),Z4977,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1929,Z5766,Z1929,Z1929⟩,⟨(R (R Z2714 u84 84) u120 120),Z6815,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4239 u117 117),Z7777,(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z5249 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6921,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z553,(R (R Z4592 u43 43) u107 107),Z553,Z553⟩,⟨(R Z1605 u127 127),Z5462,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2342,(R Z6409 u28 28),Z2342,Z2342⟩,⟨Z3384,(R Z7254 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z782 u32 32),(R Z4843 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1803,Z5653,Z1803,Z1803⟩,⟨(R Z2504 u80 80),(R Z6704 u52 52),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3653,(R (R Z7459 u52 52) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,Z7639,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨Z1966,(R (R Z5797 u43 43) u107 107),Z1966,Z1966⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6837 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4348,(R Z7825 u52 52),(R u7 Z340 7)⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R Z2161 u10 10),(R Z6176 u80 80),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3119 u122 122),(R Z6980 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z629,(R Z4636 u117 117),Z629,Z629⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2377 126),Z6476,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7279,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4864 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1836,Z1836⟩,⟨(R Z2581 u52 52),(R Z6730 u55 55),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3715,(R (R Z7485 u55 55) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4013 u43 43) u76 76) u107 107),(R Z7716 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5828 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z6858,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4413,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1448,Z5293,Z1448,Z1448⟩,⟨Z2258,Z6252,Z2258,Z2258⟩,⟨(R u126 Z3207 126),(R Z7029 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z666,(R Z4743 u76 76),Z666,Z666⟩,⟨Z1734,(R (R Z5533 u43 43) u107 107),Z1734,Z1734⟩,⟨(R u63 Z2417 63),(R Z6548 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,Z7332,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z4899 u76 76) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1859,(R Z5713 u117 117),Z1859,Z1859⟩,⟨(R Z2611 u122 122),Z6771,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3762,(R (R Z7529 u28 28) u52 52),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7548,(R u1 Z15 1)⟩,⟨Z961,Z4927,Z961,Z961⟩,⟨Z1864,(R (R Z5720 u43 43) u107 107),Z1864,Z1864⟩,⟨Z2640,(R Z6779 u80 80),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4030 u76 76),(R (R Z7732 u52 52) u55 55),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5038 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5841,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6863,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4484,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u61 61),Z5301,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2264 u43 43),Z6276,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7179,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4770 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1740,(R Z5538 u117 117),Z1740,Z1740⟩,⟨(R Z2449 u107 107),(R Z6560 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,(R Z7356 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7582,(R u65 Z31 65)⟩,⟨Z1038,(R Z4962 u117 117),Z1038,Z1038⟩,⟨Z1902,Z5745,Z1902,Z1902⟩,⟨Z2660,Z6800,Z2660,Z2660⟩⟩,⟨⟨Z296,(R Z4106 u117 117),(R (R Z7758 u28 28) u55 55),Z296⟩,⟨(R u96 Z1210 96),Z5223,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2061,Z5976,Z2061,Z2061⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6883 u52 52) u55 55),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z514,Z4562,Z514,Z514⟩,⟨Z1565,Z5446,Z1565,Z1565⟩,⟨Z2297,Z6352,Z2297,Z2297⟩,⟨Z3351,Z7223,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R Z4814 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5560,Z1762,Z1762⟩,⟨(R Z2480 u64 64),Z6644,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3613,(R Z7420 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7614,(R u65 Z67 65)⟩,⟨Z1079,Z4995,Z1079,Z1079⟩,⟨Z1942,(R Z5775 u117 117),Z1942,Z1942⟩,⟨Z2729,Z6821,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z329 71),Z4323,(R Z7801 u52 52),(R u71 Z329 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5258,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2117 121),Z6048,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6951,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4602 u43 43) u107 107),Z599,Z599⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5469 u117 117),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3422,Z7265,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),Z5661,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R (R Z7466 u52 52) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3907,(R Z7659 u55 55),(R u20 Z158 20)⟩,⟨Z1109,Z5016,Z1109,Z1109⟩,⟨Z1973,(R (R Z5805 u43 43) u107 107),Z1973,Z1973⟩,⟨(R u62 Z2792 62),(R Z6844 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4380,(R Z7838 u52 52),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5278 u43 43) u107 107),Z1388,Z1388⟩,⟨Z2173,Z6208,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z638,Z4666,Z638,Z638⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),(R Z6493 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7289 u55 55),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1848,Z5685,Z1848,Z1848⟩,⟨Z2589,Z6753,Z2589,Z2589⟩,⟨Z3733,(R Z7499 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7559 u52 52),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4931,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1868,Z5726,Z1868,Z1868⟩,⟨Z2645,(R Z6785 u80 80),Z2645,Z2645⟩⟩,⟨⟨Z267,Z4062,(R Z7742 u28 28),Z267⟩,⟨(R u71 Z1163 71),(R Z5047 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5853 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6867 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4520 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5419,Z1485,Z1485⟩,⟨Z2268,(R Z6296 u80 80),Z2268,Z2268⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7192 u28 28) u80 80),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4775 u43 43) u76 76) u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,Z5544,Z1746,Z1746⟩,⟨(R (R Z2453 u107 107) u127 127),Z6572,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3579,(R Z7381 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z7589 u28 28),Z35⟩,⟨Z1049,Z4969,Z1049,Z1049⟩,⟨(R Z1921 u117 117),(R (R Z5755 u43 43) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2664,(R Z6805 u55 55),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z316 7),Z4197,(R (R Z7762 u28 28) u55 55),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R Z5992 u28 28),Z2074,Z2074⟩,⟨Z3018,Z6906,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨(R u63 Z1572 63),Z5452,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2316 u61 61),Z6368,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3359,Z7234,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4822 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u43 43),Z5566,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2486,Z6664,Z2486,Z2486⟩,⟨Z3635,(R (R Z7445 u28 28) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7625 u52 52),(R u65 Z71 65)⟩,⟨Z1087,Z5002,Z1087,Z1087⟩,⟨Z1954,(R Z5784 u117 117),Z1954,Z1954⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6828 u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4332,Z7812,(R u71 Z333 71)⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨(R Z2131 u107 107),(R Z6064 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3105,(R Z6957 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z615,(R (R Z4614 u43 43) u107 107),Z615,Z615⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R (R Z5475 u43 43) u107 107),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u62 Z2358 62),(R Z6448 u55 55),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z7269,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4855 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u121 Z2541 121),(R Z6721 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3691,(R Z7471 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3992 u76 76),(R Z7693 u28 28),(R Z189 u76 76)⟩,⟨Z1118,(R (R Z5022 u43 43) u107 107),Z1118,Z1118⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R (R Z2821 u117 117) u120 120),Z6848,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4388 u43 43) u107 107),(R Z7845 u55 55),(R u71 Z367 71)⟩,⟨Z1392,(R (R Z5283 u43 43) u107 107),Z1392,Z1392⟩,⟨(R Z2183 u122 122),Z6224,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3193 62),(R (R Z6999 u28 28) u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z647,(R Z4716 u117 117),Z647,Z647⟩,⟨Z1720,(R (R Z5523 u43 43) u107 107),Z1720,Z1720⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,(R Z7304 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4879 u76 76) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1852,Z5696,Z1852,Z1852⟩,⟨Z2598,Z6757,Z2598,Z2598⟩,⟨Z3739,Z7515,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R Z7563 u55 55),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),Z4952,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1873,Z5732,Z1873,Z1873⟩,⟨Z2649,(R Z6789 u80 80),Z2649,Z2649⟩⟩,⟨⟨Z271,Z4080,(R (R Z7746 u28 28) u52 52),Z271⟩,⟨(R u71 Z1171 71),Z5211,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z5890,Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z6872 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4540 u117 117),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1497 u94 94),Z5423,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2285,(R Z6316 u80 80),Z2285,Z2285⟩,⟨Z3321,(R (R Z7201 u55 55) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),(R Z4782 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5549,Z1752,Z1752⟩,⟨Z2459,Z6588,Z2459,Z2459⟩,⟨Z3596,(R Z7400 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R Z7593 u28 28),(R u1 Z41 1)⟩,⟨Z1070,Z4973,Z1070,Z1070⟩,⟨Z1925,Z5761,Z1925,Z1925⟩,⟨Z2700,Z6811,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z320 71),Z4211,(R (R Z7766 u28 28) u52 52),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5231 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2080 u120 120),Z6008,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6918,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4589 u43 43) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 Z1582 96),Z5457,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2332,(R Z6400 u55 55),Z2332,Z2332⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z776,(R (R (R Z4840 u43 43) u76 76) u107 107),Z776,Z776⟩,⟨Z1792,(R Z5577 u117 117),Z1792,Z1792⟩,⟨Z2501,(R Z6688 u55 55),Z2501,Z2501⟩,⟨Z3645,(R (R Z7450 u28 28) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R Z7630 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1099,Z5006,Z1099,Z1099⟩,⟨Z1961,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1961,Z1961⟩,⟨(R u62 Z2777 62),Z6834,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4338,(R Z7822 u55 55),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5268 u43 43) u107 107),Z1369,Z1369⟩,⟨Z2157,Z6084,Z2157,Z2157⟩,⟨Z3116,(R Z6972 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z623,Z4625,Z623,Z623⟩,⟨(R u1 Z1672 1),Z5482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z6464,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,Z7274,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R Z4861 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R (R Z5673 u43 43) u107 107),Z1829,Z1829⟩,⟨(R Z2556 u117 117),Z6726,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,(R (R Z7481 u52 52) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4006 u76 76),Z7708,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z5027 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z5823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6854 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4397,(R (R Z7851 u52 52) u55 55),(R u1 Z398 1)⟩,⟨(R u96 Z1427 96),(R Z5288 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2255,Z6244,Z2255,Z2255⟩,⟨(R u126 Z3198 126),Z7017,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,(R Z4739 u76 76),Z652,Z652⟩,⟨Z1729,(R Z5528 u117 117),Z1729,Z1729⟩,⟨(R u63 Z2409 63),(R Z6532 u55 55),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3512,Z7316,Z3512,Z3512⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4890 u76 76) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1856,Z5710,Z1856,Z1856⟩,⟨(R Z2607 u122 122),(R Z6762 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3758,(R Z7524 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4957 u43 43) u107 107),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨Z2656,Z6794,Z2656,Z2656⟩⟩,⟨⟨Z292,Z4096,(R Z7751 u28 28),Z292⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨(R u56 Z2050 56),Z5956,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2960 121),Z6878,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4554 u43 43) u107 107),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1520 62),Z5429,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6336 u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3335,Z7211,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4804 u43 43) u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R Z5554 u43 43) u107 107),Z1758,Z1758⟩,⟨Z2472,Z6604,Z2472,Z2472⟩,⟨Z3603,(R (R Z7409 u52 52) u80 80),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3860,Z7605,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1075 u117 117),Z4991,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6816 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),Z7787,(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5250,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6024 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z555,(R (R Z4594 u43 43) u107 107),Z555,Z555⟩,⟨(R u96 Z1637 96),(R (R Z5464 u43 43) u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2344,(R Z6412 u28 28),Z2344,Z2344⟩,⟨Z3385,(R (R Z7255 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z783 u32 32),(R Z4844 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1813 u107 107),(R (R Z5654 u43 43) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2505 u80 80),(R Z6705 u55 55),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3661,(R Z7461 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R Z7641 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5012 u43 43) u107 107),Z1103,Z1103⟩,⟨Z1968,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1968,Z1968⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6839 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4352,Z7827,(R u7 Z341 7)⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨(R Z2162 u10 10),Z6180,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3120 u122 122),(R Z6982 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z631,Z4644,Z631,Z631⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),Z6484,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7283,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R (R Z5678 u43 43) u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2582 u52 52),Z6748,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3725,(R (R (R Z7488 u52 52) u55 55) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4014 u43 43) u76 76) u107 107),Z7723,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5032 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5830,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),Z6859,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4416,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1449,(R Z5294 u117 117),Z1449,Z1449⟩,⟨Z2259,(R Z6256 u28 28),Z2259,Z2259⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7032 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z667,(R Z4744 u76 76),Z667,Z667⟩,⟨Z1735,Z5534,Z1735,Z1735⟩,⟨(R Z2423 u43 43),(R Z6552 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z7333 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z922 20),Z4922,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1860,Z5715,Z1860,Z1860⟩,⟨(R Z2612 u122 122),Z6772,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3763,(R (R Z7530 u28 28) u55 55),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37440 ok37440)
