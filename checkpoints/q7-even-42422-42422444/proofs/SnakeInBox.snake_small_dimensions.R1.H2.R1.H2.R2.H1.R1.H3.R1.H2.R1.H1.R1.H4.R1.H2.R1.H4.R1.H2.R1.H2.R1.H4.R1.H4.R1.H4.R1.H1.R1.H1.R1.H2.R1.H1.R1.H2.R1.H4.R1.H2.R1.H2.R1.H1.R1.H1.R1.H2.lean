import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 116554273030184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1117009263874228308) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084331) (lf 8781316788803793485836) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1155211) (lf 112159514787898) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 918834384642457654) (lf 97318457409680) (lf 97318457409680)) (node (lf 990909030104334484) (lf 1130512368053829652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 7674728321559367811092) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 963880277192015930) (lf 13624713411) (lf 13624713411)) (node (lf 52233044189211) (lf 1130525564072607792) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303))) (node (node (lf 253975) (lf 7527172387765978988572) (lf 253975) (lf 253975)) (node (lf 48933703852101) (lf 1026938369496236096) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191888) (lf 909811792090447880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342663) (lf 7453376426261984362564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 94567328481320) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 954857684640153644) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 1117018059967381604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941733) (lf 828753600296828940) (lf 1941733) (lf 1941733))) (node (node (lf 7526974222789667537028) (lf 136348770959418) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11946721428) (lf 1035927976698970166) (lf 11946721428) (lf 11946721428)) (node (lf 119311441649815) (lf 1130534358420930582) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018103) (lf 6493992586751244533782) (lf 17249018103) (lf 17249018103))) (node (node (lf 5838725143) (lf 1117018060974129252) (lf 5838725143) (lf 5838725143)) (node (lf 97926681079912863791333380) (lf 1035944469373550650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 1130517869235929162) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 7969786164642314584102) (lf 3326235) (lf 3326235))) (node (node (lf 6644129827) (lf 9150539909450900865052) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1117019159478976576) (lf 58829979623499) (lf 58829979623499)) (node (lf 13134604257418382426148) (lf 936839987327189000) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490133) (lf 8781623065464292442182) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 7113867275) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 1116987273641459756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 137999044263944) (lf 15101206729) (lf 15101206729)) (node (lf 2105583) (lf 1071957875780075532) (lf 2105583) (lf 2105583))) (node (node (lf 1695919) (lf 7114063883) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 954863182601158710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 138001058660388) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105581) (lf 7305793441184017317910) (lf 2105581) (lf 2105581))) (node (node (lf 50029859676187) (lf 8264916049926136627228) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412634141899923931268) (lf 1117015860944044090) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690001951) (lf 882782497342062600) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 7969930279830390702118) (lf 3457321) (lf 3457321))) (node (node (lf 11611185315) (lf 94562295316520) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 9150593976835685220424) (lf 44535388921869) (lf 44535388921869)) (node (lf 56631493189671) (lf 118759604551688) (lf 56631493189671) (lf 56631493189671)) (lf 3457381))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 7305649324896429572116) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1117002668079775816) (lf 1543675923) (lf 1543675923)) (node (lf 532539) (lf 1008906379203444790) (lf 532539) (lf 532539)) (node (lf 8120967257) (lf 1130500274902138922) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 828755800259641370) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 963856087936090140) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127007486189767) (lf 963882476215304256) (lf 127007486189767) (lf 127007486189767)) (node (lf 1585320401323098192) (lf 738672804676943880) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244351) (lf 8781560002974881234992) (lf 3244351) (lf 3244351))) (node (node (lf 127005875298467) (lf 7114014760) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 112157300310092) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 1071971067906097160) (lf 15503777959) (lf 15503777959)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 783720904639398026) (lf 1117009263874179112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1008923970718351446) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535475786) (lf 7305586270103599759372) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1155085) (lf 9060433978) (lf 1155085) (lf 1155085)) (node (lf 1499315) (lf 1008906378532044854) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 1130534358286712852) (lf 52232775720983) (lf 52232775720983)) (node (lf 974935) (lf 7674737328758622568468) (lf 974935) (lf 974935))) (node (node (lf 10537312403) (lf 1035945568885194763) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 1035937872303685690) (lf 14161600707) (lf 14161600707)) (node (lf 50033349713947) (lf 138002669437008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7969786163542802956324) (lf 3162391) (lf 3162391))) (node (node (lf 1278096) (lf 8265042150715703230492) (lf 1278096) (lf 1278096)) (node (lf 12101460469257547055112) (lf 123151745499200) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778806307) (lf 792723697592205320) (lf 6778806307) (lf 6778806307)) (node (lf 3293515) (lf 8781541999571487998020) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 112159246352424) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 1035922479140782124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396644407632502292552) (lf 137999716098084) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906676909) (lf 828755799320117260) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 112159246352448) (lf 253969) (lf 253969)) (node (lf 30239992635415) (lf 7822320307239519846454) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1130500273828397082) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018073) (lf 828753600967917590) (lf 17249018073) (lf 17249018073))) (node (node (lf 100065692762246) (lf 85766202261532) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907840311491) (lf 1008923970718318650) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241755165) (lf 1130522267685158992) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 936849888703545382) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 963856089278496796) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 8412634141893413404744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604257418382180388) (lf 882798990016725000) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391835) (lf 8781623067663315697738) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 94567328596012) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 138000520839176) (lf 5839167571) (lf 5839167571)) (node (lf 16040730801) (lf 7674737324360576057356) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288473613) (lf 136348770959424) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 954863183674900534) (lf 16644513974) (lf 16644513974)) (node (lf 6510288983) (lf 1130525563267301412) (lf 6510288983) (lf 6510288983)) (node (lf 974959) (lf 7453376400973216923670) (lf 974959) (lf 974959))) (node (node (lf 50031738707987) (lf 819740898383806492) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 126450951569466) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 675621309442588680) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 1071957877793341482) (lf 3244331) (lf 3244331))) (node (node (lf 15369347237) (lf 954863182198259752) (lf 15369347237) (lf 15369347237)) (node (lf 51132458639373) (lf 954875277229064268) (lf 51132458639373) (lf 51132458639373)) (node (lf 65427854647335) (lf 909834881834975240) (lf 65427854647335) (lf 65427854647335)) (lf 3408231))) (node (node (node (lf 1630343) (lf 100059450884107) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1130500272888872972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 7305658332095684329492) (lf 2056419) (lf 2056419))) (node (node (lf 5570224147) (lf 112159514902604) (lf 5570224147) (lf 5570224147)) (node (lf 483383) (lf 109955995140154) (lf 483383) (lf 483383)) (node (lf 136903762043093) (lf 1130514568553513002) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 8191120065332397817882) (lf 3211529) (lf 3211529))) (node (node (lf 10537361549) (lf 85769020981276) (lf 10537361549) (lf 10537361549)) (node (lf 7896134315035445444742) (lf 1035940071326974016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345490649) (lf 882787994900283400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473729) (lf 8781623053369664536624) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981061849222) (lf 116553870213160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 9150593979034708475980) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 819749694074175532) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 8412724221582542372950) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164155175485482) (lf 6493947545257412608012) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017446539126980612) (lf 123154631229498) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1116992771199549494) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1130496975025029142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7674755343157132083220) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 123151745499147) (lf 117108525670533) (lf 117108525670533)) (node (lf 8338874188302428700867) (lf 1008918473160097850) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12765561280206010400794) (lf 1130522266879852612) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 7674737337554715590692) (lf 3293463) (lf 3293463))) (node (node (lf 1835152) (lf 8265060165114212745244) (lf 1835152) (lf 1835152)) (node (lf 119311039013063) (lf 136347495645248) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504023779) (lf 909817289648668680) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 8191327254005001420868) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 117656804573224) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 918828887084367916) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 138001997799494) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449960527) (lf 8191120057635816423436) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187979) (lf 117653516058635) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 900819988146356278) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130514567479771162) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315055288) (lf 7305676347593705472022) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675913) (lf 1008892084880736284) (lf 1543675913) (lf 1543675913)) (node (lf 125908377215173) (lf 123151745499194) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 1130534363252768862) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 85769021243420) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 8265096218100487585864) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 125909316706469) (lf 882802288551657480) (lf 125909316706469) (lf 125909316706469)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 900814488306286603) (lf 11074117765) (lf 11074117765)) (node (lf 385067) (lf 7822338316140471222316) (lf 385067) (lf 385067)) (node (lf 14430150867) (lf 111058526748680) (lf 14430150867) (lf 14430150867)) (node (lf 2105553) (lf 6051207677487115059220) (lf 2105553) (lf 2105553))) (node (node (lf 5436219409) (lf 954873081225707592) (lf 5436219409) (lf 5436219409)) (node (lf 3959775259) (lf 8412679167994082541622) (lf 3959775259) (lf 3959775259)) (node (lf 53332287332425) (lf 138001058676774) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105593) (lf 8781541974282720559126) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897410068490) (lf 7896026204447548293148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687883331) (lf 954873077803057216) (lf 56630687883331) (lf 56630687883331)) (node (lf 123160269340878) (lf 101165002031112) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 1071957878195994672) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 1116992771199516712) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 9150539935839179931724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911075) (lf 1071964470836232200) (lf 16040911075) (lf 16040911075)) (lf 3441003))) (node (node (node (lf 2751602697) (lf 918834388602028086) (lf 2751602697) (lf 2751602697)) (node (lf 35737416605713) (lf 1116987273641672748) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 1130525561656688652) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 7231916391796985692180) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 112159515033676) (lf 10403094675) (lf 10403094675)) (node (lf 175926223011888) (lf 6040322106) (lf 175926223011888) (lf 175926223011888)) (node (lf 136904298930389) (lf 1130534359763107882) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 936849887898239002) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 954848888547180572) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 116554273030208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248821471) (lf 999881586956746760) (lf 17248821471) (lf 17248821471)) (node (lf 3178821) (lf 1071964475802632260) (lf 3178821) (lf 3178821))) (node (node (lf 22542605918217) (lf 7114063912) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 963886874530332756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15504023753) (lf 6493920523659648335884) (lf 15504023753) (lf 15504023753)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 85765799510027) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 819749697295401004) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 1035951066443415642) (lf 16040714443) (lf 16040714443)) (node (lf 7315742765) (lf 7969687071156861091852) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 7114014731) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416491669) (lf 963870381587300406) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 1130514567211335702) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264583256) (lf 8191327227616722354196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 136348502523994) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 963886874261880890) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869909) (lf 1130517868967493702) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 7896161312436369653788) (lf 2886000675) (lf 2886000675)) (node (lf 14564335817) (lf 1035953265466703936) (lf 14564335817) (lf 14564335817)) (node (lf 15504007331) (lf 792724797103849480) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7969930297422576746566) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 125351036780555) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1008900880973955116) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 138004682154094) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 7674638245168773726220) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 125353386082368) (lf 1433739) (lf 1433739)) (node (lf 135802102669463) (lf 8412634131997808754742) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1130534358689366042) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711431637323710524) (lf 891813891356016662) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 153937533648916) (lf 7379472334386467536924) (lf 153937533648916) (lf 153937533648916)) (node (lf 125907840311429) (lf 136347495645242) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826911) (lf 747674506507681800) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7674737338654227218470) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 1008892085552283676) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263322349706) (lf 8412679177889687191624) (lf 113263322349706) (lf 113263322349706)) (node (lf 130307497435301) (lf 972874282441244680) (lf 130307497435301) (lf 130307497435301)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 954857684640038923) (lf 13221798021) (lf 13221798021)) (node (lf 909359) (lf 918828889097732140) (lf 909359) (lf 909359)) (node (lf 14430134419) (lf 138003608223752) (lf 14430134419) (lf 14430134419)) (node (lf 1153052362329948336) (lf 7305586274501646270484) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1450129) (lf 1008916276754251848) (lf 1450129) (lf 1450129)) (node (lf 4362575917) (lf 100062672404534) (lf 4362575917) (lf 4362575917)) (node (lf 5973385289) (lf 1130517866820010022) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 8781587010278994346006) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 85766202408988) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 1035937872303685696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690018385) (lf 936830091722391560) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 7674737344151785357360) (lf 3178801) (lf 3178801))) (node (node (lf 88859811084653856798556166) (lf 116553870164008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 963882477557563468) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911047) (lf 1071965570347876360) (lf 16040911047) (lf 16040911047)) (lf 3162479))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 936849887495585812) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 1026937269984591883) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 7114063930) (lf 5033746499) (lf 5033746499)) (node (lf 1117012018962530504) (lf 1130514568956166192) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453))) (node (node (lf 990878240020267148) (lf 1026906483658850332) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 116555346772032) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345441489) (lf 765696601867108360) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211591) (lf 936859785516154954) (lf 3211591) (lf 3211591))) (node (node (lf 1333088032240467976) (lf 1117002666804314152) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 2040037) (lf 7453151215494289850380) (lf 2040037) (lf 2040037)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 59930564976683) (lf 5682272791614206427148) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1269899) (lf 116553870163979) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 954863182198292534) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 1130514567077117972) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 109957203165242) (lf 14161584323) (lf 14161584323)) (node (lf 51133398212635) (lf 1130534360165761072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 7822320292945868685340) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1035945568885194816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859683) (lf 936833390257324040) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 7674737355146901635140) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138823) (lf 100059182333963) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 94564040261676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 16845283336) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 7305658327697637818380) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 109960223064128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349374612) (lf 100062672191542) (lf 12349374612) (lf 12349374612)) (node (lf 135804250415255) (lf 1130493676758532122) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 7305649325995941199894) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838921751) (lf 1117019160485757030) (lf 5838921751) (lf 5838921751)) (node (lf 112713432342723) (lf 116555346772026) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321693) (lf 1130522267282505802) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 882806693175001126) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 963856088204754972) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 136347495776320) (lf 58829174300739) (lf 58829174300739)) (node (lf 13134568224772871192612) (lf 972868784883023880) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3539285) (lf 7969930299621600002122) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 9329000488) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 7527172396562072010796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206673) (lf 137999715434504) (lf 15101206673) (lf 15101206673)) (node (lf 1958097) (lf 7305793435686459179020) (lf 1958097) (lf 1958097))) (node (node (lf 927837190414745734) (lf 9329000512) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1107986675685179542) (lf 8265096208204882935862) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401685) (lf 1130512369127571492) (lf 5973401685) (lf 5973401685)) (node (lf 2105565) (lf 7674728322658879438870) (lf 2105565) (lf 2105565))) (node (node (lf 50029725442067) (lf 8412490002516081475612) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670170696942895236) (lf 1035953265466703930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338127) (lf 891789696731021320) (lf 6510338127) (lf 6510338127)) (node (lf 3522857) (lf 8191291208715307974694) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565667) (lf 900814488306286632) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710789) (lf 1026930673317609544) (lf 59928551710789) (lf 59928551710789)) (node (lf 65428391780423) (lf 122058139484168) (lf 65428391780423) (lf 65428391780423)) (lf 3506533))) (node (node (node (lf 581639) (lf 94567328989228) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 954857686116761644) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 1130494775330652172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 7674584206371291693076) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 954875280517398604) (lf 1812111379) (lf 1812111379)) (node (lf 532535) (lf 9150593966940080570422) (lf 532535) (lf 532535)) (node (lf 8120901705) (lf 138001058709546) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 7231889373497756303386) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 85767947239452) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 112156226453568) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212121) (lf 747680004065902600) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 7969930285327948841008) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 136347495383080) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1117004865827717196) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143526599) (lf 999917870841004040) (lf 131407143526599) (lf 131407143526599)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 95669055742090) (lf 136347495645224) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 1026938369496268886) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164705535475754) (lf 7674521151578461880332) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42334217805837) (lf 6040272907) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 1026920777309962294) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1130488178931875862) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7969885233938512265236) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 117654858416139) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 109958276907066) (lf 15235342531) (lf 15235342531)) (node (lf 12765570287955625001034) (lf 138003206307928) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 15033663632) (lf 7822338307344378200092) (lf 15033663632) (lf 15033663632)) (node (lf 114912455614661) (lf 125351037190208) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181492323) (lf 101166075904008) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 7674755369545411149892) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 112155286634507) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 94565114003500) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 137999850315814) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 7305676342096147333132) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 116557292929088) (lf 647185) (lf 647185)) (node (lf 3691307031) (lf 7896107283534492270646) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068487) (lf 138001058578458) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018041) (lf 7305658333195195957270) (lf 17249018041) (lf 17249018041))) (node (node (lf 117657878806662) (lf 918820090991149084) (lf 117657878806662) (lf 117657878806662)) (node (lf 125908377182403) (lf 1026938369496236090) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305045) (lf 1130525566220091472) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 972878685722574886) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 1008892084881145884) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 918844282260521032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676963) (lf 891806189405683720) (lf 15906676963) (lf 15906676963)) (node (lf 3440987) (lf 8781623070961850581072) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 94562295316491) (lf 4630683653) (lf 4630683653)) (node (lf 401455) (lf 8412616112101741101100) (lf 401455) (lf 401455)) (node (lf 6107603027) (lf 16845832200) (lf 6107603027) (lf 6107603027)) (node (lf 1941713) (lf 7969885229540465754124) (lf 1941713) (lf 1941713))) (node (node (lf 5435957261) (lf 918844284206678088) (lf 5435957261) (lf 5435957261)) (node (lf 4094124059) (lf 9150539923744552026166) (lf 4094124059) (lf 4094124059)) (node (lf 66526426882121) (lf 1130534359360454692) (lf 66526426882121) (lf 66526426882121)) (node (lf 974943) (lf 7674737329858134196246) (lf 974943) (lf 974943))) (node (node (lf 85231410240267290920763402) (lf 7379517370382741323804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56629748359235) (lf 1117019159478976570) (lf 56629748359235) (lf 56629748359235)) (node (lf 123160269340878) (lf 738671705165299720) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260715) (lf 7305793452179133595690) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565637) (lf 963870381587218472) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947140) (lf 8265096220299510841420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13208400242012121219142) (lf 936856480001851400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383))) (node (node (node (lf 22541129293829) (lf 100059853537291) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737416622121) (lf 1008900880974168108) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 1130512367516958732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 7674593213570546450452) (lf 2056403) (lf 2056403))) (node (node (lf 3422773267) (lf 1026932874287022156) (lf 3422773267) (lf 3422773267)) (node (lf 483375) (lf 112155286831162) (lf 483375) (lf 483375)) (node (lf 123709622509769) (lf 1130517867088445482) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227913) (lf 8781415875692177211418) (lf 3227913) (lf 3227913))) (node (node (lf 14832345243) (lf 1116978477548388380) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 112157300195392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101321433) (lf 891795194289242120) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 891820490707484740) (lf 3506497) (lf 3506497))) (node (node (lf 1035927981531652230) (lf 117653516058664) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 1026932872340865100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 819749694476828716) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1008923971389489238) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 7231817308207136849932) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 126452897726522) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416606373) (lf 900819985864589366) (lf 12416606373) (lf 12416606373)) (node (lf 122610110882003) (lf 1130500273559961622) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 7969930269934786052116) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 125351037190155) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 1026932871938015290) (lf 1613893) (lf 1613893)) (node (lf 12765570287405265141786) (lf 1130525565414785092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408153) (lf 7969885242734605287460) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 8412634117704157593628) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1026943867054456896) (lf 14027399367) (lf 14027399367)) (node (lf 15369789635) (lf 936838887815544840) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 7674755370644922777670) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 9060433960) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 954857684640202796) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632368042000) (lf 138002266234954) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187975) (lf 6040322059) (lf 1187975) (lf 1187975)) (node (lf 101717107957911) (lf 9150485880549023481910) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 1130517866014703642) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 893021) (lf 7305703369191469744150) (lf 893021) (lf 893021))) (node (node (lf 5972877333) (lf 6715389547731715719196) (lf 5972877333) (lf 5972877333)) (node (lf 117111478853765) (lf 125351037190202) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 666609712007053320) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 1116978477548650524) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 954873079279550536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676933) (lf 891809487940616200) (lf 15906676933) (lf 15906676933)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 900814492802809900) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 918828888023990316) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 138002265882632) (lf 14295916739) (lf 14295916739)) (node (lf 2105521) (lf 6124994653782087483412) (lf 2105521) (lf 2105521))) (node (node (lf 1187981) (lf 954873077803057163) (lf 1187981) (lf 1187981)) (node (lf 4362575931) (lf 963870382929657910) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769429) (lf 1130511269750145062) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 7674755344256643710998) (lf 17249018081) (lf 17249018081))) (node (node (lf 10470252682) (lf 819740900128636956) (lf 10470252682) (lf 10470252682)) (node (lf 98530627489893313900199942) (lf 963880277192015936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967029966) (lf 882786895388639240) (lf 14967029966) (lf 14967029966)) (node (lf 3440941) (lf 7305793455477668479024) (lf 3440941) (lf 3440941))) (node (node (lf 56628540153895) (lf 4295442472) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 963882476483821644) (lf 114912724082885) (lf 114912724082885)) (node (lf 15504007367) (lf 936857579513495560) (lf 15504007367) (lf 15504007367)) (lf 3457387))) (node (node (node (lf 4899086345) (lf 954863185621057590) (lf 4899086345) (lf 4899086345)) (node (lf 35737416572945) (lf 1008900881645305900) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237829) (lf 1130534357749841932) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 963886877550231636) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 123151745286202) (lf 1597507) (lf 1597507)) (node (lf 136904298930377) (lf 138001058758704) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149))) (node (node (lf 14832345237) (lf 963856087936139292) (lf 14832345237) (lf 14832345237)) (node (lf 1646665) (lf 1008922871206674496) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 1071939182068416520) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195205) (lf 936857586492899398) (lf 3195205) (lf 3195205))) (node (node (lf 26940786663433) (lf 136347495432232) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 8265105231896812109908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040039) (lf 828743704692031500) (lf 2040039) (lf 2040039)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 85766202163211) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 94562295431212) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 123152416637018) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 8191048000041778364428) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 9329000506) (lf 112711552835717) (lf 112711552835717)) (node (lf 12349489316) (lf 100061598449718) (lf 12349489316) (lf 12349489316)) (node (lf 135804653084887) (lf 1130517865746268182) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307161204) (lf 7305604289999667413014) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3691175955) (lf 1026943867054456843) (lf 3691175955) (lf 3691175955)) (node (lf 55531042086981) (lf 116554273030202) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869901) (lf 1130522267014070342) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 3422871587) (lf 954848888949997596) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211819716) (lf 125351439925312) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1035953273856082082) (lf 101166210138120) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 8191291226307494019142) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 126452897726504) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 1026915279751872556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432137) (lf 137998104625160) (lf 14027432137) (lf 14027432137)) (node (lf 131407076245678) (lf 7969786150348663422988) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 125351036977163) (lf 1695883) (lf 1695883)) (node (lf 828762948696850582) (lf 918834386655871030) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061472918) (lf 1130494776941264932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 936849887629803542) (lf 2105595) (lf 2105595))) (node (node (lf 153937533648904) (lf 7527046286976412385308) (lf 153937533648904) (lf 153937533648904)) (node (lf 125908377182341) (lf 1026943867054456890) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690034775) (lf 765688905285599240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 7969885243834116915238) (lf 3326247) (lf 3326247))) (node (node (lf 55528357404677) (lf 1026906484061798428) (lf 55528357404677) (lf 55528357404677)) (node (lf 1679437) (lf 9150548940839411433544) (lf 1679437) (lf 1679437)) (node (lf 1062975421309026468) (lf 107764488110088) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375461))) (node (node (node (lf 1105927) (lf 963864884028997643) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 138004682096648) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 1712273) (lf 1026930675263766600) (lf 1712273) (lf 1712273)) (node (lf 4362575901) (lf 1116992771199811638) (lf 4362575901) (lf 4362575901)) (node (lf 8120901717) (lf 1130522264866586662) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 8781623039076013375510) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 900805692213379100) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 109958276907072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517712) (lf 972858889278226440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 7969885249331675054128) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120682653817520134) (lf 6040272936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 1008918473160212556) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 936859778536783880) (lf 16040911015) (lf 16040911015)) (lf 3211631))) (node (node (node (lf 221195) (lf 4295442443) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 1116987273641803820) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217476) (lf 1130496974890811412) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 972878684514615316) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 116555346771979) (lf 14161207443) (lf 14161207443)) (node (lf 5570617411) (lf 136347495432250) (lf 5570617411) (lf 5570617411)) (node (lf 1117015867454570696) (lf 1130517867491098672) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 1035913683047809052) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1117009263874179136) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101272273) (lf 792718200033984520) (lf 15101272273) (lf 15101272273)) (node (lf 3227975) (lf 972891881070067792) (lf 3227975) (lf 3227975))) (node (node (lf 1333091880732491784) (lf 954875276826345512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465223) (lf 1008922871206723668) (lf 5436465223) (lf 5436465223)) (node (lf 1876169) (lf 7674512144379207122956) (lf 1876169) (lf 1876169)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1026937269984591912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 61030076604459) (lf 6272568601973985820684) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 117653516009483) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 963870381587251254) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8781532965983954173972) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491029) (lf 1026938371845161046) (lf 5704491029) (lf 5704491029)) (node (lf 15235326147) (lf 1008916274136809530) (lf 15235326147) (lf 15235326147)) (node (lf 52232909905947) (lf 138001864130628) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7305703376888051138596) (lf 3293455) (lf 3293455))) (node (node (lf 778271) (lf 7896107269240841109532) (lf 778271) (lf 778271)) (node (lf 48933166948361) (lf 117654858416192) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913040483) (lf 747687700647411720) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 4295294987) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 1008900880973905964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 137998105485324) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941677) (lf 7453232280287582666764) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980976582794) (lf 109955995140107) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 1116992771199598646) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1130494776270176282) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 8781388851895389683734) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 819740897712603164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111478853827) (lf 1117009263874179130) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241820749) (lf 1130525565817438282) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 891813892429758502) (lf 3391773) (lf 3391773))) (node (node (lf 11476967587) (lf 8265105201110486532124) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 7896125307828606435400) (lf 58829979607107) (lf 58829979607107)) (node (lf 13134604253569890156580) (lf 999890383049900040) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359063) (lf 8191291228506517274698) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 7822320301741961707564) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 137999849668616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1958065) (lf 7674728317161321299980) (lf 1958065) (lf 1958065))) (node (node (lf 1187857) (lf 136348502523968) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 8412670160794827784246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348809) (lf 1130514568150859812) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941725) (lf 7969876227838769135638) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 125351439925306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338079) (lf 909804095508938760) (lf 6510338079) (lf 6510338079)) (node (lf 3162411) (lf 828759099868315690) (lf 3162411) (lf 3162411))) (node (node (lf 15369281699) (lf 100059450884136) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 9150611991234194735176) (lf 42336231399437) (lf 42336231399437)) (node (lf 65428391780391) (lf 130854232637448) (lf 65428391780391) (lf 65428391780391)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1116987274648551468) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 1130496974353940492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 963882479503720524) (lf 3422724115) (lf 3422724115)) (node (lf 532527) (lf 1026920777712959542) (lf 532527) (lf 532527)) (node (lf 123709622509781) (lf 1130511270018580522) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 7674611231267590848538) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038557708) (lf 1008892084880883740) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 127008023044291) (lf 1008918473160097856) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212113) (lf 792716001010696200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 8781587024572645507120) (lf 3408193) (lf 3408193))) (node (node (lf 819750800901554310) (lf 109955995140136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 8412724216084984234060) (lf 121510062301325) (lf 121510062301325)) (node (lf 127008828350631) (lf 1071975465952673800) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 94569476931722) (lf 1117015860944044072) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 117654858448982) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164705535279146) (lf 6125012663782550487052) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 80999653353768227677749252) (lf 9328869434) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 1035927976698921014) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 1130493676490096662) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 8191246162823429537812) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 117657073172566) (lf 14295408787) (lf 14295408787)) (node (lf 14161633475) (lf 1117002666804314170) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287955625000986) (lf 1130512371275055172) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 7305793448880598712356) (lf 3227927) (lf 3227927))) (node (node (lf 1835164) (lf 7896125283639350624284) (lf 1835164) (lf 1835164)) (node (lf 119310502125765) (lf 126450683035712) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913024067) (lf 882795691481792520) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 7969930296323065118788) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 116557292929064) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1116987273641410604) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 138000521404464) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 116553870213131) (lf 647199) (lf 647199)) (node (lf 7986405415) (lf 8265042165009354391606) (lf 7986405415) (lf 7986405415)) (node (lf 122609976533143) (lf 1130511268944838682) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 7674593214670058078230) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 963870385950048390) (lf 954848888546983964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747322053) (lf 1035945568885194810) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 999900283486847014) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 1026906483659063324) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 7896161336625625464904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369789637) (lf 1071950177184858120) (lf 15369789637) (lf 15369789637)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 94567328645164) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 900814490588217388) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 138001863180296) (lf 5704933395) (lf 5704933395)) (node (lf 1941681) (lf 8781559983183671934988) (lf 1941681) (lf 1941681))) (node (node (lf 3288473609) (lf 918844280247222283) (lf 3288473609) (lf 3288473609)) (node (lf 33539064422427) (lf 963870381855916086) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973401673) (lf 1130496976098770982) (lf 5973401673) (lf 5973401673)) (node (lf 909407) (lf 7969885235038023893014) (lf 909407) (lf 909407))) (node (node (lf 85232590831888008332066826) (lf 7527091322972686172188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630151028807) (lf 136347495776314) (lf 56630151028807) (lf 56630151028807)) (node (lf 15034212566) (lf 747678904554258440) (lf 15034212566) (lf 15034212566)) (node (lf 3309867) (lf 7674737340853250474026) (lf 3309867) (lf 3309867))) (node (node (lf 15369281669) (lf 100061598367784) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 8412670172889455689804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13208400242012121219110) (lf 972885277557686280) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083))) (node (node (node (lf 2751537157) (lf 100064886784054) (lf 2751537157) (lf 2751537157)) (node (lf 35737416605737) (lf 1026915279752085548) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 1130514566540247052) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056371) (lf 8191102047635353419796) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 1026932871938015243) (lf 5570256915) (lf 5570256915)) (node (lf 11732417493144888000542) (lf 116553870213178) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 136904298930391) (lf 1130522265135022122) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293449) (lf 828759098794573850) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 900805692213428252) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 1117004865827602496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 936831191234035720) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 936856486981271620) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707295297670) (lf 6040322088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 9150611993433217990732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 9060024331) (lf 548899) (lf 548899)) (node (lf 33538393350187) (lf 7822239236948668891180) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 9150593984532266614870) (lf 13893198023) (lf 13893198023)) (node (lf 7315742821) (lf 7305604284502109274124) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479126669) (lf 126450682773515) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606357) (lf 918834384642506806) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 138001058545686) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 8191291198819703324692) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 126452897726554) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 112157300195386) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 1130534361507938372) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 7969930278730879074340) (lf 3490073) (lf 3490073))) (node (node (lf 2617548835) (lf 918820093004709916) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 123152416636992) (lf 14564270279) (lf 14564270279)) (node (lf 15369789603) (lf 972867685371379720) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 7969903275824812474438) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 123154362794024) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 963864884029161516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 138002668888144) (lf 14027448525) (lf 14027448525)) (node (lf 13503516619794991923246) (lf 7305703363693911605260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 123154362794048) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 7822338321638029361206) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1130522264061280282) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 892989) (lf 7674638250666331865110) (lf 892989) (lf 892989))) (node (node (lf 5972877321) (lf 774704901707366428) (lf 5972877321) (lf 5972877321)) (node (lf 125908377247941) (lf 126450683035706) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 693631310173929480) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7969876236634862157862) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 8412724189696705167388) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 9150539933640156676168) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676901) (lf 909823886718533640) (lf 15906676901) (lf 15906676901)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 918828891312324652) (lf 11074183301) (lf 11074183301)) (node (lf 385063) (lf 8265060173910305767468) (lf 385063) (lf 385063)) (node (lf 14295916691) (lf 138002668584968) (lf 14295916691) (lf 14295916691)) (node (lf 1712305) (lf 828744804740546580) (lf 1712305) (lf 1712305))) (node (node (lf 11879456909) (lf 954873081494143048) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 9150548930943806783542) (lf 4094124077) (lf 4094124077)) (node (lf 6510288981) (lf 1130512369261789222) (lf 6510288981) (lf 6510288981)) (node (lf 2105569) (lf 7969930271034297679894) (lf 2105569) (lf 2105569))) (node (node (lf 85772310036618) (lf 8264961085922410414108) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217785703672605851654) (lf 1008916274136809536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843297) (lf 891794094777597960) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325))) (node (node (lf 56628540137507) (lf 109955995090984) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301387) (lf 8265105227498765598796) (lf 121510062301387) (lf 121510062301387)) (node (lf 15504007335) (lf 972886377069330440) (lf 15504007335) (lf 15504007335)) (lf 3506539))) (node (node (node (lf 4899282953) (lf 963870384875814966) (lf 4899282953) (lf 4899282953)) (node (lf 91880723694654925561987088) (lf 9150593961442522431532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 1130485979774369812) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126035161941164210) (lf 7674638249566820237332) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161191059) (lf 116554273030155) (lf 14161191059) (lf 14161191059)) (node (lf 4765294659) (lf 125351036977210) (lf 4765294659) (lf 4765294659)) (node (lf 9150593986187843240136) (lf 1130511270421233712) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3244301) (lf 7674737332057157451802) (lf 3244301) (lf 3244301))) (node (node (lf 14832345229) (lf 85767947288604) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453701) (lf 1026937269984591936) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305049) (lf 738675003700232200) (lf 15101305049) (lf 15101305049)) (node (lf 3227973) (lf 972886383511928902) (lf 3227973) (lf 3227973))) (node (node (lf 26940786647049) (lf 954873077803057192) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 8412679184486756958292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892553) (lf 7231790286609372577804) (lf 1892553) (lf 1892553)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 900814488306401324) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 1117015860944044122) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 8781343810401557757964) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 136347495383047) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349489300) (lf 1008906378532094006) (lf 12349489300) (lf 12349489300)) (node (lf 122610110881943) (lf 1130522263792844822) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583256) (lf 7674539171474529533974) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5838659603) (lf 123152416636939) (lf 5838659603) (lf 5838659603)) (node (lf 55531042021381) (lf 1008922871206674490) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241869853) (lf 1130525565549002822) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 7305703377987562766374) (lf 3277083) (lf 3277083))) (node (node (lf 6644097059) (lf 8265096193911231774748) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1117018059967332416) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 882796790993436680) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 8781587036667273412678) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 1035922479140831276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206733) (lf 137998641561608) (lf 15101206733) (lf 15101206733)) (node (lf 1958125) (lf 909828289194442764) (lf 1958125) (lf 1958125))) (node (node (lf 1433735) (lf 126452897726528) (lf 1433735) (lf 1433735)) (node (lf 1107986675685277862) (lf 9150503894947532996662) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 1130496975964553252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056429) (lf 972878684648833046) (lf 2056429) (lf 2056429))) (node (node (lf 153937533632520) (lf 7822194192156302082076) (lf 153937533632520) (lf 153937533632520)) (node (lf 8412670172896167502018) (lf 1035951066443415610) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338139) (lf 792710503452475400) (lf 6510338139) (lf 6510338139)) (node (lf 3408169) (lf 8191246172719034187814) (lf 3408169) (lf 3408169))) (node (node (lf 10773096719422698307588) (lf 819749693805658152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921925) (lf 1008916274136957000) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 108863999754248) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 73735) (lf 94567060422700) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 7896161321232462676012) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 7231817312605183361044) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 109960491778120) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 8412724203990356328502) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769417) (lf 1130525563401519142) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069837) (lf 918820090991296540) (lf 51129237069837) (lf 51129237069837)) (node (lf 118210990497987) (lf 1117002666804314176) (lf 118210990497987) (lf 118210990497987)) (node (lf 1585320401457348696) (lf 999880487445102600) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 8781541988576371720240) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120685952419553286) (lf 123151745237032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 1026932871938129996) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 972891874627551240) (lf 16577781959) (lf 16577781959)) (lf 3244399))) (node (node (node (lf 352267) (lf 109960223064122) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 100059853570102) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217428) (lf 1130500273425743892) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 6644359235) (lf 918844280247222330) (lf 6644359235) (lf 6644359235)) (node (lf 1117015867454554312) (lf 972874284387729456) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 7674593222366639472676) (lf 3162383) (lf 3162383))) (node (node (lf 253979) (lf 85769021030428) (lf 253979) (lf 253979)) (node (lf 44535120453641) (lf 117653784674368) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248821465) (lf 882790193923571720) (lf 17248821465) (lf 17248821465)) (node (lf 3260743) (lf 999917876880851032) (lf 3260743) (lf 3260743))) (node (node (lf 1400875) (lf 1117004865827602472) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1026937269984641108) (lf 6376005711) (lf 6376005711)) (node (lf 2040009) (lf 7969660049559096819724) (lf 2040009) (lf 2040009)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 116555346772008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 58830516477995) (lf 828744804203675660) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 6040272903) (lf 1663115) (lf 1663115)) (node (lf 11289668611578869858322) (lf 100061598400566) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 52232775721031) (lf 1130525562193559572) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 7453376399873705295892) (lf 974951) (lf 974951))) (node (node (lf 5704425477) (lf 1035945571099918422) (lf 5704425477) (lf 5704425477)) (node (lf 13624729795) (lf 1026930672914726970) (lf 13624729795) (lf 13624729795)) (node (lf 52232909840411) (lf 138001998348358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7453277329477995986980) (lf 3326223) (lf 3326223))) (node (node (lf 15100780689) (lf 900805693421453340) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852041) (lf 1117010363385823296) (lf 48933703852041) (lf 48933703852041)) (node (lf 7181475939) (lf 765702099425329160) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 8191246189211708604484) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 109960223064104) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 1026915279751823404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388905489) (lf 137999045009434) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676941) (lf 8191102043237306908684) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 109960491499584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691405351) (lf 7527172402059630149686) (lf 3691405351) (lf 3691405351)) (node (lf 122609976631447) (lf 1130496975293464602) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775325369) (lf 6494001593950499291158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782145171) (lf 85765799608348) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289283) (lf 117653784674362) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241820701) (lf 1130534361910591562) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 909828290939273254) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 8412679153700431380508) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 918844281186779208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 107598678076771388835266596) (lf 792726996127137800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 8781587038866296668234) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 819749693805658123) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 900814489514475564) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 138000118136840) (lf 1728595) (lf 1728595)) (node (lf 17248936113) (lf 7453376395475658784780) (lf 17248936113) (lf 17248936113))) (node (node (lf 1140957193) (lf 136347495432203) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 8486457137089800208438) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1130517866685792292) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754267504860) (lf 8781532967083465801750) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50031738740763) (lf 819740897981153308) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172896167501956) (lf 1117018059967332410) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6376087639) (lf 936825693675814920) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 7969786166841337839658) (lf 3195179) (lf 3195179))) (node (node (lf 11611185285) (lf 100059853537320) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 7896161338824648720460) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808136231) (lf 891820483057057800) (lf 61029808136231) (lf 61029808136231)) (lf 3359079))) (node (node (node (lf 1368199) (lf 100064618299446) (lf 1368199) (lf 1368199)) (node (lf 1071953480082866342) (lf 8265105209906579554348) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 102762974708232082422267924) (lf 792710508083281932) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 7231871355800711905300) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 112156226453515) (lf 1812127763) (lf 1812127763)) (node (lf 532511) (lf 1035927976967716918) (lf 532511) (lf 532511)) (node (lf 119311441764553) (lf 1130512369530224682) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 7969759136447480545306) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 1026906483658801180) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 1026932871938015296) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025179345) (lf 101165136265224) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 8191327243009885143088) (lf 3440961) (lf 3440961))) (node (node (lf 1035923583015338118) (lf 112155286831144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1008918473831350348) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 95668988559498) (lf 136347495776296) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 1117010363385856086) (lf 14027448519) (lf 14027448519)) (node (lf 13355929156955920744490) (lf 6272586616372495335436) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000833945388945089052676) (lf 123154362794042) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 100062672142390) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 8781541973183208931348) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 1117010364392734806) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 112156226453562) (lf 15235375299) (lf 15235375299)) (node (lf 12765570287955624935450) (lf 1130517868833275972) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 7674728330355460833316) (lf 3277079) (lf 3277079))) (node (node (lf 15033663632) (lf 918820091930968092) (lf 15033663632) (lf 15033663632)) (node (lf 13490512069) (lf 7114276928) (lf 13490512069) (lf 13490512069)) (node (lf 6913024035) (lf 891802890870751240) (lf 6913024035) (lf 6913024035)) (node (lf 3490125) (lf 8191291225207982391364) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 116553870016523) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 900814488306450476) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502292496) (lf 138001863581764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449960551) (lf 7969759128750899150860) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 117656804573248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 8412616117599299239990) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 1130512368456482842) (lf 135804653068439) (lf 135804653068439)) (node (lf 16711884985) (lf 8781397859094644441110) (lf 16711884985) (lf 16711884985))) (node (node (lf 117659959222406) (lf 85767947091996) (lf 117659959222406) (lf 117659959222406)) (node (lf 125907840344261) (lf 1117010363385823290) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304989) (lf 1130534362850115672) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 1071957877524906022) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 1035913683048022044) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 954873078205808712) (lf 113813212455107) (lf 113813212455107)) (node (lf 15369789605) (lf 101166881308680) (lf 15369789605) (lf 15369789605)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 900814492534374444) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 9150485875051465343020) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 138001997414408) (lf 6107619411) (lf 6107619411)) (node (lf 15906513073) (lf 8191327223218675843084) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957257) (lf 918844284475113544) (lf 5435957257) (lf 5435957257)) (node (lf 3959840811) (lf 8265105215404137693238) (lf 3959840811) (lf 3959840811)) (node (lf 8120901719) (lf 1130500274633703462) (lf 8120901719) (lf 8120901719)) (node (lf 210014640652382) (lf 8191246163922941165590) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590957989897477251082) (lf 7822239228152575868956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687899719) (lf 918844280247222336) (lf 56630687899719) (lf 56630687899719)) (node (lf 15034212558) (lf 792714901499052040) (lf 15034212558) (lf 15034212558)) (node (lf 3326251) (lf 972878686393663536) (lf 3326251) (lf 3326251))) (node (node (lf 1026915284114751620) (lf 1008906378532012072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 954875278302806092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13208400238163494748198) (lf 999906875724562440) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391851))) (node (node (node (lf 4899020805) (lf 900819990092513334) (lf 4899020805) (lf 4899020805)) (node (lf 26941055115281) (lf 94565114265644) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530389) (lf 1130517865075179532) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 7231889370199221420052) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 112157300195339) (lf 10134659219) (lf 10134659219)) (node (lf 4362575921) (lf 117653516058682) (lf 4362575921) (lf 4362575921)) (node (lf 123709622493385) (lf 1130525563669954602) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 918820090991345692) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093574) (lf 963886874261880896) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101321425) (lf 972859988789870600) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 972885284000301124) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 125351036977192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 1117004865827848268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1892581) (lf 6272559594774731063308) (lf 1892581) (lf 1892581)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573195) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1026938369899003990) (lf 14966972619) (lf 14966972619)) (node (lf 7315742797) (lf 7453178237092054122508) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 7114014727) (lf 95118293049477) (lf 95118293049477)) (node (lf 12013838485) (lf 954863182198341686) (lf 12013838485) (lf 12013838485)) (node (lf 119311441748119) (lf 1130512368188047382) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 8781587009179482718228) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 7114276875) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505183301) (lf 1117004865827602490) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321755) (lf 1130514570432561222) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 8191327236412815376420) (lf 3522841) (lf 3522841))) (node (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 1117015860944044096) (lf 14564270277) (lf 14564270277)) (node (lf 15504007363) (lf 999889283538255880) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 8191264204709729747014) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 125353386082344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 94564040310828) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 138003608412254) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 7453277316283856453644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 123151745286155) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1130525562596212762) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 761917) (lf 8781442895090918227990) (lf 761917) (lf 761917))) (node (node (lf 5972860937) (lf 774704902110019612) (lf 5972860937) (lf 5972860937)) (node (lf 117111747289221) (lf 7114276922) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008927826794610844) (lf 738667307118723080) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711))) (node (node (lf 55528357404707) (lf 8486511165991677591580) (lf 55528357404707) (lf 55528357404707)) (node (lf 112163810721930) (lf 8265105225299742343240) (lf 112163810721930) (lf 112163810721930)) (node (lf 15369543845) (lf 936845484885409800) (lf 15369543845) (lf 15369543845)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 954857688062918700) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8412634126500250615852) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 138003205521416) (lf 14430134467) (lf 14430134467)) (node (lf 17248690353) (lf 7231799298206673846292) (lf 17248690353) (lf 17248690353))) (node (node (lf 14026940557) (lf 963880280480464968) (lf 14026940557) (lf 14026940557)) (node (lf 4094124061) (lf 1026920777310224438) (lf 4094124061) (lf 4094124061)) (node (lf 66526426865737) (lf 1130514568285077542) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 8191291199919214952470) (lf 3162371) (lf 3162371))) (node (node (lf 10403070090) (lf 8412535038512355262492) (lf 10403070090) (lf 10403070090)) (node (lf 98531217821732469624815622) (lf 1026930672914726976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690051161) (lf 909808493555515400) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 7969876242132420296752) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 112155286781992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 8412679180088710447180) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 999907975236206600) (lf 16577847527) (lf 16577847527)) (lf 3539307))) (node (node (node (lf 79791760605864921497911300) (lf 1008906378532012043) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 1026915280154820652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 891813891221798932) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 116557561413716) (lf 10403111059) (lf 10403111059)) (node (lf 5033730115) (lf 126450682822714) (lf 5033730115) (lf 5033730115)) (node (lf 1008925627905638600) (lf 1130512369932877872) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260685) (lf 7969903251635556663322) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 1008892084880932892) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 1035944469373550656) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305041) (lf 747682203089190920) (lf 15101305041) (lf 15101305041)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439))) (node (node (lf 1333091880732508196) (lf 109957203165224) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 963886875604074580) (lf 1695823) (lf 1695823)) (node (lf 16711999689) (lf 7305577262904345001996) (lf 16711999689) (lf 16711999689)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 94560953106443) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 918828887084318764) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 9150621011627589025888) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 7969732107153134878732) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 136347495383051) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101167016476820) (lf 1026920777310011446) (lf 101167016476820) (lf 101167016476820)) (node (lf 135804250415303) (lf 1130525562327777302) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307144792) (lf 6125057705276382412822) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3691241495) (lf 125351439925259) (lf 3691241495) (lf 3691241495)) (node (lf 97926090784102505085681668) (lf 1026937269984591930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 7674638259462424887334) (lf 3293467) (lf 3293467))) (node (node (lf 3422904355) (lf 954848890023739420) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 126450951569472) (lf 50032947060803) (lf 50032947060803)) (node (lf 13134604257418382426180) (lf 891803990382395400) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473749) (lf 8191327255104513048646) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 9060565032) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 94565114052652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 137998775795720) (lf 14027432081) (lf 14027432081)) (node (lf 16040960177) (lf 936849886958714892) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695879) (lf 126450682822667) (lf 1695879) (lf 1695879)) (node (lf 1107986675685277846) (lf 7896161326730020814902) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 1130500274499485732) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 1071957876451164182) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 774704903854850076) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 123152416636986) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338135) (lf 101164465094664) (lf 6510338135) (lf 6510338135)) (node (lf 3424553) (lf 8191264187117543702566) (lf 3424553) (lf 3424553))) (node (node (lf 10773348921001831055364) (lf 94561892663336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140427) (lf 109958277054536) (lf 51132727140427) (lf 51132727140427)) (node (lf 61029808365607) (lf 114361557975048) (lf 61029808365607) (lf 61029808365607)) (lf 3424613))) (node (node (node (lf 188423) (lf 94564040146955) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 954857685043019820) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 1130488178260787212) (lf 51133264076869) (lf 51133264076869)) (node (lf 13651122103079349665842) (lf 7453178241490100633620) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 1117002667811340360) (lf 1204243) (lf 1204243)) (node (lf 4362559543) (lf 8486511180285328752694) (lf 4362559543) (lf 4362559543)) (node (lf 6510288969) (lf 1130534359494672422) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020038606868) (lf 954848888547131420) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118211393167559) (lf 954875276826345536) (lf 118211393167559) (lf 118211393167559)) (node (lf 1585320401457348688) (lf 1071938082556772360) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195187) (lf 7674755358550294872112) (lf 3195187) (lf 3195187))) (node (node (lf 88859811120685952352403462) (lf 125351036928040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 1035940071327088716) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 999913472794427400) (lf 16577781927) (lf 16577781927)) (lf 3285391))) (node (node (node (lf 614411) (lf 109960491499578) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 900819985864540214) (lf 11879686289) (lf 11879686289)) (node (lf 972894631594852500) (lf 138001058529300) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991351) (lf 7453367392674450538516) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 117656804606038) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 954873077803057210) (lf 13356277955) (lf 13356277955)) (node (lf 52233044189259) (lf 1130522265537675312) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 1116978477548437532) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1008923970718318656) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248821457) (lf 891797393312530440) (lf 17248821457) (lf 17248821457)) (node (lf 3293511) (lf 1071975470918910040) (lf 3293511) (lf 3293511))) (node (node (lf 58827831877675) (lf 963886874261880872) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 116555346821204) (lf 7449747535) (lf 7449747535)) (node (lf 136354878750920) (lf 8191020978444014092300) (lf 136354878750920) (lf 136354878750920)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p33573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c10750e9988243a4654910518ee439c0fa910aa1d331048828c7721ca439c874910f0cda1984877510fa1ca0ad465550e9a1ce443c03680712222441463b90e904ba03641408211032206242aa857b0ad605640b88cb3196e317c1fe843100f2023437dc7970ec61bea888c07521cd443e65a910518ee4394873866d0cc2443c877c2bd194a07c4877510fa1ca04d465582b51915443606a82350501442e8778caaa13f020406a8235213d44166558c41220a328c872910721cd44263f88766a20f017408186bf026201d40388137191632d415a8ca504aa07cc65480d9032206242b5857b02f232dc6598081046a01440c283fd0502028c12d83bb085a41a4371c6e30f2d4416081866d220706d415051018356098410750ff993e1b3465050fd84ba079287dc69b21f31ae43f78803100143de3f28740a1df0a64651504f80ca413a34ec6770896136c28c869c8dcb1b943d0503184ba40c2872d0e521dd43d6803855ca1e719fc34d47a990061ea2873c9e105c227c23f8c7f30fe11c1638280ae8f37200c3cd50e5a1ce4392878ca2b05c228fa877d0e715f143b665c90eb8d9a32da874cca50cda198464582c505562a3c873c2e905c22a8a872c2e3151d438e21e8658a1c340fc171827aa1bf020c10690dd806240ba86dc08301e205b40aa503781a640da86cc737207a31ee63d81311921435e653860519613f4e7e98c40a1ab107c2a750d385f2005a868c1f5053232ea39bc0f1205d18ce03087030e6e02bc31981dea15702bc82987468e8b1fec3a24cbd997a42ac63250cf8d7a1aec2118658a19b159c25c50cb99d23ff467350c9876a42b41dd803b011d431e0cc85c703bd4316030903f03ba171c67350c38fd61cd2860c0cd019230ea85fc1ef03e6310a65ec21f042e32f285ec01d205d42ee3f586eaa173314c7fe8c4ea16f181466b50b5880a102466b8ffd19a941c602f80af20e20492859c0d1015d42c606d857b032142be06680c920ce412461d50ad810e3ff41da8c6b07ae3462855c21318c142a666b85c71a2d1d6e3ad8090a14f1ff437950a5a07209da851cca51962171c7fe8cae9f83197c35c8fc10fcd428668c907b1a55412e2d0865f20961eea84fc051013d42763fe8746a0df41bc39a509b80c2420a83dc41b20f54266057808f212f1bf43fd86f0a12b014c05146d980761b8403b81d90dce005436c877706a941262069048a12710142048d16a0d71e04371c0af0dc61c1a370c7310e721b6437086e70efe41aa848c701015d1b7e05786fd0e021b6436f86e70ef641ae8358076a11f1fac3bd508d8462082a845c7390f5e1dfa844c06100c63352843c4170aa542160c9820ea10706640ec504981024122840c171031141fe17c848f06b541f6018820ea0f712b42a9507999f23ff467b50779ffa347283accaf1ffa32c23adc6f30ffa1d6a839c087081a030a386c7eb0e1941c6386906f8fd61c0213cc0af0e0a09e43aec6e10eb941b67e78658a0d7001c1aa506980f601f4653506781a2033462a5037810205c481b47098ff61c22832c7df0e3941368268730a0c705a482850618ff61cc282fc7fd0e3141760d2820e9fb30eec7fe83dd07ae347c68a8d2d00c60fec17a837520b234c420b854f0aa615542428fd8a0b71fec3bb505987f6018c0bf80af0dfa1c0436c86df0f221dec215853b06a5415e05790558e32414e3fe86fea0a3020c0a9504f81de04a2387c70f0fbe1cda826c7fb0dcd412e40787e6a0930f5c1da4fe9810e3fa2823c6e10e71411640187cea0871ce405786e10e0941067e78d30a07b020c81e503f8332075a81ec0f702ad40ee13a9039815e1d643fd86fca06f013c04f5035880e100c819cd1f1ffa349a818c1a303c940be0418156a05b106c2a9502b8cd619841b5836d083612da814c32d204f14c423d502589d21ac2811c1ad035e19d234ec4650f421a74372c6e50fed4086291855ca03f05140af501d85120a7280dc68f058e1ac280cc1a9006d405622884e92029405e2288533202b044c23e50138ab640463cd88030f65403e31186c68e4f1c9c3cec7f30f391e9e3d3880f0e451c563728714a01b203c3d3500b81b20a023d2c80f0f4940261308208a00f1fc43f987b4a00b0074019833ea00712b42528100a00314ac0c64fff8a5a06321d8c30707613ff60438415060e0ee27fdc0b703153fe6034836b0d220da23bec77d1fef1f7c3874ff586d63fce2e985dd0ce93fc605d80bf006d3fbe35c87bf0fe620120d4c1a7035219d27f6c069082a0da27f5c08718b23fa620b83b89fcf1a342a64fe58d5e13f27f1c0f508b53f8629683f09fbf198c33784b69fbb0fe4217455f8a7a157a7edc52d07e93f661a9842b1faf1ddc25dc7fb0f210ec60438415076112d625d866509693f562bf85770d8d15b62b685650d8d3f4e629850718b13f4625b84b50d220e2a7e5c08706023f2a1c5c40f00d20e2c17f836a9f9f15bc7e6c4110a9d3f2e1e9840d07613f260e681c5006d3f1e29a86c69f8b146c1d086171f87142c35c87a71f83203c3ff460d8c2e0e843064fbf8cee1a6c2d08fbd8fde1ef640187bc9f771ae43aa87e5100d3ee63158fb78a5a1b1a7dac51b074214427d9c5170a192036407880c9f6319dc34184cf0d393ebe2298455006d3eb628b853b089e142a34cc6770d31) (ReplayFast.packedGroup 6 0x107436d90d31a3945e60438419076a0ee4061830101a60fd221fc43f018545de06980c2a2db141c0a3807b0d7a0b448b6912d010a4404131820b041e064c0d291711a2e45bc2079175818619248b9c0d7048545c60428263041e00d420c83b8a2df017468b8d2119ae331420e80cf07fa09540f8863b0b7a410a8b6c2d1028e190c8b5c4070a0e01ec35f86bd22d2021c20c83b507720eec01a82f306020fd48b580d320b2030c1318ceaa2d301746748d21010a440413180cf22d1416603d80cf06fa41628b5c2450496030c10780d519c145a6107837d19ae069412a8cc522cf02bc0f8803f22cb1c0485d8076a2c717a467b86491a314586698848f1941457e63890491a55457663990491a59454e8a98d26a2b733bc6328ceb0a0e412467451599942039c8abc2d102a1455664c83a5075934163668d048e0f1c1c05751538d9a349289ec51d05a218142838509074a081410383a9186e1b2416e913ca2a3327c2838c98a29f347c3668d1ca29b32842028c98a297442c67385e921961014678512da196141c67750ffa0d244b40a880e721fd44b638e82d1225945268968cf0a28f11dc27e514587760ed28a1c3bb0855450602e80af0e021fac3bd86ff0ffa1d1c1bc82f506aa16f40f3819305d70bac100513f803e079a89ec1a1033e187c7e0513b82a644e686b8cb8a26f31b46398507075b18141d64cf584a233d289ac3b919d144ce85d8794a2630b747e043a584a20b44009801502a20e94103512f8d9a340236fc05d0dbd44b63668ceea2573ff46925129891e41c2849d0931a3e100469351278dfa02ba83ac403080e41d2892c5d919ed448e1be8430a23f096412a8cdea23700fc0de5077a0ee349288cc21104ed445e15682a71f8144463028b36a21b0dc41b58395096d410e82181d8a20f0b8c0eb50e782261202868c80320df1fa432f49c585c2271282ec19905a2084410050538aaa10c2542c2e3150932561718c94a06b2a6c1748af085db0b441764d0b890a15542a64d098b7a18ea683ccf10c66332a2f4c5e90c7534163028d2499eb09646784cf38b7a079a671c5db0c7533062059034995741bc0ee4c9585c22a1a63fc6cd19e131de174887a85d7084414042358556324a036c07500e201b417581f303e208d46608cf30c66338c127819900ba19b433082bd18ee32541558131026a31fc6858cf50e6e32aa67ac18100fa039c1688a7f072e0e641ca8d051a12341c17a83fb197f005c05790530db531de3368065025203bc14e47df8f5e1d3211ac2eb04aa08d23a5c08520b908d6175869704691c763a58cb88c67069487343a38ff61e44218423583e207cc036807100ea017433686610746036416482c5207a06240c881590aaa18cc11a82a1194605c403d817d18c21c7414086450caa08446658cc7011a0ffc88e471d84be332c32a8cc707fe446a11ac5550d7e0a640bc8c770102014411a910d00f605f4051825f077610f46448c8507fe4462319c55502b20a94038807500ba1afc3368103054205e4883808100a208d4886807b02fa038c051825b04be0eec21e8cbf19d634b40cc82d102961c743ef8632997f05f403d84330f2e1d8c3838721015e052c1ff874b85a233c21d1ccbf00ba1afc14c8c7d026e04c467f8c93207a32a40be83a3010a0694106820f046202d438dc17903110e8e81e8ca918fa1afc35e8ce1221e06641d18c6902f2056c4ad8397073233d41fa8cfb078e25721d1cc7d207a32a4071807b0102034c84c814b0e361c6438e87eb0ffa1f7c36e86ff0e96005c057820705e60fdc1d183b919f142660ac81888eeb1fac3ba42eb80da01c402e8cd105d61cdc652807b222e4344888909901b202bc0c486fd053205640b887fb1976318c378808d0422086c140825b1999445e12c824b19be191466750d1a1a2333a3c0c7630f0144460be8181222108b6040822d0415426685a864519bd0bae63c8131191e40f4652817d00f604dc66d806d00e201d402e86bf0d7a445c631817902b6447c1cb839919a60fd466c83c721320bac4ae511f92b60b844b65099872e0e546698cd5078e0fec84c511da12e02ba88bcc790262323c81e8ca502fa01ec09b8cdb222e01c403a805d223a333c0fa8cbb00a2092c069903d194a05f403d911f046233341688189032205642bd856b0296336466e871907fa1ff4890c6ff015d447e0698081207a32940be807b01460eec88f8190a0ab0b4405790550295447e2aa857b0ad6336466e83fd223302bc88c842aa23b034c3368191054215542bd856b221a336466e824507fa446e0578431223312ec37e511781c60384888cca5207a323a887c2d119c1442e0429100a1e7442417850e7810a08ac10650bda1761bd2818c2d104011d0e033903082a7439c87290e9221e054c86e903d010619b433086bd205e418c01282c503a2440411f826904ba079c2f981f70e861dbc3fc874117460b845a647418cee43ca0a9d0e92216443c874903d0106439c872866d217a43740e7874102a6059c14e82c7174629ec87887670fe61cfc8885115826e04d463a50f185b209b417847418cee443c874903d21ce439487987f50fca1d0487891118cda198403a911103ee0744162511398fa04c4649511184da17ec5ad510f836a43a4885c0830cda054c0b382a0a20b1af4121824121df)) (q (ReplayFast.packedGroup 6 0x34c4202807b02fa017412c80af0dfe1ff43a38cdd044233bc30282d10332081a110c14919ba008c698840500f605f402e8259015e140c28490591a0207cc0428259015e1c043f587350dfa1fec3ac8c3704f642941778211041a064c0d2904303ae33242e285bf054e08847e05059810a1bfc3fe86db0dfa1fec378814900f6017412d822d0416083c6388211032600ec1cfd095011a0e7c7ecc143002d052601181491fb241648b35145842e451282cc17f00f6460c12e91812306097482c5183a30609448c290598d9a41628a1d143076d4166660825100ba02bc38087eb0ef61bf43fd87910de23ff468f8d0320b2021c8ae8d2d042e10348a2d14521294616366915b1982017405787010fd61dec37e87fb0f223ff468f90591a5945fe01f8076a2cf05240119167010e03041dc830105e609147fe8cc102fe01ec02e917f015e460e06380cf0d9a45728bfc6cd0e021fac3bd8cc100ba347c68a83790a8e0d4a8adc08722b5459e01181491fb205fc03d82d10d9a459a8bac30101aa0fd28b3d167018e033c8ae516799be06641288ffd010e330402e80af0dfa1bfc38087fb0ffa1fac37387910e8e1dec10091671a0645e410b830118e60f741db51679ffa347c0438cc120b234b48adc40d01ba44b68ba83b8a0b301741be80870a8e14f41a9842b05e60eec1db4fd98292021c0118cc102fe01ec02e86bd1fb2030412283b507720eec01a802105e60c048b3910b04ba44b46728ce120b201041bc80cd22b602bc04486fd047e1fec378877101220c8465e859d039d459e0a48fd9018209148b3825b22fe460606680cf0a0a412467d517f804605247fe808707720c04660817f00f6017405786fd0ff61b9c366917980ba337c68f8d031a2a07cc020837900ed459e0118c7e9fb3052401191171fb2442c63f5117810e031406680c7019e456c10780270186103467d822d18dd3f66011911f029233040bf807b00ba02bc37e87fb0de21b347ec5095807602427ecc08700f633c4105820f042200d40d283b719960eec7ec803f012231ca3a4c485025d0526011850702831b34693402380f6017401181490282021c7fe8419076a45c41dc8d1d077633bc17983011a2601041bc90951a56412463880c7087e091412f82651a02337410b819903e6080403b90bb0e9110fe0438419087d425603d805d019e0fec10a824504be09946808cdd03e605f48b2421587f6033c31d85bd085a3f5c8a841418c86052469285030a1230dc011807b00ba34ac06783f90282091412f826504c6340466e8cef03e606640be80af0dfe1c043fe87eb0e8e1cd48528207207e086410a8607222d05060a48d251a560fe484a814119de05f40a491671a49434e1fc805d05f2434a8b3c63b0b7a0fe4067807b00ba094405786ff0e021ff43f587190e8e1dec1d291510bb234728a8c05d21a70df41aa4141829234ac067802300f6017435e80852202082c1078cdd0422009c0d280c3199209fc0f88d010486092485280930282249a84ac1491a4a34ac0a4841d1a3a0df405b80bb07f2033c011807b00ba05f46348cef04a202bc37e86ff0ff61ff43c88747085a0eec1d083bd078208146898c7104224252634c05d2202083c66e81a504aa459c66441498c860522282c0cd018e31a2280c2151f8105260a4826504be091406080b90a021414283817f004601ec02e90d322a23ff41da83b907760bcc180917919b233ec68c8d0f03e60334203804106f245968b280aea2f305fc03d805d019e0ff482c80af1a1a1bf41c191738ff61e44216516d833245ae0f99042a2a301746198d2119f2335c06783fd033207cc05790430dfa1bfc38087fb0ffa1fac3ac87470e6a09dc10381d70c3208542c59116a1a7052413180bd0a0e05fc86941498c86052221fc3b9005210fa89ac085041e009c8b941498d7e1af40a48087083245b41da4149829209448bc850702fe008c03d805d22a2348407380cf07fa02bc37e86ff0e021fec3fe87eb0f221c643a3877b0e6a052c89a863b0b7a460468b85e919ae0aac0cc81dea26b34841fe80cf017602fc05b841d1a2e0df4679916b04010526283817f00f6052489a8087083200a41dc51798a0e008c35e806522f2104c3249173087e33a467c80db01860204636823f042e212221fc087087e0ed28b9c6bd010a082c10780c3034a45ca8bcc06500461afc35e913504a245e4283817f00f6017469080cf07fa02bc37e87010ff61fac3c8877b22fe18ec2de91810bb2345a8c0c3fd019e01741be84310a760d628bfc07b0a0e3484067817f00ba0ff405787010fd61dec37f87fd0e8e1c6437e87fb0f22019405d80b7083a345c1be8cf3040245ac0a580df002645f61a9916f890a04aa679c05d032600540cc835519e6335a8b5c1590d7e1af4108916b013e029402983eaa2d734841fe8c6d011614f421551358a0e05fc03d814922e2434e8b590ca8293348467483fd010a44041079169032606948b74023828e052489a8023017a434a011c2d121a633bc0138023041d45ee88e808ca2eb00a4061516d87720c041fa802922ed44d628382d122da009c0118029017a02fc1079134a1a701ec35e82d119de02148808263041645c41078cdd1a4a064c0d28255199207c401f90d31a56104c8ba50d380ba033c1fc9043015e16f437f863b0ffa) (ReplayFast.packedGroup 6 0x420c30c858b0c1217243e7880310221b3a676c39f04a201ec0be805d015e1c043f5877b0dfe1ff43a387190dfa1fec3c882d103fa008c1d28ced0eb6334c2a9854f04ce12141a9837f0c8615ac694502b873e094403d817d00ba02bc37e87fb0f22008c815825d20a6349c20f86430a9e34842aa9122a0a7019c1cf825100f605f402e80af0e021fac3bd86ff0ffa1d1c38c86fd0ff61e441688023074a334c1be90d3087e0d4c2de83bb07420f04242913f113608142a98211016e107c0518c72a05740ac3228d26a0570e7c128807b02fa017405787010fd61dec37f87fd0e8e1c6437e87fb0f220b4401183a519da1d6c66985530a9e097c2428d2d06a6159c685c37f1a5d33b602e837d087e0d4c1d08485040e154c0cc841f19bd334e02e875b0aa6153c242835306b60dfc2de863b186f34b42b38d2e8eb7104420f8d2c887f01741be83531a1610aa1cfc17d004601ec1cf839d010e3ff420b83b507720eec01a8301087e1d248809171041e083412d8211186e40cc66a8cf71a1a0ffc0f98041215a1d6c88d4c379ffa10241fd8d1522ba45e402090bd01211d261ce90cb07f63f3c675443f882e154c242808707720c041798029006a3ff402e843f220245c4107911f04b602bc37e87010ff61fac373877b22f21d248c68cd48e9301741a9835b06f2171c669443f882e153c2aa808707720c0417983b507760e7402e90cb19ca1d241bc87770ef61fec3f587910e0210ac0578ceb048a10fc67a439f804642341cf83ff080a3f3c690439fa11a09640be802300f6017405786fd0e021fec3f587910ef60e7c8858ce90e5a339c83d841b1922154c24c813519d91cb688582f90e5a1d2602e85530a9e12141a9837f06fa30da396c2f9221601742088ceb06fa0d4c24290530a990e7e846825902fa008c8c1839f0e92008c0be807b0e5a336e66a907b0836323c2a98499026a336a396c08504b2017405786fd0ff61d6439680bd0182154c8c6907b0932463c0f9902b22320832815c7010fd61cd437e87fb0dce017401a8193034a07640eb85bd055640ac646837322fd463e67f81351925463604287010fd61cd437e87fb0eb2096402e8cf703e6446c108820d0062064c0eb82a5055604a464b511b84b209da396c0850d7a082c1078211004e064c0d282430e5a106c8bb472d8dfa1fec3968cf7198607cc88d4749810a096403d817d00ba02bc38087eb0e6a1dec1a4918d19ae42a467c81f303b207740c98015054a0aac107835b193202f43a4518d80f6017405787010fd61dec17c8c61199e32ec06085530a9e12141a9837f06fa462e66d856719b132ee04286fd0ff61cb4105820f0422064c0d28cbb007e07d40de4c6185f2021402e80af0e021fac3bd85c721a60d6c2428553018210441078cfb032645aa1cfc08500f60174057802304b618cc116820b041e0844013819318c246241cf8d16a313106c7ecc0d901850e7e37f87fd0db61bf43fd86f100f601746618c6b007e0e7a630c07b00ba02bc37f87fd0db61bf43fd86f118c200fc8c38cd718c60be47ec518780ba171c0f8904298c31bfc3fe86db0dfa1fec378807b00ba331463082f900763f667ec808ca307096403d817d00ba02bc38087eb0ef633a4666918719ce41ec20d91831921461e02e82f90b8e0d6c869848519d610442a9508d80463324693908d07f246167e78d2ca11b33c4042910119be447c0be807b00ba02bc37e87010ff61fac373877b1a0e340c0f9908d1a3e41ec20d8ca12307154c07382ab090a41c2846c2f9211a0dfc1be8d2f1a5a460620885670a9d4236042805d06a601dc242803b007e154c6398ccb01824232683c7010fd61cd467880852202337c88f805d1a0e096c0f88195041e075c0138031054a0aac0948ca09993107c664916984ca338a664c41f0aa6191488b8cc922be41ec24c905922cf33b409a8c90a2bf451468b83f90c8634628a2c40107f644f63218d20a22f092c12a8cce9993191420f817d00f6017405787010fd61dec39a8cc9222e339c68982631a11445e20f8553090a05f403d907b20b233341108c90a0b3098c2ec863a9a27017466a8ce719ee0214131820f03e6064c0ec4cc9883e154c242854f00ba171417c835b06a616f41bf837d0c76098c61bcceb0ace33b22e2c64322d108860738149855641c2011c023029208842e28893986e01ec0be82d1112530de06380cf22bd224e69882531ffa3474204808700ba02bc37e87fb0de2224c68090cf1a564124206914518e1224e7fe8c371a623474204825300ba02bc37e87fb0e021fac3bd87351126019c37f87fd0e8e1e4412e915b1a5633248a885bd03ce064c31782069993021c17983b7077610b2449cd3104a63474204805d0cd2198466e85ed0332171c0ef889306b20a941558485025e327a2e2c023029234c41108ffd1a3a1024043807b19de440466e82570b8e33240be85c4999305246778221019a445c12d8d008b8b021c8808cdd186e3ff468e85c50dbe07cc6804c379ffa34741bc837d1a263f2c69545c59ffa3474043825b18d2456c1be8d2a8443052411080cd1a02033c32a8d2a8b7f17b4177c5c7169108b612d822c844305246928023029234c4202807b00ba05f412c80af0dfe1ff438c87470f0e08848858cef0c0a0b4489e82070022052a110c0230292))) (q (q (ReplayFast.packedGroup 6 0x1ec009814d211b056406c8188a0a7096c829505d80ba02bc37e87fb0dce01dc0029042a0a70214105827f84fe030a815c0d903153f763668d2519de0e9c11683c118e134a637f87fd0e8e1c640be807b2066341c1d28d289f8733743668cde9a531bfc3fe87870e3205f41fb80b70176008c03d90331a0e0e9c16883bb077a0f040a78d1518e6056402980a09a47339c116820b18d608440484d0d84aa02dc05d807b07760ef41e08d0d18d608b40298ce720ba028a661c17d00f6017400383a500ee339c0f88633198532366468645223e0df41fd802300f604fc02e817d015e1bfc38087fd0fd61c643bd8d11090a03646918087077200a401980c304b604ac87f4d238e021fac3bd86ff0ffa1e1c1a483fb004601ec69191511a5242a42e383a718c70eb41e08ccd045a318a694c3fb0046348c37f87fd0f0e0df403d8d311a4e341c24383a705a234bc1de8b03072e3452691c2f922a534461a4835306b20bcc17c83a32152349a646c37d07f60d24211807b00ba05f4322911f084202bc37e87fb0f2234442428c8d017e02ec0958d0f006615548a14c8d80f605f402e80af0dfe1ff438c80c10176008c09f90ff22c231a4319820f091e32340c99187191d344638087eb0ef61bfc3fe87190dfa1fec3c8817d016e02ec1be83fb004601ec02e835305e6004c1db814d0776056421585550315343e05b8190986f017437f87010ffa1fac38c877b06a617160be802300f6004c17c815105a21712584cfcf0b7f1aec35e8658873f10241a48553090a153c02e839f05e60be41d190a90b860d621d1c08707710e7e2048553090a153c02e835306b60dfc2e3918a82870e8c3bb40238046050c06280cd018e033c3e785bf05a230dc040839f086633b48568fcf161133ce1558605151d2c2629c866d0cc2348485086c919b20b141558645151e181469644338822106c68c439f8046050c06380cf186e020406687cf0b7e0b4406286690cc20d24219854f19da19141cf915d0bda41241da8cd907ba15ac2e38c3307362c22676c06704ba030a219c023082e10ca61bcfcf18dd0e7e3228fcf1a4234b4302839e8f9f3f3c67d45bf9f9e140e637822d19d510ce0a180cf018e033401184110eb6348467d8c6f045a33ac168860500e227820cfc7190e8e1e1c0cf439f869219a433085bf19b1050e0118503073a3ff420b8143073e10cc61286eb87fe45a48194433810e008c20b83b906023ff4686854f0aaa0ed41dd8cd50f9e191467b8c2503e6010402e838300ee1bac3f5879508651f3e0438417076a3ff41ce903307fe10f468c439f8286008c2818417073e10241fd87cf22d21cc6043841707720c0417980330052153c1da8645087a1cc2619c37f06f23442398c25100f6017466c8cfb1a1e06640f9804106f201dc37387fb0dae1cc400b903f01ce0a940948c9a8f9f461401141438046140c20b854f0aaa154c242808707720c0417983b507763ff41cf825102fa01ec02e80af0dfa1c043fd87eb0de21e443bd87cf1a1a01040a18cdb169233dc61590ad042e0242615c38308552d2604383b9060200a41da86bd04ba456c06180d51fb5050e28180870046105c1dc83011ffa153c1da83bb05e6154c242839f04a201ec0be805d015e1bf43fd87910e021fac3bd87cf1a1a010437f87fd0db61bc42aa81990442005c64b8143093a432468d838708551f3e02e843f06a60dfc1bc8d110ace343a281c0230a060fdc2a987cf1856345c83d8499169232622f4c2650bd130ae01185030f9e0fe41fb85530a72309424c8fcf0d9204d46944c259f9e34623e7c34908020fec89e90928a070e7c128817d004601ec02e80af0dfe1ff438c87470f0e140c3e7819f1a2e41ec20d8c990aa612645a4c1351a451f3e281839f04a2008c2848553090a17248b48cdb0f9e088468b907b1931172628485531a3e172424c81351a5d1f3e01185090a9e15542a98485073e094403d817d00ba02bc37f87fd0e8e1bf43fd879105a214e466d8199040e0e8411085c91fba190c364d0a11935180602e85bd208607cc89245c99a3e41ec650422182fa01ec11045098836107c68f4503873e094403d817d00ba02bc38087eb0ef61bfc3fe87870e8e1c6416880230a7217240cf8c330a06154c2a784850b8614241a945c386fe0df469185671a4114263a3871900f6004c00a82fb0296081c100851d05ba18047e14503873e094403d817d00ba02bc37f87fd0e321d1c3c385c9033e170c033862d0e021fac3bd82d1004603042088d2106fa33cc1008211219e068605b80c10501067e168825102fa01ec2848503074a18141d48207113608141dd861f0022065c0d0819f04221b240a5815905ba022c7e08c251852014405345c38b9218b41a4839f04a201ec0be805d015e1c043f587350dfe1ff43c387470e320b4433486610bda170c66b90a90332077c1718af68b8718b433083490cd217b4168825102fa01ec2848503074a18141d482071692081430f8011033206840cf85c3029630ac89845c9804617243e78d271023107c8b447cf873e094403d817d00ba02bc38087eb0ef61bfc3fe87470e32008c1d29053018209942a9854f090a0d4c1bf837d186d1726815839f04a201ec0be805d015e1c043f587350dfe1ff43a382d1004614e46768cd719f206640f982070402) (ReplayFast.packedGroup 6 0x1b34681443f82fa107c06080bb06fa0504011807b087e337468081f318d233bc2e4c2d113b510fe20c82eb86fa050403d805d222e057605786fd0ff61e4461b8430828309a40ae8067221609740a083f705d610fc8a591631982008c69182d1184a22348c4443f85d60fdc12e83490802101c219915b0c92424a219cd2b1a422d242a742eb87ee0fec1ff83f9211a40cc2a785e91692345a0a0c17d02820bac0ae825d2216019c1348023075a458c2e4843f18fd0eb621983ad0e3a1cb63668d228e3b0eb4696840f1a3d170e675840f19cd0eb6209841d1a310506175815d04ba442c011807b00ba05043228cf5015e1bfc38087fd0fd61e1c3bd871d1a16224c2a78b490e5a170c17c83ad19a51c7603d805d02ba442c12e82eb0282191467a80af00ce008c683843f85a2223436680c301ba34b20a0c2eb02ba442c03d805d028210fc67a80af0dfe1ff43c382eb087e0574885802300f634444498411082e1d6c1d68d20887f107c2098d2a82830bac0ae910b0046017438e8cf500f6017405786ff0ffa1e1c3a38719016e0bac0ae825d00ce008c68382d1166e45040a8814f0d9a1b2c68a8013002203b40758c391a5a3f2c100814105ba1864303843f074d1c7603d84190826348461a8ceb05f2094416880af166e1bfc30186070d961ff438c87470f0e0544655814e85d705f4175815d1a361c748b485c984ba442c03380231a46154c2a785c9169234a41688b37111a18148c48d169a53339c256849922cd348e68e8cef1a623ff416891111a49346e175815d221601ec02e837d0e3a191467a80af1a171c043f5877b0dfe1ff43c3871902ba442c011807b00ba224c2a9854f090a2d241a9872d0026455a449c02300f634c46778893075a349238ec64505d6057412e910b00ce008c09f80d901862234366871c875b0be41d642eb82fa0574885864519ea01ec02e80af05d6008c69486cd1a160b4459b86050c5e2cd42f08d1d082e345a685ccef0836339a175c17d02ba442c3228cf500f6017405786ff0ffa1d1c38c8d0b016e09740118d1105a2054400882ea9a23442c67784170e5b1c043f5877b0dfa1fec3c8910b0e5a33a2685c64500f6017405786ff0ffa1c6421183490a7210841be80b70176057412e80670046341c16891411606053c0a886cd1a2a056406f80e3060232241db8057065a045a683c6cd1a0d32ae1d38529002203b40759131040130de29f8c368b8b1c043f5877b0dfe1ff438c85c522a1323665580ae95b3093c81f443f8a523f020aec43f004619b4330815d191a19146858c251ffa41ec162914d0b9242d4155863115b1342e1fb854f004604fc1a48409212634b404383b522b63f2c2b3843904b630cc38e8b02991b19146608d3108121014895914e82bb05f421f807b00ba05746468645223e02bc38087eb0ef6342c1cf8cdb02ba10fc646817d00f60174322911f015e1c043f5877b1a160e7c2a984850a7208847e786c89a17154c242854f00ba34b42e485671a163442646c0230cd21984208841b083e1d6c2198cd90bda171c5c6cb35122b0b845c6415d8c8a3f0c0be807b00ba10fc6468645223e02bc011815d06923ff448a8d1b05a2341459b4d1b80d21b346958cef01ba331248ac17d00f6017405786ff0ffa1e1c3a38719004634b4683903301ba0b440cc83a5074e22340a782010776022c0ac8211014a31ca0aed11f004619a433085ed229e05742e38915166a0b44366905319dd057637f87fd0e8e1c640be802300f634c461c8d0705a2066459b814f02a2080459a86cb01c603b4075821105ba18642e08fc11912057481b8c72991b10fc322911f191a453c2078d0d9a561b346964c8d8cd219841a485ed1f8605f403d805d015e1c043f58735018202ec0118c8d0b8e2cd416882e90d9a33bc84281de991b05f403d805d015e1bfc3fe87870e8e1c640118d31187234b4683840d02820b440cc83a5166e053c0a8820118d70e9c30186070d9614a407680eb2261318e3fe8786887f10fc1fd83ff07f21914819443f82fa3234011807b00ba10fc2a984850c8a447c05786ff0e021ff43f587190e8e1e1c3bd8c6318d6172466d80691ffa41ec110915520a6460a662c08504b6030a635c553090a191403d817d00ba02bc38087eb0ef6318c37f87fd0f0e1d1c38c86fd0ff61e44373854f0aaa335468f8221192e127468d838708560eec6358d171987021c1da4c6b804601ec66183c1075a31ac1168ce698c701741be8d10887f05f4646802300f6017420d841f082e447c05786fd0dfe1c043fd87fd0fd61e443c3877b198a335466b8cdf05f2318c21f4cc580f605f402e80af0dfe1ff43c387470dfa1fec37884170836030405d8023198a0df42848d171a1a0eac1d38605000e348a662c07b02fa017405786ff0ffa1e1c3a387190dfa1fec3738661083e19a420d85ed082e02fc0118cc51a2e343466183a6998b01ec0be805d015e1c043f5877b0dfe1ff438c8023198a0b440a88b3501be004c07385c706a645bc6504cc580f605f402e80af0e021fac3bd8d072306171c31986df21a607c46624c8d991a3f74846c3fd07f241da7eecc8d0c8a447c8a7807b02fa017405786ff0ffa1c640be802300f643247ee82d1211a053a7eecffd0dfe1ff43c3802300f63f7468350c98dfe1ff438c817d0046)) (q (ReplayFast.packedGroup 6 0xe7e64a90348433000c10c8cc104ea410420484051f9e41da13ac003198201b46968d2b081210146128ffd1a41086600181410432432c1ce8403199233ba10cc407228a1d24677414187ee45c482c915e81db33ec6708263226903ae7fe85ec800703ac0368141004601ec02e817d0006442c12580af0dfe1ff438c87470f0e03b410c8275075a092c0be807b05a22cdc4468151029e16fc00880e301ce05641008211042e084c856839f22aa1b343028d2320f6345a13ac21901da05f403d805d01d60504001910b049602bc38087eb0ef61bfc3fe87870e8e1c6401182d1166e22340a8814f0026004407181590402084410b82130b7e09d41cf86cd0c5e224c1ad83bf890a154a1cfcc8918e6332c02a85c484eb008c168888d00f602dc208840d112644dc366809f19120154665421981da01b4001910b004633c410c83ad04ea154c396427599e2008c694872c8433000c885806d19d603b4678817d00f60174075824b015e1bfc3fe87871f9e1b3444940ed80da05f403d805d01d6000c12580af0dfe1ff43a3871901da01b4011807b05a222340a8814f0022038c0ac82010422085c1098643190a31bc663916900aa02dc04f40ed84ca442c675841319c5000e0be80eb00f601741df911f015e1bf437f87010ff61ff43f587590e321d1c39a839f0006008c03681fd075a447c0be807b05a22cdc0a880110402085c85680ed02bb42dc66f40ed82fa01ec01182d102a2037c444805d03e640fc84182a5043204a48ac4003873e0efc0018cdf19b60572001c39f02fa01ec02e83bf223e02bc37e87fb0eb203ac0a0802303e616fc2e4808501da09d405e80c10b7a000c10cc62f166e0b8413d400381d607cc03d805d015e1bf43fd86e72066347c001838b00ee34541b9838506de086469745c9873e0efc0118cf121960e748c1872c84eb021405786fd0ff61d646469043054a064c64a820d042209d2076c08501da03aa1cfc17d00f601741df911f015e1bfc3fe87470e321bf43fd86e701d605041a485bf073e0b4433086690bda0504011807b166e22340a8814f166a004407181590c5e080464491790422085c02b8c730b8b035c04f45a38326083410890a4873f01b41df817d00f6017488f80af0e021fac3bd80eb0b46337c66685c5073e05722e2c0c11975168e01183bf0cc219a41a485ed02fa01ec02e911f015e1c043f587350dfa1fec3ac80eb03e6168c04290a504f6084464a820d054a064c0eb45a3869233c486285c705d22cd2076c20f01da082a280c05d015e1c043f587350dfa1fec3ac81f321c10efe280864301d601b401183bf19b1140632180eb00da33646758255010a098c107820b02fa03b60c9821101d903ae036814119f614042d18cf7081e03ac68145a3828205f403d805d0a02340c12c80af0e021fac3bd86ff0ffa1e1c0368cfb0b46442c67085c516920dfc449918119fd168e6818cfb05d610441cf4501828201b43218cfa80db0504011866d0cc201b41fb83fb07fe0fe484690330dd641e42d18ffd20f6335c2808cc88b470ffc1fd83f9206642340118cd51a2e07cc8b885c90e9114061628c9905a20aac54343bf83e61722036c42302821aec35e806d0cb1086624284a104423282001c07b00ba02bc37f87fd0f0e1c640118039000e000c002803b074e05340768c730776056410880a682bb1b3466e40ed80f6017405787010fd61cd401181f32076075c1528c9481d744bc2a984ad0932463a036c15d004601ec02e85e900da442c8b4824b083e106420e817d1862345c68e8ce7015e0b4437f8b370ffa180c30386cb0e321d1c3c383a502a20e9c00880ed01d60efc280820080db05f40ae85e90c5a0504011807b00ba092c05786fd0dfe1fec3fe86e70e321d1c61682d1166e01b40a88383002203b407582010432084c61a8b350b161a1c2e587c70f92203c40187bb0fd2168c32f8b33185216dc6174c358bb2180466a4c2d828201ec02e815d0bd2092c05787010fd61cd46168c3719ce30d403485d906e60e0c1b582ff19c930de13190590c7616f46894c2d804601ec02e80bb018210740be8cd504aa07cc05786fd0e021fec3f587590e6a429413d8211192a082c152903f19cd17a63168141004601ec02e8cf7185a05f47fe841d20b233e42f48ce1221e333c88b8199166e18040578607166a1bfc34387fd0b961c643e48151100603b4075906e82bb108c0a086bb0d7a057432c42eba25e340a0aec15d22d205f41be807b00ba0bac12880af0dfa1bfc3fd87fd0dce1c64168806d804601ec02e8b0302a2000c03b85fd00da2ce22e2c07b00ba050412880af0e021fac3bd86ff0ffa1c640fe8023221e22240a880df0026039c1a9916f19250bae0a0911705d605741be807b00ba02bc61a917104c634242e24c3580f6017405787010fd61cd437f87fd0e321bf43fd87590dce008c66681f300ee000c002815103ae0b7c13d42eb828233848b88cc905d634020aec42302821aec35e865902fa057221fcd01091e324a0aec419083e10fc05b80c1017e02ec1be802300f601740ae8251015e1bf437f85c50ff61ff42de87910e3244fc218842d077630d469283c105a231c40a78159014130d61be8c3682bb106420f843f22160df40a0807b00ba33bc670824b02b910fe21181410d761af421f86589693) (q (ReplayFast.packedGroup 6 0x18c436446d98cc219ac8864631833201f43008403193e04c464345018c7617643754153a22e000c6588caf194a054c2a984ad0932322c09a8cb482a7000c6579059194e01fc65480cd043232dc83a8500828703b48b480ed0692050c81e860703261414041815701e219b433082c502a6098c10a86c88c0f000c330866b0432180e2a986070a9d14168318504842b0be4200807f222e020c0ab80f1207a017405786ff0e021ff43f586db0e6a436410a82ad991e04c463c42158106055c07880df207a01740cc8017007a31f463a81f3055640fa0a9c08302ae00940189051207a18ec061820f0b7a03143218153030e153a0a9d1170692000c330866b043212f40a98cf919ae326469281f3091e0aac4e5415380ba01fc200802319d633648b68cfa828703b40018cb122d20be42008193000632a406681530a9e050c2b58cb48287153c2aa8553090a000c02e837f06a6050c7e78cb282a7000c65281f302a6098c6538199080201fc12580cd00ba086405786fd0e021fec3f587590e6a441c13d415385f2000c0a9863b0bea190c659837d042a0e844fb40ed832602ec20e82ad207a055c07886eb0326030405d82ad02ae00c405f80ed0b87176c0f3450384a2092c67040ed8176064c156815701e240f420980ed086710cc64d40ed8326445c2098503018202ec15681570062083c81e80f118f601f43368661058a03b41cf42ad8006107c10c84130a0610741fb80b700ba32a46588cb3195e092c03f837d015e1bf43fd879108620a9e2aa81908327191435f86bd03260a9c885825d0b7e180c13a8423010e0ed41dc917519d90a9e0c98003054e0ab40438ffd077232bc0198156855b0a9c32281930006054c1568083207a055c2df80f104b61b643188ce9089b020c0ab80f1207a000c0a9860518f51086041815701e240f436c42ad800632bc65c827500d2021412d918921d50a9e322911f0326000c02e84210aa612142e1839d010e0ed41dc83bb006a00cc1798301205e32b465c8ca5214601041bc840906b61ddc3bc877f0ff61ff43d787710db61ce4190831f21de000c0a986150b0e309c02e9069194e066484190c7002e07c415682a7089a412a2e1c1930842154c242854f0692191488f86610cd6170c81e86078ad612e22e1c3492126000c02e8cb9194a32c413a85c705f218cc1ad8ca30efe06540f887af0e720762210c6450326000c2108087077200cc81790ec884319141a4911f0326000c0a990930b9216fc12d914900fa3414041815701be40f400182191942458466f82ab20e2031c3034275800644ea0c9c6450006054c06082750bd208640c9910b19ea108438e85c30c0a1cb468b840f1a41108606080bf0c8a442c301903d0176055c01880df0bd20fdc1a490fd054a10848ad85031a56326c675848f0e9301f483844218caa1082301c00302a632cc65c915b21ad064e00182750bd2030405d86450326180c81e8157006203c410786cb0e5b3ff48ad8d188c0732cc2078cae8bd3030405d800302a610443ad8417196634840ab86050062083c67541938c8a09d4060819322b634320c9c0030432191488f80c10176064c81e8157006203c4284c20f0d95064e1fb80c10176000c0a98cb9194a32c486b807f0c6608b41078ca318be064c063918684eb030405f80bb0c8a000c2f48275043214248858cf50c0640f40ab803101e2079c39684230bc21082398c6cd20ed142600185e904ea0864322911f0e6109d606080bf0176000c0a985092312105c13a86051a2d1cc606080bb0c0640f40ab803101e2083c365872d9ffa1bae64b813119011b2e001815318f61b64318c6050d91180e06783f7018202ec001815300ba32bc65c8ffd21ae32c4319822d041601fc6518c5f042202bc01f83c1212e02422f4c0c1017e02ec322800302a617a481e8157006203c41078cf502ba079c2de8631082e180c36546318c8a18c42f4415d818202ec0ab8031041e03c481e800302a618c420b815d0c0706046508c990c0a32420aeccf50006054c365860302ba171c36ccca102623222365c0cf07ee008c364cc990262320a318c349018202ec0ab8031041e33d4019837d019e108c1fb800300ba086421083b70776452403e806c8c0f418c639460399e2171c66645e98006054c65c85e92216180a2f4c003197209641be80cf07ee054c65285c70bd2180e86b841721d517a6001805d0c6608b46518c5f03e21b622e4c00321d9171612a8ccc8b7f020c0ab80251fb1140e00180c7019e31bc8318cb2886704c464240ed8006107c10c841907ee02ec0768cb11a4a335c81e81571932037c1559128875b0d4c175d05b0dcd09d60018caf19ce41f40ab40ed8006054c1d080ec843306040c28c9f207a32da076c07f06fa0174036c0af22e61bf2011c05d00fe41ac869400380060334067806d00461f3c17540238046000c06680c7019e01b432a86690cc233ec696850305a21b3459b8d2b0c0a18bc6908b351ffa105c21985ec80db086420986490006033401180cf00da03b210cc003019e031c066802319f6140c036c2d113b601c4001c003004608640368cc104ea0b4459b8631208101b6321821900060fdc03680230cda19848b482d119b20eb468c8ffd1a42100c36490a105560b1454343ad80060fdc8b4806d0802101c69087311a55) (ReplayFast.packedGroup 6 0x41b40c943b984ca081603385c2833f03b4885864519ea10fc168825d02fa442c83480670006314c62d8405032618147e78b371136067c8c487fd189e1bfc3ed82f90772000c62a80cb1876316c302889b080a036412e80670d7e19ac1408211040a18d43a685bd0f5e079c3c4801f006a0ea41dd8427077a02845858c4d02e217ec1cb847d068910fe0768433a216054a210c1a3039d0ee684980af00c6225c3028d1e846b0d8c25c422da156081a076c0ed02b9050e131863a82830b8411640ed828603b458481408403000c62d41938006064a0a0c23501db1af40a180ed010a098c105820f034a090c0698027222e05f403d81410186104c20e9089076a098c042820f034a082c1088003188a419c85f90a481db000c62981430402054c1da82d11f9e050c88b817d00f6000c6228fd318b2018420180ed0ffa1bfc39980af073e2bc41528273207d0ed60018c48875b1c0c0574201828608021d2c3f92165080688b817d00f6000c6228c55188e312403080d107f20b440cc80af0dfe1ff438c87470402084410b82131876310c0408051206e034c61e809f01c605640a5422d951e2a1c1d08a808287050c0aec0031881050e03d86450286021412d820f004e082c108822d0c6605f41d283ad0006057462943ad81ba103c061415d8006316c2028c4500c205721d2c143010a096c10780270c6608b410582110c8a01ec0be90932112000c629815d046a0bbe06e82758822030a11ac00318b6064e3668c5882bb000c6228c55188630ec12a80450782032c0a7d11d0121050e0a1864502fa05720a1c14f0c8a05740a982350cda1984162814305a2064c66b8c991a4e01840cc80e705562a3c366862f1a4a077c20d85530e7212143d787110249064e3368661058a0b440c942358cc2191433485ed02a60574336814f058a0b4411a8cd71932349c85482ab151908d60a9864502ba0b443368661029e0b140c94215928e0b8c4ac41938006311461f8cf318b5053e0a98645029e057689c90e8829f000c3348661188a314c62d82d10c0a2cdc7e9907b0bda0bbc62740ed8f0e1d1c38c850700063114611819905a20e9410380ed02a231ac0a741538006311a0a1c2510b8903b610080110332054466b850719b9000e0c9800300ba03b40438ffd0286019c885850302ba054c05480ad0432105c2a9854f07460ed4303848505e60c041dd903d093a32bc619856f06a632cc3bb84bb0469054e7fe8087073a000c0a99033195e055c01983b9082e1cc20a9c08700ba08540a981570a0a00cc07883b9076e0fdc20683bb04ea02bc03e8079055b418c63242758dfa1fec3c88433046b0df42164153800601746548c8b20d232e40668409015e1c043f5877b02a60e8c1798301195a0de41a98485091e154c65b42158006017481e8ca920d232e40668409015e1c043f5877b02a60e8c01982f3060232b41bc917c82bb10648b4414381da3ff40c9800300ba050c05480ad0432105c2a983a30c0e12141798301207a12746568ca9195e3294619804103e60eb403b414381da3ff40438003028632bc81e815701e21baa0a1c19301da445c0a18087042a055c01983b902ba103420b8d0c842b445c0a1839d0006017465c8ca9194a428c20480cd03e6054c1d18301195a0de482e86e1001a07620a9c4170b91050e7fe800300ba10648b883a300660c048178cad195232bc652906900820de406681f300ee1b9c3fd86fd015e0fec3218cb281db03b410a80ed0326000c35d86bd02a6064c0768143223e08d4041815701e240f436480ed223e064c0a1823504ea0ab4201840507f2410469642ada1be020c0ab80f10a0a40f488982ad00fe10fa13ac44d084108d60018cb904ea32a46588caf194a01fc20282350302086483d8c8a846b07cc06680850006017405787010fd61cd411a8c8b0556168c0eb4235800641ec875414381da050c10ad10b04ea020c0ab80f1207a1b2a0a1c34901da064c001911f028640f410a82190c0e05742f44215832603b488f81430106055c07880310cc240f41a4866b0a02180c076911f0326050c041903d02ae03c415680ed0326447c0a1903d0a12020c0ab80df0a0a0d248498215046a437c21fc211087d14263358661069212f433485ed00fe349c64c8d252152123c484443f83e60174852423599f208d4649843f00fe41c210ac1430a0a0d24849805d042a45242108cf900fa0664854916a8a03030428441438692424c00186bb0d7a32e413a8cb1194a050c0a9d06d0431050e03f80031952033463090ea81db03b48b4814301da064c0018153010640f40ab80f10a02060410c86070aa6126488a8c9c8a03064c076814302a6020c81e815701e20ab407686310aa612142a781930286054c041903d0a0a055c01280f10a02098c06f8033003a00c488b86bd0c021b640f986eb06d617ec831823f039e32f438ec9c105c226fa36cccf919ee08d4649807f06d641c422083f919f5180607686310aa612140c9814302a6020c81e850502ae03c4280826301be445c02e85bd0db207cc63d908300fa066439c86010f5e1c4438e8c990556049238ec3f91f9e10ca36cc193224918c60c980ed0286054c041903d02ae0094019863119aa176436c4631832603b40a18153010640f42828157004a03c428082630066445c63d86eb0db2))))) (q (q (q (ReplayFast.packedGroup 6 0x32ce19a85ba995b1b543634cab8e521c62645c53d0a1d1ed664587b499531cb43c94ca38222120264fc5950b2600da64ec523191d156e211855a84ff09f413f4c878a32321a64dc1b51933044c1504c97a1f21a6264ac1a50411324e03f807d191132463f887d0991f01ec03c8c8d85b60582645c7f10d3132262c3860e990f112c2884c8580c21dfc8479047212200340ec4c8380fe10143c14c81810245da63fc2ff071a0da263eccc307460c047ed4c7ba14e1de263cc0cf018e033471c42eb86aa0bac03b427581b609d263ac05f091e1e843be812498e71c243784c719c9a171c7234c6f81ee04a2635c0f702a931a631583f298c3073c145829c98bf032c02383c70121316e31f86c698b315e43634c5798ae0ff42038f9298af3e941fd8f9698ab178c2f3867498a7166c33a4c4f810205e2626c5330d8d312e15982b918930c2c1848674988f1e041a94c4580fa094482a422d80fa0944168822c988714b41f54c41a09a076261fc40f06d530f6228847a987741340eb4c3985120a6a61bc38f06d530d62508888986715bc0c84c318dde1cd42184c2f8ca61b1a616c5170db9195e03280c28c9f195c32786c6985714c43634c2985a205f40a54c278c4a0902612c11701e60a6a611c4e708a240a25a4c2f506a52c26242812a95b318d439c873a951f04ac019836893ef1f941a147fb9f161fec7c949cb87ca2042484c5af0ce9225e1e3808e912714c423e488d8d5e0b22444c40f06d12046328880f8c961b1a11cc2390d8d0f9606b817707ca0282405c0350681201e3c187070dce1e0440348098352073a403c077000e0d4a402c48f0249200e24e812e90030bfc1b84505819a091c03e8217007614123ffc077209a1bf23fed0bb00ed1fee17f836a8a031e0c28047f385ea0d523f5c2ff071e0d0a3f4cfef0b4d1f9e2db8342831f14b40c747e5860a0c0c33a47e380a208e41f480a28fc305fc3c147db8c46028a3ecc7190eee156a3e9c0db08891f3e3e5812a8f9b05c428447cb8d2a0af2161c4a106d10aee15d866705851f1e8458354829f01e40a747c180c2410a3dfc06119191ee60348ff48047100401146e180c61b823dbc07d20611ebe0678c2a8443095411047ad80c6431a3d0c40320fd1e5e29a8ffe8f1f14cc800478d87f645423c5c07921291e1e0018fd280ef017403b45a58cf216922d3c6790b4d052e03d814a83af01840eb409180f20242101c07d0405053603d814c82a301ec0a8435780c60d5a1aac06306a9023603c808c875301fc1d4435380c60d4a1adc06306b50d66031835883b701840ed41df80c2077a0ecc06103b1077603081dc824b017c09243a780fe0e9a1d5c07f0755023e03c808e88cf19ec233446b8cf611aa234c67b08d1119633d8464840f01f4103469b8cee1a6a34fc6770d3d118e33d84628b5319e42d4459f8cf2167a2d0c6790b411cfe3f9873e8f0b1fcc3df470390061c0a3a8c8030ea11c964018724802f1fac00b472f8fd61cba3c1c7fb224d1b5e3fd86d68ef71fec3ec476f8ff61e123b6c76f0ed91d5e3b787568e571dbc39547178ede1c5a3bbc7b90f6d1dce3dc87ac8ec71ee43d047618f721e3a394c7b90e511d7e3f287d28eb71f943e547598fca1e323aac7e50f051d363f287c08cbf203c32f4747901e1f3239cc7630fc51cd63b187968e631ebc3f042878ffa0a1a36dc7fd0db51cb63fe87728d73202c35c471990121ae2381c8010d711c063ff86b88dff201c35c46dd900a1ae232fc7e70cbd0a1e3af8286802f1b7400b46db8db6005a36bc6d7002d1bf60308ad88df3019c87e46f38a664052375c68d20491b660429008814f020405340a38102028a0f2c06703c90ece04383b2876f021c1db41ed80ce07b20f4c06703d1079e03381e683d7019c0f5420f810a083a104c0850411082e042820a841b0214106436b80d20daa097c065025d028604080a0813f020404f40a581020292096c065025904ae032812a82ab020c0aa436d80d20db21b7c06906dd0da603483688d970fec846421982fa0862364c003217119261838fec8c67000c62c46318006315a303c00318a9180e0018c4e8c03000c62645e9800631122e4c003188517160018c3e8b87000c61e45bf800630ea2d1c7e50ea91426069818882530194094450584061d343d786f921320232281c62b07d514063c8842e897715d4226c57d0d8d10fe2b5818a874b15ac0c6437180d20dc2176c25500c205f4176903f0e6a1fac3b041578ec61e2a0a0c43b07d503b603c80c9043e011404640af828203b40018c5300fe41440b3815920c640f40018c49187e430461d8c3d0496017c0c0804302ae023437987fd0dfe0e940578c5508063f3c62c41578006084410b90df188d05060a0825d2216019c076903d0106000c83180d920a2055c2df816700620fdc0f382810bb619542f0821119ea313c6298c3f18aa30ec61e806300fe060406580430782053a213c08305dd0506076808302ae00c487780ed207a19b433082c520c6439481e8140873f000c6254141873e000c35f86bd188a314c61f8c4705560e84302814118b619241f8414182822a52076c0ed02b9067e03382b5025103b621f82d1033e03b488580030d7a3124213844d13b62bc41368a23047a0ee60d183b8889b000c4088fd2884f000c35d86bd18b6) (ReplayFast.packedGroup 6 0x1464726449b80d236f42b485630c0602fc2a984e509361b1c14c82951b1e19d42d580692192371c0338d9f0c9a36cc31181ef11962812785d0bf216a3c2a889c2991e2144462bc880ea16b0de41c18003216a443e2b98810a16b01a42b58f9a9e170bec78590be9e3f0d0c19f86271ccd3c4e00188109e17000c1b98029004a0064785847706860cfc08b86270afa3f1a785c0691e160df42b58f869e1715ec2b58f8e9d3307c47854cf18d3233c43f64e9580d2019c79d8f1f1e710bf678983871e210bee17e82fb00d2355485a8e9485fb0bec0348d5505fa3a241c38e8b0ad63a3217ec06905f63a342e182fd106b159440842fda16a0bec0348d5500ce39a432a88351ce50bee17d90b505fa3a5241ac1f310693a5603a883485fb0bec1bf837d05f9357605f855285fb0bf474c857b1d290bf62b7856b1d250bee6ae910f217d06760338d4d04ae09246af86451a9d066e0ce819b0cbd0abe848908f06b6004c17e82fb20e20abc34c865f0fd9443e2b5856f221b356c1bd8d58a16b155485f44b58a9e12d2742c5870c2a168273fc5311ccd39c63378663097139be27e84751021399e01280191f8e045a72ec64d185d046e124805b0e0a411c08d81d69caf16142cf47898a6232ea1eac0bf0166111432a86510c86019c8868e671d0a39c406681f30f120f5473f478980ce399c2e382570812019472b80bf016611141dd90b5017a016c012802700fe0be43c486051cde082410890a50d8e05ec29a81551cb90f561ea8810a21b0f8440850b38ca242ca883cf7322030de47b647e7805200643f350ff8cfe1b3a87ec62b013a0fd227ac46d09e9439e29990e6a1d702fc01490eaa1df00947e38154a1db00a400c86230b660d02875c623076543a68658dbca1c3147c2ae42eb802a001417550318c3a40c286cc3831d81433e03490cf21af0df41c18e7ca19f01a465fcd5506ea354a08dc11f023632fa865c37d07063daa63dcc7b011d432601480190b660d0a855c6290d8d3c7634782c721553bee03480671b3e3bec0fa8f1c9e3f01a4033837b070e367a77ec0671b423bf40fa8f1ea18f07bc0f88db89a97352c0998d609d3f35940998d4e9ca7019c0328e9f1ac604dc7294e9f80ce04d40998d4c9b0b019c0328d85026a3a7a862d0c51202137c46b50c58992133446c50c1869e20ea85fc0b3032142e60ef870f024942de0988ebaa16b02fc059862308891e5e05980bf088a1e5c40850b387c21b1a856c22b05013c0e0f981f11e05335e31481c919ae0a6a855c06700ca0a2416050a984921f02370c6e103b1428e250812aa1430bd41bb8352a12f095c0ec509588561ff63fe8794a1273fc41b5508d883a0daa842c5e11a39420e05b80b50c7541fe1ee907d86020eca83dc24d019242423c4c3a90c6a1cc43c450798a0e054283bc17b01ce049283ac05f03061c12837c45720db0c3c33a4ad9849e077a3a7c181024909be03185c700fe18140cc826f15b20762137c26f0e73080c3a787390c6909be1378fc19f8218d2835c12b058941a603381e7005a030a833c7ef0f7a167a3d3c7a702c1416622890558d2a19d2829c453068141362c3859ea0970c6466543d185ba0f42821c7610f850f4630f808b0dfe1d641e85041851a0434150503f8a2e14f4285503b8c56027411f4f778c3a0b640dc826d04513dc608182a29b8b3dc46e283791eed40ce31785cc9883310403b5031837216a2812c67305393416682855ca02b13b46944c978d06325a804c11705393ffe29a83f091e3187c47848638c2e218a7fac081010a34ae3148d2a9fdb13bc23d4fdd8d8a08fa7e9c081010614cc0898178846b1a4411a4c978982325a7e1c52b09ca32ea7e0c7310e093e962c385a09f2f1b743f8869e91e318644784f8b8742142a726c44b08c9391e22484c308c938e614c81789a63174433a4d2f8c4a08fa696c6ff0e9a167a695c1c904811b9637284649a531a343584cd599aa118a693c677192d349613081ab03cd348e12e8d1c940b28144fd831713e934860d881b30ce9347e03e82470e0934760d181e69a3715ac2a84c3785fe30da68cc40505f2171c1ad4d178b8e0d6268ac255030a42420dec1f1032a06f2689c4a906120dc2688c41d06dd34367de869a990701946414d0b8b0e169a475c05913ed232e68588cb063223aa685c31b062a236a684c3c1077a37d2683cdfd026a379a641c06909691d1606d80d31bf50eae01d83c1011d051e378808c80131014302825301960f0404786f10e8a1dbc1d483ab001200546418147040d34163bb87189a0718940514d0181fa40ba67fc059006d33ee2cb8cf98d2619d2053c5bb0c4e18a40534cf7893233ce20d836e99c310546704237846e03540514cf1901a1b3a677c95f05b62bb2675c5850b4133a629586c699cf14ac23d47278cfe1a720b1c1050892058c393846499cb1c943d948bf8cc21b1a44ac8bf05c22252671c7a90f661572670c30706d5337e31286c699bb1e143e8434799aa11aa19ec33d00420d1a66dc6d10d8d336606b80a299af19c42dd4cd58ec61c62669c6d30d8d333e29e85170ab933363f78740992718546494ccb8f361ef42cf865d08c5144e2a38512999318843634cc783920a82660c695057d32f6228847e8ebf1bfc3af860e9977114423e429f85120a7a65ac7ef0d3d)) (q (ReplayFast.packedGroup 6 0x101c1a5805b004a0064272811705323c3c0f8852f00061b54363816702e219347798e4518f23d5403d821f049242920cec0bf0166443c222411b86e600a400c811b068206fc0ce81d50bde01d4860883083ab0d2c1f086af06e60064014811b067e11dc0df82fb00ca3524247842e833b0bec29c806900ca0d2c1b980290032046c19f846d097a199c23b83410b6e0a8208dc3e106960bec29c837300d2019408d84770d5e13e40ce866b0cc212f20cec37307c20d2c24d811b833a075408d843d1ab1046e1a582fb037e06740ea8901091e060c296840700ce31646a68d4f07c60f747358e751d2201fc17c811a9a9f15ec6fd4d4d880e0eec29689010306316421e8d4d1ce931662e18e5c920314b42e1837300ca316472d41d5833a170c0df837306260bec03281d5091e35241ea8e5a83ab06742e182fb037e101c1b9831300ce019448083d51cb639ac0c18d4f1bf60f9c1ee83e91d220be46178e7500fe046e12481f3019a016c848806f211e046c1ad801103aa41c26a7c5c306e60c4c1ea83bb0076031c6a68e7500ce39ac05e80b300b60a0432282111d2e095c0a74d4d818e00ec0338e6b00b6006401381f30492399c0a78e63042216dc0e74901880e01946ac8d491cb20f4c1f181831aae34cc0338d4d00b6190c32a8d5f1a9e3464847907a833b0bec0df840707c20d2c1b9837d12020cd40ce85551fc9067672c8335033a01946a481830b860eec1b9805b0a02032c69983e71fca15f46644e5980f201fc69983dd1aad24060df837d07c20d2c17d80651a92123c1b9802900320d0c357842f897e42fc272890f027a1c5c3fc869e837f0bec05980691cee240474482a700d2355473980651cb2060c1fe80cf00ce39a41b9805b0052006473e90910e0e1cbc39a81bf06820eec21741bf8b3a16dc730803f03e206540df4e7380ce01a4734824904ae39cc3228e8e9cfb02fc034807900fe37dc83f8e86920301a430183e106960dcc014801908ee0cfc24dc49b0daa240273cc06900ca19bc33184bc9cef0d2c1b990bf0ae601a43018c589203451c356849a87c30e7c1f08811120131668768c589c9715ec3cb4901869601a448084771aa239dc1be8e7892030e7c1a583731c96240473c4e4b9c960dcc1cf834b06fa24046a84e4b873e0d2c1b980691cee24060148019067e126c2be86a909f90f861cf8373069601a4361847312020f8478f8e7692030e7c23986c31e3e35421f0c39f0d8a0dcc0148019069611cc19f86c321de0f641f082fb0a7201a4032837d1d763de4778848f0a0e1f9c14d88ff0ce6199c25e445b88b636f41c28f6a88b70dfc1bb8dba86970d2c1b98029004a006422d852d0a5e14ac19f8901022e392a6a9c6830d3124060128019022e01a44808d55070a39f2480c37f06ee354a22dc45b06960bec29c8c8306e602fc059844507c224048628e4b80d2356c74583791d0524061a586bf0d8a0dcc22d80bf016611143618e7e88b70d2c749845b106b02cc0b9818a88b7009400c852f0a56045a1a5c2fb0a72320c033806508b63e4441a8e93069624042038e4b1b7237746b78da301a209242478817053241d46ca9047032a07bc78ac2ab03ad392e480853919060dcc24390c51906392a480c0690a72320c0328dd31baa35ac2ac84891202392e2c086ab09c6243a1a5c8350a72320c034806506963a5472583871d963d64244910c9c9701a474a80651f323d6c76680cf07fa09240c1829905fa00fc059806900b606240ac81711c9601e410f917a869720d429c8c8300ce0194203837f06fa3d0476a8f630532060c24780cd03e63c5440b806f032a42a41a5811aa21b07cc4184f91817e00a423788109e270dcc8624e9380d23c4c7498e8b070e3a22749c37f06fa3a4a789c069221a3552785c48f106120d60348f0b106a0dfc465c37d1ef520d67ba8565870e3dca22dc6530926281217dc37305f642fc22d883511960df41bc837f1e2644547c885651f193c4e41a88cb217e116c789509b83321f02789c6d51e260dfc1bc837d00060dcc88b8f8c91970bec85f845b106a1b5403480651196426c1c381351d95426e034800306e63e641c1911b1f093e7e127909a919720d485f82fb08b6232c2b28f129c9b09a40f98efa9b53000c36348cb80060dcc0348f9f070a0e1c7c38f9b1b52204241ac45b217e0bec1b980691196393441a91251baa374c1c091231b8d44964658e4d06e644946ee837522463732892c8cb1c9a0dcc1bd83771b96448e36a911ba22a445e87686c69e3f00a400c8f1ea22b00a400c8479216b14b419f4f0b80d236f46e0837b1b7d20d685f82fb08b6232c72688349ccf09240ca821f029e02441a686f521860762726c0bf00d2019433586610972154a465c37300d2378c6eb837b06ee377c6e788cb1b5300a400c83e108f20cfa465c0691bae378c1bd88cb1bbd116e85f845b0ace15cc4654a058c9a1b1a465c633102116ae10b814e893711dc2d5445b9e1642fc17d83730052006422d88cb0c66377c1ba8dcf08ee0cfc24d86d51ccd232e2b590be8b57126c733426f87f616ac6d4824f0c7a43ac3268dd11b9209bc6d845ab817a009c3128208893711dc8644493817e00a4237c3a3015d116e78580691bae0bec0148025093611bc249845a89373c2c03490bf1bae0bec1b9849a8ad3) (q (ReplayFast.packedGroup 6 0xecc6ed8507078a360c280816902a915fe311844c896b1abc1b984fb02060dcc05986af09fa1144240818b8a66062a24dc5190896118a239d0bf06e606f40ea857d21da124c363443f8ace1542217cde106ea37421f3c0670f2e36720dec11b026206f21eacf13017e01a403284b4837b046c099863100e6046c08180b3037a37341ba8ddd032206242bf85770ade120c6418de3091e23cc18a831911ca24143138fc6837b02cc0de819085fb199433982c4837b0dcc0ea90ed0c6232b2024c11b009206f409881331b8106f6024807300ca359c1bf8ebc8093046c03980650092359c1be863f216d012608d8131009206f2110c56b032106f61cf807306e636ec1ba8e4b1b7d012608d81310c7e36fc7b8811b026206f469f80790092019c6cd807306e602cc02d802900320fec06585b706820eec85f81890ad605646e1808f03061bc412a8782837b0e7c1b980b30379012608d8131073e0dcc05980430096012469f8dbb1b1606f60de87e30d8e06fe2be8190837b00a400c83e707a9063e884869e80e701cc08d81bf026201a403281371d9901ce1b982fd023606fc0c780690c06019431f842f044204c40398ecb1d663a8c0de8e090696126c0b480e31d3506f6032806900ce04c4755803d0166016c03c821f08e6056421f81bd1d9e1cbc1fe8d1488e7087c23986f50e5e06f224dc06500d2019c75582490c7e3b2c059805b00320d2c0b4849b1d361c7c832807b02fa1d741d683f904ee3b2410883dd0145126e03280690c0602f4013815902d23a6c6148eb1041208cc24d4473843e0232217c02900321f9c2db84730682188c21742fd837e046c17e813100d2019486c8eca85fb192c32882fc8c7f15ec85f42fd80d2180c1b980bf01661b1c7ea84450a6a062a0c7c64d031e01a430186550ca60bf485f857514090bf61b980bf00d200a400c8e950c7e0c4c1a085b70bde0ecc17e81f1107e20a441983a10ff60e1c7ca463f8c7e0e1c1c28f828c7f3e141c18f98831f01a43018c2f016614d40c7449b897642fa1eac473067d088672680691df607c478241bf823606fc11042fb80fa066436d4221a17e01a40328d6b01c20bec6ea834b0c0614bc2bd857d0ad6374c6eb8221102e0f545028db287ab01a40328d6b03060ff40338d9f049203440a4422180d20bec6ea857b00ca35ac2b58dd70306374c1fe857d069614bc0338d9f0c0613941ea8d7f140a36cc068822087ab01a46e9815900ce367c301837300b605a46a186c700f2010c06590c91b8e225c32686f11b6609243c1434b8166062217dc06900ca04cc6b541bf80d201946b58485037e37542448d5d1bad075601480190a5642d20dfc069037e374c85f80651ad636f43018123024215d42be856b1bae1abc363862507fa019c0348d9f05f6075412482571b6618fc6ec41d587aa019c0348d9f017a016c0139091218607541a543d5817a01a4013807d069708246d542fb816601a400c80cb0fb6350a0eac199049e0dcc0ef85bd0c4217fa0dfd0bf00d201946b5856f0af6375c2448dd4833b19bc240411b86e601a417d834b023606740df849b12020f5430181d51aa90f561b983d5017e02cc22286af03aa272e27e84fb0a62114424049018936067408d82fb00d2019c032805b00320e7c6a88dbd1b36359c6dd84070306123c17a86430caa37146d785c706b61e0441a89cb1a7d126e0ce811b00d2126c6de8dbb06ea36fa24dc19d0236126c1a581bf0166062c1b981131fc91e5e1ba8da08a03351c1ba8d4084df36c41ba8db6837f067408d834b05f601a4032805b0aaa06fc3cb826f0c06371c6b58d550af611340c18dd30f9a0ff46a1807901960f1c3268db304921402137c79700ca0f544808d69030615ec226826f1b9524062bd82f506ea0f54203879700b6126c3c38183091e11343e68d470c9a36dc41a878106b6171c31e8de0906b01e412480c90e0d1e5e01280190ae614ac297811709351e1e0328d690a0b0dd46b6449ba19e35621eac539017e01a40328029004a19ac33085c5074640bc25e848f0f0e23fa0dfc19d02360d2c03480671b3e36741ba8da10ae615e403385e9101d06761a5837300d2019c001819d07aa0e0c0df8f251cd23ce435781d50a0a44420dfc34b037e126c3cb85790ae636a23cbc49b00060dcc3cb449b837e0f541c1819d069601a424d8e888a0b009400c8475022e14bc27e449b800610bc2ba8834885f32b485f43e38d2212f20dfc3d50706067403483e3085e06fc0ca864b222510be034864b1d110f8e1ea8383023601a43259106837f0f541c1819d00d2193432581bf1eb10f8610f8090837f02f405980690032009c32586230c4a18f4875820901463e4c7ce8f4d037e39221eac19d0006046c1a590bf0aea15f4363806900ce3cc405e80b30032009c32686230c4a18f48758f530412028c7c48f811e96390c0cc81bf8c0a14120ced0bf00ea0df41bc82fb023601940ce8ec31d02123c0df8830833b42fc21e819c83ab1abc737419d86e60d2c08d837906fa07540ce83d50d5e13e423a800300ca0f844088ec287c301d40ce8f0b05f50f561be811b06960dcc05f80b300d2441c2bd8444833b0df41bc811b06960dcc0ce81d580063a042bd83d4833b000c1a58373033a42fc0dfc2fb06fa0de408d80651d86060c0338f331eda) (ReplayFast.packedGroup 6 0x40fe7fe84b2a05b135426c8bc09fa3413c7e8501f96e613745a850158a3e14645c4500789f611ea534c4c914d13fb62648c0e9fd7133c2718bb6989f020c6274fe582f2034c0c84e459c8a0fca53dca7b0c2e186452d4a7b94f6187c5f74fd594de187c5f04fbf8c42336a7cdc44708f53e562a390fe9f271144274847a9f2304fc2884e49889e39227c7c53f20413e2618083b69b6b11446da4f81809e027a6efcf8f1f360de46ef4f718a46145c4d84f6d8a46057a6dac4e91b69339667281649ed71a4c2cc86749eb7151c29e8c149e3f19bc3328f1e9e9714c404c833707e93d064ba851712ed3c7e0f085ec9e270c04783c05706813c165cb852312fd3bee33b8f969de71a4433a4e6b8c2a39aa4dac9b50a42148c4c94be597ca2d94294897697cb1484291896e936b2f9429489b4933b3bcc28b851d13393bce5fd85231335343630a8d0d20993bc630e87029d8b149c7624ecd8a3214945ee4ec997d6330a762c5190a3e26aa759c05906853ac631786870d9d1e8e22587a299970c6c6654ea383723efa74dc43b195d3a5e28c85250a3e2f6a735c6191475169e29685a68f8739ac3e14e958a4a1bfa749c5850d023efa6aec58b0c5e3572747c693058133563b690f08f4719ec66a47178f461c5c09e4e87862602241fa45a7887a16021e7c3cf2086169a741c6810d3539fe186906c94af185452b4beb818202dc73f4a778b1618bc3044a5994ee187430d8a5894ef29dc30f8bea94af186430b8a569cff0a047314e7d9f76089a3b0c08b0e321d841e74e798b7617ec19f4e77809221ba73ac051014139ce30b861517d939be7de869e9cd71d8c2354e67999632d2731c40d08321962730c40d0765396e04482429cb3186c0de4e4d85c62b02725cfef0b4139262a3850a9c8b0e8c20683f48f6b1ed42ae4ca38a620cdc6514e438092237a704c0491145376e0188033041e03041d14dd9865e32ba6e1c0291b85372622b80369b8b43cc34c4c898c2a32226e1c0bf07450c3e18783a29b6b1a342594da98ec61f0a6aac043029d2b6601a83a29027355440947d18cfe2b643e84d918196053a6c1c53d0a7e2fc26bfc44b207d35f622c86749ae303440364d6f820a1a726b6c027017a083a6afd0070d3d35761a785ca8c23162c3178610968f0b845a34d57887213cc2c041cb8672072c2dd4d558fe21d026a7c7031999353633f8fbe8e971d2c12148d1809223423afc6790ebd35263178b3c8ebf18542c3875e9a7f033c84a43d18a520f42622c17d188908b60be822c9a2f10641d1427b81a209ea63ac18318e9008e06780228f2f0b5c3cb4d1581b206421f0c04507c10bee03082fa9a1705fc83c4cb98812345a44bc0cb112d144e22785129917145c64547b784a21eda3d6c2530f591e8603187a08abf145c2af4cb18a563fb23f3c0590fcd1b661fc86d8995f14d487e4ca98c2a342a3c5c0c70f15329e0018fea994b01ec03f8cb11ffa32bc03e8ca7221632948b88cb90cd2198465443e78baa0f9a681c6d32029218e30f886287cb013c1f24cef87be08cc67780a3003e008410480c1076533c62e382ea99df02d405b8209006a0eca66fccdf1b2207cc7834cdf83de07c46da4ca98b8e17b444a4c598836126463f4c5189de160256cc7f10d3528160d181e4920b13c4358490189ce11ea47fc1b90c3a33aa479c25d03d507e60fc8ceb0e7b1ef439e46e1834607a2175c2eb0dc123960cc8ad8907f33bc16982d712e120d616982d712e520ce28c85270a4a263a40bc52b08f9203e34a869306d91fee252902c8fcf08ac2db81a5039d1f6e06583ff029d1e5e28e901e8f0f166401b472f8cfe33c236cc2f7077a0e9a328c5d9211915fe0d586d88af303fc817456d882e153a280c16b02a912d606c818903220a04243c52f0daa337a239c28920dd10be07782b302510f9e33186690cde408c1eac25d03cd0abe1c083c7008e032c1fd82f5055e42843bc908f0e5a1e5418f84d508550abe1c083c7008e032c26184c9063e32a421541d58c36167a0dec6810b0a419c34d40738b8e425a024c0bf016601941b98073009217140de81d506fe0de41be8ec51daa43b415790b308890abe0de804900e60dcc0ea837f00ca0df476a83791d8a43b42e28fd483ab01942e283731ade0dec1bb8d6d1ad243b41ea81d5055e320c6b8848707ce334c48743e780ca138c6b742af80ca17142b641bda17e01240de85730af201942e2880e837b01240398373037a43b40398049037a01941b981d50b8a32b2137c289054106f6032878706f20df4761411b8a621202024c11b026211cc0de811b009212d42bd807308e606f408d8049096a15ac15785750afa124c36390eb04dd0abe6e782a986ea377a137c11b00e601240de84730afe12d42ba857d02061944357849306e61b1c13786670d220a842da85fe84df01cc203818308e60f9c02d864d04de0924397850100f2032441a87810c7a01cc23983e70306046c0708407009206f425a8651090a41c4154856b1cf21abc25f806900ce016c21785ed0b8e34644918c51055d1cbe05980191a0515fe25a8575092615fa328c6af09260dcc27c852b0af615ac32883751b9e123c2bf88ff06ea02fc0598029003223941d98dc90782141c2808d7d02d20282328c56b017e00a40128ddf1b96123c47f857f11ca)))) (q (q (ReplayFast.packedGroup 6 0x1454299852f0a6a3d3c3108a0b0d3e1fdc3bb84fd1766420c0c84f4f8a5e345273dc5330a5e14d428a90a922d939e613681fa90fb188443e8e78912f011c44b4be7834a083259acdc11cf604c475e4a478cee14f45f38b35148e0b547cb4c1f816a03042228658948f297c5238c1f14a535261808036976719642118561149329cc5248bb294c7298c58284d71639298e26991a6949319dc34f8f970fde1e6c16a8a6114aa29245318a6a97672c445988d4922aa2cfa59acb0f166e2c0c59a84250c5e3eaa538c3b70b260c042dd4a4f803e00d473c4a0f8806315a0a9ca5b14e229948b08152879728241e58a0e840718141014a45861a0eca04ac6212332025429981130902120c3358451195a13ea4fcc12b05811eae32089f9232d1b2e53a82d90d95118623090548d973a5c5f48bc1180a307430f906e88c3467c85a41538f56293a04bcdc11e9e07cc7954095a332188404b8095195a19a433685bb202607148c6820d02a6118414c839e88c3181c30085c30d9618c41c0846115fe2ecc0ff8a448d97181c300852f0aaa061c2b584f901461b2c24283bb07d60e7436482f506ea0d4c7eb8428a31b10f466c506788360daa04ac095231a014404b9066a31b46348cc80810c4216ec338887d8b2a404c43e47cf85121f3a82ac28920a91f3e3e782baa31b025c8c68095812a06428d4c4fd0c6146360109066a1ff36dc7aa83791eb1398e1db80ae812f398c04b808121fe19c42ca81c910fb0a84084887d006d43fe310919921fd3df67be86cd1efd398e8cc86210b2643fa505c6c313f3398c66143cb941627e41e589fca3073f248cd9182a2ff1a4c8c786749b0745fc6c1518382120a7253fc2e114fd45d65a0853f165d3c0e17f9092938b46344e289c69b5f45d48c14d8b9b5e362c7818ef89fd713847f551a789ba2bfa8d2cb7b05c22c928d1c2c1234303ec33a519f8d2a35f28cec109006d46662db9198a3370a2c1468036a33305c48bb50fda1fa1cba85bc32b216d463e147918ea32f190405786c6a32b0acc33a50fda1fa0b84514862f1455464e25184970ce943f687e8a3ea3233b04816516194ea14f45384dafa2c236ba8c7c291006d463617182e913a5209e0248826a31709940f34ba189b613845d84b4b96960b845d050b7822646226c1cafb05d22a92607c53f181d2fee6c18bfaa05b40b485b8c04a3134104150828b006d2a8e551862f154135266a48b3e8797185c1e5516183ea07bc6cd48a382260a8a43ec04911460b8443e515da2c245728c3c69508b20a4433a51858a663ebc01b810b08f932b62978caca2db3a5c8b68b96a2ef0a8c150901f85120b227ffc09d1ffd2a161708a8489a3407c5ae8b7b09a22e5a80fd01f09ae134c5aa5175a2ea1a7a8b6d17722d9460e8be869f0fde1e6c24d903497f72fcc2a38bfaa18313548604daf9e363c0c6d7517980ae45e419f518182ea1b1a8bfc2e305c22a428beca9722f70ba4576517985121f928bbcb910a7a2e5a8bac2e30fde0b843cd8a8309362a1a669c52f19a545ce07980f50ce945be29a8c68a2db2db45c88b7b0f562d728b5c0f90971307e212916a941b28340e98c1ea2d70c542688f8ca1ff07242dd4813902643fa8aed15d16f5458626d9160a2bf136c8af5167803200a403483450735458e33f8d0c97ef136c5fb5161899e2dba8afc4cf17e12ed65da84d909862eea63ecc7d1fc145762618b86a2b70fc463ecc7d075e3fa2760c4db09c629125fcc4db09c62eca5fbc4cf17ed2ed65fc84cd176935a67618d6906fa3b028acc1290971455e297832d087240a4241845322ae1b040b883f4a2af14bc2c081711fd20fb2427c049109d454e0fe9152a2ab0e847d45153873a183a8a8c2ff06d918262c38608a29f17f41644fa58cfe3e928a6c44b08922df28a5c313037945262979106a28b0b2414d514398c61e4a8a0c0b70aa544fe299847c9823133c608513d8b16182a89dc6910cea1e1e2cb87868283188c19681409f370c4c7cd5139864e120289bc059068244d601a81ce9f4b18540dc8fa49d47161c30a8ea29cdf39bc2d0513189020c4c2d4512f8c2a3e92896cca907421eec806850ea257139c65d512980b22022893c4570b2e3bca6d4cda90935444e3cd91128dcb1b9434f512581a209348524fa58d323ef47d2512385920a7288dc3a11c91445e043912ca22b13a465d51138636126a888c0550841443e808849aa21b14d4883510986260fca883c62319b543f63178a3ca1e7161c30550ef9fde4132876c22721d71d5c3e24a5989aa296286cc4191f6739fc1d14a598f3a3eca52bca5714b1433e51b81b913d943266d485a8a18b040c25f8464a183137c2648bac976f13642618bb6a16f137c5da50b588ae3f22859c0fb025942a616c90a199aa1ae284bc4171985425622b8674a0ff0e7418983eaa0f70b1c80e5013821e073415047ab862a1094268901309351e763d5879d093541e6836805302f13f5620b83b28ee31b5c3b883209d2f3a5c7ea43cb88960e842688315084a118c1e587590f3d41be18a87a294c70c5424d4a5194a2187c30b8a6294a32f3c30c8a509f67112c7d9506d82f2419e06980a2a087112c7da4fd59faa148428b8bc89fab2f2c28d8bfa99f3164467c4be79faa185c30c8a5294e729cc30b861914a929ce5f3861f14e5) (ReplayFast.packedGroup 6 0x303a613c331120123de0408085184d238e27788168f571eac47b851b11c5361e3158fc6989f02c40c8852f189d34be04080851a5d34de6c38da71a6e084c69e4da7842e086c6c44d879a76361c10f8da6a387199c14d4cdb8c4a336a0cec531066a067465951c18c2e14a4381495fa382147428c895ea383258c2938b1a9ee33dc4598852312c53dc628e851712c93d067a085230a3a2e2260dc24101aa02824dccf711372147460d51bf85ba148c3814fbd9f7a16920edc19503e2076a8dec0cb1e8e0f0463d4d2d8b0a34b2877c61521dd09ee068827aa3771a4c16240938126090a8b5d16b22b146e60dc8e84a36f126432451b5861a0e8a8d9c2c123464164095480b803e202a8d8c28920b146be145829a9eaf0e0c7ab51ad8a620cd423d49f593ea00da60ec41f183946ae02e805f00c635aa8d4c46f060202ba8d3cfc30a5613948cfc05708f53e2e2278f8aa33314cc240490188a22402621c43d18852a8657b82e9154133c62048cf0a32f031c03b519184c6083a8c6c40f06dd460e2988482a2f3036c2c0516f8cf6149c38148dd8c0a23728b6c02f068144b628d912ca2cb06ac10251618baa19d28add05102b9455600e9154a07301f403d8e0e84f7093481c827aa2ab00cc1a0512587fe087c8925105835609840f250fd81ee04aa879c415060e0dc285bc00f002a1f027eac3011fa942d6360823ca12b09940f5508b87f210b2837c52b08821b54628504d8a4e041423546e588921304372503f82264072367c6810c5e1b3a38bc71708d5404e29883f4a00b074415e4fef88b212e27f0c2d70e053f5e7f4903e9f4f01646a44c2188060ff42058fa697df308430d8bee9efb03442164f6d80ba4592410c085010208ec4104f678bc230da7a7c08504c2030a7a3c40105f20d4a402c18310093c5e066807681d3148438140e181d203842324f019fde0752778c51f09a61ed245ac5271a4d223e45a82e1111d3b2616d8f6c9aaf14b46ab427b849a09ea507c539141d3b1604e916e8c1318543044e978c2a43ca0a0c53102812676762899c839718ac0e54e4f8c2a4132659c62719650f8606483e09c7303bc095444d9ffa02ba1f7c49308990fb61f786c507d934662e38d19211607723e3c5c70f8e01ca6d7c6791de1364628d86dc9afb015c80281169adb015c19f4cfd836a16a260ec25f1fb1303e040808707e52d660938a498972419c25b4a0b824e0b024fad18f233d23a6332866702011eae28c852511d11e8e28c87a2831f2d643178b5a82a7063c17840958c4202540a981c90bde090469287ab039218841218535077617bc10888d7181e00c44fa86550ca6191467083f7082e3f1c81786330b92447c84485bf0c0e05740bf80451b211eae04a862102a607241208ff514161eac5248d6d067642da3d5c09502a6072450586210a6616b43d588d6981f14d41f880af0c9d2fae05a819097973d6c6078c1c94c3330c0574a49941618841208085048616b432987ab220a1b1a505c6210482090c2dd827d0b2a083a46cc6952129235e120824304fa083a3cec1cd230513763ce8d7e82a717bc0a943cb851233ea0a9c3cb097e054c31084dd022632ec23e866b195a282c721804911b2131c46b44dd879612fc0a980950c42292426e86d5087a456c2c04a49879618845248a61205929263108bcb0daa3b245244bcb8796134474b86772322136c16c8d4f0c3e29ee2708bca94eb0ae433a4a6994d229d21e5c62107961b5404a8a7b087a3f6c7f0832917d60e8a53dc6210796298636a8cad1d9202ba527c0750711292631080af19590f2e1e590bf0bde282e31081530226313c505887d012a29240bc4a0b890219bc5054a49867642dc0e291831f923ebc8c280f7059213ec687869506d6153c25e4a0b90fa12042dd84551f9121f6195845309011b2e30f8619162915763488d7c8797054c04a86210d9638e42ae83cb148d1b2e2ae8a4714920ca40a980950c4216dc50583a30182068427e820b1c3d0f2e43e8a7b22da1b2c68a83cb04da13f467e90a8949302542ae8a470b6e16b43d5820d1a2a13f470f4a47945a0b84520487d90fa30142908bd090fb147c2928be88f571884527455d812a054c27e86210f5621f42db83f30bde465c34f87f70eee18c44088e971492291c2ae487d8f56054c04a862110fa282e1f880af102121f6310887d0ce20a242dd83131b5d21f631085ef0f56282c04a901309fa0a8414d82c9015e29842dd859310fa38ee058819094c3040c18991790d2a1a7c3f7879b1d2e29842a6846b17f6393a71cc3f5235220423d5c7ab02a6025431084fd0c6220441fa83011a1e0e8a3d5c09502a638ec1db80331416188427e87ab1986105c71c4e3b8c4229c26a4c0871a9138e67be902f1c71298634f87ef0f3643f47a78a61146d387e70f8f471c76086c7844e1f9c3e084c10f8e2e9c3f387c10b8f009c9f3c5c727821f1ecd3e5e17182e114213d3e34f87ef0f3643f453082e11445298624d853d14c139ee4eb852513b130be20885509767147c2b04a0b82a6025431081a113ea02bc6174a03816202e414049f58c4219541d18cc306520fd20a9c5330a5e054c26ec4d1205a1d043fc876d2322136c8788a0309ba27d20a9ca0b0a5e14d429985151e9e29ec8b686cb0796054c1368e7b09fa33f2505c5ef0d86)) (q (ReplayFast.packedGroup 6 0x1ee282ed05d1eda16f4020923e900700cc40183ff081237ec6fb84ad1111200e9198d3323ca018407b8de900f6081484885eb018200cc91b8df70b8e47ac3df837f054a200c6fe5237895a0dc41b485bd06e641728f2c0f723c948ae3ee8cf11a65458620b8df88dc749046fd92371a6517ae07b8de901be00c437185eb20ca48ac20f841922c237fa915c6e301f603e462e85d70c761b8a8b0cdf91a160b448b052219a2e37e2905c4ad244117ae37191d301ee37a40be85eb1bda018403d80fb01f208140198c5d075a482c6ff922b07f60fe46fb8df9095a3154879522b8dc603dc6f4817d00f608142f58ded00c2474c1d6802b004a0fdc90bc7450185482e62e83fd080e37dc62a920b2119474e012802b018a490406184131bf51b8e012802b1c021b8c0629241018637ec2088d30a2c3083c6f7513381f203dc2058409080a37fc6fb8df9200643ca371ce0101ee37a40be85eb1bda018410280330062083c6f7819905a21b8c10386051bf23fa469846e380f6081484e91210812101490b8df68bd7150437145e58bca17ac33a4ff798ba04bc5dfc69122c11df601881e68dc700c40f24205840a096470044a5824a1df47a34205894a09140188204894b09546f643c5a26647ca1d4c05d0ab20ff492087830f221ebc9228ff684a704ac6f341ad875231742528dff035a06bc7cb8dfd0ab238040d58def006a094c1b58f6706e637d47fe835f87fe108c6fc83c51fee181417b91d284a738046f7825300fa490420a835f1bf2181469985498ab20ffc02e8387177e10c42a486e2875300d41b890f324420db41fb841b1bf238046ff83a91bda06ac6f78605072a0e3c6fe8d331bea34242ac82f723a61eba1d4c41b1bfe0fdc1b98395071e37f46998df51a12156417b80410f5e34fc3c981f118c637ac1d481a5242318146f748898726222278fc28f1e3e3daa901c257091e171c908520187fe096484851d18302379c0be903d1bd13c5e0f98f16a14b108c06c8221073529d614880fb14e93fde92084231bf20f141fc842a802706141be92410812018c129807d075a1e0c3838ff70dce1e0485291d10b8e37b469188f31bd60a9401f80772406379c24780131009474603e82530812429403192410e0a411c383878106fa1b7c91583591bce12149018ded23a204ba852c06324821c1482387070f020df42de878d24560d6400a8de7090a04bc15281df2401080e1298202842701f410990a4a48f411c472524587760ec2921c4a11bcd49060678d32a47f30dc6fa523d808237d291dc375169148e63218e00a46f033491ac6551be148ce0668d32a46317840f3522f9bde37ac6f8823b042626fa916c52b090146de204840b07fe10146fb8dff1bf637e41c891b6a457123c1ac52298caa37ea913d10500fa37ba912c2a503c9488e0678f6ca44310741b8520384ba348c0f592031bd5195e06c8656a43f0fe417b83a8a43b34c4700521b8d9a380290cc2651c02030436685531bfd478e70083ff01a216f412280c1090a0d8c8f18de700be060490a8ded04c237bc68f87310c6a181490bcffd1bf148560c0805f055642e48489071218600440ef50b98016003485c51e386ca478a909c24504ba37b40cc82ab2423077c387907684ef091c1098276a34303e48d0520f8252379a906c485091e47e2905c3931bf548261be837f1bf6159c6fe520787f60fe41ff8df71bf23804902c5d921e5480e0f892019be60ad46f64cff8fca33fa8ffc1811be60ad46f35165848a091c124824d1bde37b48b28e00a3fb37c40fa80d1049a349413b82131bdd003e0078430a3f71d1469987dd03ea00fc8fa51f9825a379a8fbcd1b1bfd47d60678076a3e7034421847dd86fa34ca3bdd1ed1bda068c068877b0f221f7484787310812018c1be8431001e16f46928def1a3e06046f381e90a830ad46f9400f86fa10243c690d306b2003c6fc854105f637fa39cc2530e7147c612d82810ce608ac15051b5882e46d284dc07d213547be0f98d32a3db47a469951eb8b8e102484790c306aa005403951e981a2095c0f98c4186fa33c23e3c3d31be91eb6000800d18811de60be81811bd2379c63581870ad90bee06883fb05f60d548478795086215542b642fb85e63fa2007c2f91bf20bd46fa800f049a03441fd806300da0eec3668fd51bfd01ae20485c7033201f412b80610f8e0d543bc877f211e411c3d682a500d6479c848406b80d60bec06f8128a3cf31bc8f2c17d1bd1478e1b484ad1a631b346ff45d78bae34c27c6c38f0ca137766ee8dcd06fa3e326eec37506f23772816d02d1743138c5d04c0389b613846014b47968e2e728f0d1e1153e0ba457a51e185c62a861708a8a951b2a8417182e115193e5e24f84950ce912ae7cb8a1305d2286a252c4a50956408a8efca9d05d22bca2e7c5850b9d47768c78cc0a3b71a5425b4e918a6a0faa1e2d1db1d220f146fd51db878e0ef46fc47fd819e1ff484551d9815e12d28ebc059068947561de908b0c0a474e3c98c630751474615287aca1170ef484551cf8df610b28e6cd251a4609028e5c3010685004e00983528aef15dc3e951c985c20b8c5444a7f85c629fa8e3c2db05a6256a49cc2d905b624e21ecc3d91fa947162d1822488cb11242608464981f189c6074da7889604142324ce98daa33a2607c531066a) (q (ReplayFast.packedGroup 6 0x79c2ea917e85df107c68d41ed882e152a0a5c0250056031492080c3082237ea0a4c1491bda00c40f682ef246637c412e814b0b7a079a177c1db1bee037c0388de703da060c247820520e209e490d41ed829237b4152807103b614e40398de901fe00c40f481e507c648620a4c0711bce0aac0f68df103b637dc0a48e010b8e0bbc0388de70306123c10280df029642e483842ef83b637dc0388de701be096c6f782ab0bae20120a4c1ed1be201c46f3818303b637dc247820501be097c8e9814904f300cc13c41ed83da34ca0efc5c723de077a0f6d23300e2379c0c181db1bee123c102803303e6077c2e38e0103da09e603f922083db01c46f38205030637cc0ed8df7091e037c8388d07054a22320efcc85216e0d6a039c07303be3804012802b04be474c7ec81df1c0201c46f3817b00f6076c6fb805f040a0fdc20c841f08261c1c6fc8dff1bf61e0417c848f0fba0d4a039c0711bce01cc6f682ab1be207b40ed8df7004a00ac13c8df12466077c70080711bce05ec03d81db1bee081406f9071090a123c6ff841f0aa509e61fb83fb242d07b691981df1c0201cc6f68071027e23a46f381db1bee03041318def05560e9420383fb1bfe37ec2a990d508b243320efc0731bda01c46f381df1be248cc0f641df84f203040ed8df700e637b42e380711bce096c6f7819924260aac90184850916077c6ff8dfd248210fc6fd427983b637dc0398ded0b8e01c46f382790556052a13cc0711bce01cc6f681ed8556077e0ed8df7081201c46f3817b040a01ec02f87070f021c1482380731bda171c3df81df002a0d5403a8d3283bb01d40fd414b83b637dc0388de701be009401580c52482030c6fd8411081a37fc63a8df880e700c40a5807324660f546f84073827e052c0ee803103da09846f78073074907b60a5877c83bb076c6fb8071004a00ac01883f70812101c7008dff04ca07b40618291020211648a0414b8dc616f42ea85db03ba076c6fb8e01081201c409f88e91bce05ec03d820501be00cc00e8025005600c462e9071090a123c2458dff1bfa48640a58df105de1be46fd829122fe0afc7d786af09f20e5c852414b80e2379c2de85db1c0207740ed8df7081205ec102807b01be41c4242921900620e946f7814b041208440ed8df7081201c46f3817b00f6017c10282e104f1052e0ed8df700e2379c03d817b01be0814838848b1bfa123c6ff805f2242417c1b0814a874b076c6fb80711bce01ec0bd80df040a41c42458dfd091e37fc02f912120be30a41b0c159074907760ed8df71c0210240388de702f601ec02f820501be00cc01882a5075a37c491981e5220a448438380c11bde417c3c082d1074637e417c8d0b06b60efc6ff41db80e2379c0ed81dd0bc20d82244c3ff0bb2380206ec0711bce00ac06e8ced03b90d86699803306c217ac1b5436183b60a940388de7006203040f681dd855637b20edc0711bce017c10280df006617941fb841b082a103c6ff8df91bf6060c03f92410e0e41c439a8485091237f40ed836d06e60e348458df483b7179420d8dff00e2379c1fb8183081e37ec92080df040a10546fc807f20e212246fe848500be1c1482385bd06c234cc6f985e10d5e37b427d84f911ca07740ed857508aa37bc0f98deb09021f9c6f845e59a6617946fd90b100e2341a2f2c0330dfa0da42f28dff0e3e34ca2f2d24100661bf41b585bd06d2116424280711bce081406f8c5d03060ff4838807b217237a46f680fd0bc917ae03885ea8e5b1cb403b47b783e63c5c396c00503ad1c7e038870f8932341a37ec0711a6617ae1ca8d068baf1c3c47243ad84ba00c4912434d8836107490e4151a0e201ce15281e880e3081406f803301ee37a403d85eb23ca01c4700825f04c609946f88def1bda48cc168806100e605446fb920b1bfe345c6fc8d0b0806415a0a8c5eb00e238041328ded0bae098c6f7825f1be247bc37e82a5025e17ac0388e0104ca37b41318def0332081400e825f1be247bc03080f71bd20b4491980f923ca01ec07d80df00623174917834d02a21c7c83287df075a1edc20382111bfe073c2578908869b17ac0388e0104ca37b412f8df123de098c6f785d7033208140ec8d3300c248cc8f280f71bd201ec39686e9224210041fd834d1bf237ec78b8fcb24791cb62f580711c02097c07b82631bd237bc168801d1be209946f691ef245e06641028d33018200cc018909d0e5a1edc1038211039e0e8c2ce85b71bf237d417c83a106f2010419045d78bd601c470082651bda018407b8de904be37c491991e5018201ec1028033218642442008ff680e701c470080fb01f231742eb4071a3ca17ac07b8de900f603ec07c820518ba200c6f8825d23d601c40398ff31bed01ce6f6806108124484920922880e347ac39985eb100637c412e8ded00c203dc6f4825b1bde06648f2807b040a44cc8908d311bee01cc0388d329a6317ac07b80f9018200cc1b890031a6147ae07b8de90bd6200c6f8825b1bde0b4412e8ded033203041028033213a081c3028ff7874637e2401c8031bda37cc07c80fb00620ad47fb81e8900747bc91988031bfe102c69991e500c203dc6f4807b040a42448478705208e47ac6fb85c700e61efc00a82a506b6121409751eba3ca03dc6f4807b040a17ac06080fb01f200cc62e905d06e6) (ReplayFast.packedGroup 6 0xdcc1bf8379090a37fc6fe8df524121abc27a40fd804637ec033840f018600bc2f08393187d01ce0118dfb00ce01cc6ff84111e9e030c6f7864301f901ce0118dfb1a6601cc1bf818ba16237f2039c40100fe008c6fd8013246634cc3218e01049a061436f8f6d0b7a00fc68e8dea8047004c69980731bee062c2de85db1c020934007803903ea37ac6f98a05056a379c36681811bfe008c6fc8417222d00e69198d33075a00e40038041007e1e346fa8deb0efe16dc0d1875d2232073a007c3fb1a660df491986e70dde416c39a800e831701cc6fb801304d234cc68e8deb007e07d41d686ed0eba47f40f3821320d101ce2f081ad0bc2107483440139be2004c91a8dfb00e637b412e85e106c101ce91a8dfb1be2004c034818b00e60ffc1fc8e011bf2097c04380c280e737c410180731bde093c91a8dfb248234cc02e91d100fa424486188e5054a00941f3c2ab241d062e0398def049e34cc91a8dfb248237c4009820300ba0fdc20d8415083a37fc6fc8e01030a181403e8fc080e734cc03981f11bd6062c6f84073a46a37ec9208df1002601a410183e7198a01cc1fb841b082a10746f58dff1bf238040ca807f04ae06143e043e7a46a37ec9208df1002601a41018d3300ba37bc03e824f1f3e430c823840507ce030c1fb841b0e0a06146ff43e79bde021c41e83e71bf110166f7807d248234cc02e825f1c02474490043e78bb203f67008605108501ce91a8dfb1be2004c0348d33198a1f9c20a8df51bf201041c187fc802719540398df7040634cc6fd924106fa0fec0098df921a6423c3ca80fd1bde02146768ded0c8a10b47008d0904ae109c3f381f11bd50f6615291e71bcd03f60098df91bee34cc6fd837d00e60f646f6825d20d203f467685f511ba38021ecc2031a66093c8e8802280d70a9415591f8802701cc0438ced1bda37dc3228e011bf619343298c5d0d8e34cc12b842703e237ac0c58def002637fc1be83d91bea0bd40358d070ac606420c5c25b215901ce6fb82031a6631741fb84050d8a068432286551c0237ec2068ded07ce473420985df0bea17bc0c58df9082e37fc0098def23e201cc33a418b9a660df492090d3211e1e54218908b085a15546fa83bb03160cf2206c21107ee34cc12b842703e237ac1158def0026066420644279a6649046204413a20a1d0c120440d8e7237fc3029160880b317472e43ad86fa47d2101d22918ba080c12d84b4854f30c48fa4203a4821914700840d1bda171c6fb85bd054e33846fc840500fe095c6998def033218141af8df505fe30dc1b69067034237fc10882030a921f7c6fe907524850d7e202838305ee4752153c373081a37b43228e0104ae01a41c98395071e37ec6fa8413198a0a9c6f78dff00fa0ea2153c069198a37bc69985bd054e0eb487942a79bf60a9c1af4413883610546ff8df900fe0ea61c78df5072a37f41b98d33030a0ea2206c5bd04ba41a432691cd03410f8e81181e687ab009409543bf87f60dd43f940a99bee37b4124806324820fdc01291ed1c02106420f8df91bfe01fc17c87dd01521c143c19091208e1b9c8478353241a0a943968d32815300940c18de7015234cc7a3877f0f02411c37781db0e59084e700841f1bfe018c92083f7034606ac6f58def048e0614109436186c210740d6c1ad24610d8606c906885df0bbc20d836106e20eb62568d06874b490413082651bde38040c0807d24010d861778dfd070e490401a82f305fe0c1c6fa8df907f234948c58def23aa3802177c39519ed09e601f80c500ee07d413ac0d91be1081612480252176430c3db8d0703b70a940944151a46610c20a5c1f3049248cc02e85bd0f5a12243c141499bfa0934919837f024a37b48f78cf0824b1b8415a8d06823f0dfc1c28df7071637d207fc12b0252125c251919481fb09942ed906881bb0bfc7c640a9804a2c22039c2b11be500960ed8df7004a01c620383fb1bfe3f3c6fd4025804a00ac0a48dff015201cc700841f01861d1406e80a900e6380413c81491bfe052c07f80fd1bda076c6fb80711bce017c1028025005630743ee8d331be2201c092877f0f02411c377811f0f6d04960ed8df70fba00ac01280731c0205246ff80dd1a6601c46f3820500be03fc054814b04f2201c20f80c31e8e1de46fc40dd80e6380407e8ded029237fc012802b183a34cc0f98df080e7049405481491bfe00940398de901ba37c42138dfb01fe03f46f6820503b637dc2e3802b1fb21f746998417034232e40f88df90efe37ac398822b242218d2092c0a9029237fc01280731bd203746f884271bf6076c6fb80fd1bda052c102922a81bb076c6fb80fd1bda05246ff80a9004a00ac13a8d3323d237ea054c0ff01fa37b40ed8df700e2379c10280a902a238042e392148153030407f80fd1bda076c6fb80711bce037c0549241246637ec6f880dd04be096c0928e011bde1c442e3924682a303fc07e8ded00e2379c10280df04c637bc0c082ab0e9103fe0ed8df700e2379c2458dfd090a03f46f681491bfe0094015856b05de34cc70080ff04ea37ec8f48df11a1e3f6207fc0c11a3503f60a8836100e637a407f80fd18ba2efc90c4151829237fc1b082611bde01f4102825d1be248cc0388de70302030406f8031077e05421b0c0731bd203fc019801d004a00ac0188c5d03ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37d408f81f51bd6421468e80a99bee16f41df4039802a379c0c08d3300ba003c06287830dce02dc05980b1004a31740028df11be60ac415b80391bd601ae8fd8f671bed00e60d18cfe800b03640074001854a00546f38181001e031405b8d331a0e1d1406c8df103e600e40358df518fe37dc1be80050002003461d8f1680d7010408f83831eda1b9c006906103ad00e600a81d10d2a0a241624015801e03641ea80151bee12846fe8d3300720e1c011c0231bf500e61ea80151bee12b46ff84a11bfa34cc6f880391bda003c06282050f2a008c6fd83fd0ab210c2011c0db001d00566f880391bda092469981f307aa121403586e720b6418401180fd0152076400a835681fb0f54242806b0dce416c0118df1007237b41248d3303e641840128dfb07f60d4c00a81db03ad008e03586e7007237b41ea84851a660df41bf8dfb1bfa02a424e80231bfd01ae01281291a6637c401c8ded03e60f54242800f018a02cc058802518ba0a9434a806b1bfe129c24e8dfd06fe09e403b8deb008203f40d48cff1be901ae1248d3303e6003c20387450fba0eb43db8007188e1cea01cc0250a8204a2011c40720b6003c699835906fa1d12007c1251a66003c6f381831bfe0884683400f801e0f52009c2ff06d1003e09280231bee34cc0078de703061c3c6ff400f80d637ec01c80231bee003c6f680131a6612842568dfd1bfe0e1c2ac82050f2a0542092c06b1bf600e4009800f1bda092469981f3246600940928df500820e0c08f8f6d0dce0034830814903ad04960a58def010a01ac6fd8039004637dc0348013001e37b41248d3303e648cc02e82ff024a424403f8df9082a030c131818b0b7a478c3d683730c91062e0118df700fe37e420a8c36824b052c6f7808500d637ec0118df700d2004c092818b06d6030c1b4826323c5062e011834d1bed052e0358dfb0072008c6fb8013001e37b41248d3303e648cc02e807d0332426c68f90910b7a1f7c85d811f1bea0bfc0928ce1211a37e4700860504f60b8410341259a66004c0078ded03e601ac6fd90bb023e37d40118df706e60e34102411f80820e0c8fa406b804637dc092806b1bf201fc0a58013001e37b4124923300d637e403f8d330072008c6fb840f03e641742de811f0315052e01c8013001e37b41248d3303e648cc01287bf02930a941f34125881e06040c28de71bfe12b42b7855080d7008c6fb806b004637dc2de8393004637dc3248039002648cc0078ded0492121490a8de709520c1c2078c5d0f7203f60128129056637ca035c39319c100e669980391a0e008c6fb8069236e38040358dff07fa100c6fd8df9072241cc31c8ce080d746dc70080231bee316424c8df500d637ec1c880ad8bb23442035cd33008202b40118df70026003c6f681f307f20e0c8fa8df90dce052c8794039804637dc012812b095a37fc1fe840b247237ea011c025004602b401c4023804a03f4152920f00d634cc009800f1bda07cc12480231bf602a491982eb030637fc904819081fb01ac0118dfb1a66004c919800f1bda09240f980a90c86380417583791bea03f468c8fcb1bf103f601284850242094a035c025007300e4584806a8153171c91c406b815210042038df900d637fa054c0231bf6004c0078ded049248cc0ef923880d7008c6fd84111a6601ac1b9837924121f1c222406b804637ec009800f1bda092469981f3246633c491c4039804637ec91c8d330026003c6f68de7004637ec12481f3246633c420481df06fe12142478dfd1bfe159c61740238692004c0078ded049234cc0f9923323d202a41be83fb1c02008c6f7808504c6030c0328de700722054002c05d21223db440390c3000a048c0eb4039804a31740bd8de90c8218f428086c68047003c6f6819900fa0fec699837d002609240f9923300ba00940119091100e430c242806b03ad008e1fd8d3306fa004c0078ded049207cc01281811bce008c0eb873b20c21b9c78b800702561214623402383020f62007c013246634cc011824504ca09847008def033e37ec1ff80391bee0df41018deb0ef6003c2de86350d9a18146ff82fb1bf1003e69980132466008c13282611bde067c6fd80391bee0df41018deb04d2003c6f981250d5e17fc31081bf0cb100e6007819f1bf6008c1308def04ca38040608013246634cc7b385e11bea33841af8df8801f008c1328e010026067c6fd82611bde01f412292331a660dcc1018deb035a003c1278df6801f0dcc1ff92331a66003c2de86e101fa1b8469980411bea0e5c0a4901c801f003c01c41ad9a66004c9198023048a09846f78373040637ac0d1819f1bf601f405c8067004a31746f9824f1bee084c0d685df00e5093e69985e107520bbc6ff42139bea34cc0098df32466008c1328e0104c237bc1b982031bd6067c6fd83ff018201741a482f50736084c37082b51bce0e948478353090a123c8fb42139a6601740128c5d0b7a17543c680ff211e0e946f3419f9a6600946f990b1033e341a101c03f03ea01dc376875d04ed06b60338d33004a31740fa8deb1be6068c37082b700e503f68ff8f6c80e70a4c67f402380ce004c9198d3300ba31740118dfb20e637e403f80fd1bee01cc20082f903ea190c6f58df31c02347450282b505620adc12685bd0baa379c33a81812122423c1aa835b0f42) (ReplayFast.packedGroup 6 0x22362958c50908714ac2c045638b1a158a41ec06700ca0b2414491ba900f07d46d1406f817e42fc4038553217e20f44628807115e0d2c2978e0908821b542c084bf09de3ec445587ef0f3614bc36a849303da3324454806f1171201e70485fd118a124c034844109d6201a41ec5fd1c11201e1cd85fb0bea0c4c45c88bd1cb207b445448058d061a1443a480385aa0b5c4a2480180b231823fec53309051fce1e0878a8fd7393c66e86088fcf01e403f8e168fc319e433d8c068df70fe41e0842b0df602423efc4ef0a56120a3eec8d913e90f2e2278b70861b0c341e547318cde1cc231cc98b132e2634419863888630ffc21847d988820e6a221c4430cb11f1e33b90fa8f8b10641d947c380f61f823a2c7451fbd1f063e084c309b62b523e0cabf099e2b2a3dbc3ff1ae11eb614681288f4701f412390908f4312147f584c917811e5e03e80791c551e36333867300d2390c27584b88eff149418d87c303bd1df67f58bbb09be30523bdc77b17da187c53c477b8c3a186c52d4779856217b23b8c67921dd1d864c4851d17791d7617f90668e93006c8b6414f8196053a080c12702011d168338e708e8702e48ee473b80b216dc3f54215842a0b841748948829f0f040a7473988a2339a0a7c3f9029d1cd62e98c368e6304043c3472d89b629ea390c0c9029d1c7e5bb862f16f1094612a82511e311246227854709211c5e298900e887f186c21f47118a32369a206c68708191c3e12a8f148e1b146c7c5470987fe3df2382c4ef22ad1bf61de921e891314ac24446f987f648ea37bc53122711bbe3118c428ddb00ec8cb46e38da6355a127c171049d1b7e03c90388c8f11448d344738d2a11ca31cc67b192d18d614891a28c0b189446b43cf8c360f3a1f7d0bf0aea0fba2f5c4e11fd90f661ec8bb4851f0a3c7b545e580aa40622efc05306020f741a0426384c632520a5c14b1bba0dfc1bd83771b95052e0a585df070a0e046e945df9f060e1c6e3414b82963e122ebd0e91ee50446088810b0f0d169e36a85a68b1f440c2d4450b89c2357c81042758e321e8c3b982750a150d7e274835f0dd5159e3128c4c8ac716142c787708aa30e54328454b820a1c5a2a4d0f51aa515062998900835706ac47f450d812a17fa280c4d521c113d6295835e891313c423e446189e204ac07780fb102d10fe2928cca885f0d8c34884510965109e33b8d4e87ab0f5467344178a4e0414372414b82963e6220ac7bd0f3616843598e4688273d2472082171ea1104630a861d147d10362c59032880b0b7404585291f7608a21fac599041d0fce0e4917687cf17ec04a43d989c6133c26d8bac87af43045db8bb1099a2fca1eacfd10b010f0e2c88ef2877f12e4077915887530b1c61c43a58536199c35843618d521b1a1afc451197611ec02b834100660c1418082ff097204a421780af20b10d66144846086af0fec21643538c5e44f21a6c2890ce90d1e3238c5a866f176c84a42fb85f624dc169893485f70b6416a895885df0b7416d8a3885d70b7416b8a2c833f105c0cf42b78cf60d1a158cc4906d109ee00f8031022d09e605a818884ef015c4fb40a581a6029213ac3bd07861f62132c05500a205e2130c0f51b91097e64f81c90151094e16b8cab0f2d093e06980a1809e0282122cc4906d908865428a988427187c30d8a6c840f145c29e8ce30a190816018801d039d080e298910683db188c36a8fb683cb466c15041df863607520edc6c307e90766144829b1982071c0938036837f1a7c09c87150fed06b60dc861d0b4206ae66a87c4833f0c041d1419995e20b5c4ba418b85b60b4c4b141578a4e261a0a8c4391fb504ce59a81331caa04dc6b34133826a04cc6a8414d9bc61b346f2414b9bba0e0c6ea414988a246b2092c2dd0c3e1d8207ec2dd0c3e022c2948e7c81af0cb48c140a98c5216ea04cc2a1062633f2038c533200d01be224831b0a4a118a035c2d91b5d00e60e381150541009601b8faf064e4662011c0d7013d00562998099066e0fca008c62b1ffd003e3388663057900361fe81850f05002e1ee8f88800f0ff406583c10a0e0534390906502ae1bdc1d38007011d00161eb8cd900423982000c001001e03648b28df08003000401183fd1bfe01c46fb80151a661c3c9034001801e09d40008d33000a07d40f980391bd6068c6f64005801e0314699805d002a379c0c080052122430c38687830dce02dc0058df5001a37b415587bf0f6e3c5401185bd00de00441d6874f1bee1214400400d800200546f381811a66017400780c5000a1e0c373800b1bea02d4502806b1bd5001600080151bce003c05a80b3004a01f403f800d1bde37e40028deb034a3e9c6fa803900161b9c8308f15140a37b201cc00f016a34cc0f981e51bd9002e0078d33023e1d12002c001002a379c69981f5000a37b41558822800b489c000c0011bda00e40548df5004a01f46f781ab00fe37e400780b31f4e37ac00582a5002a379c05b8d33000a37c4683806b0dce1c243a7848518fe37dc4028dff0ad607b2035c00f016e01aa054c00f04ea00e403f8df900fa37bc007874501fa416c0d5800f016a349491880a881fb34cc1c1800f016e31743c88d251be6175434982b10cea3df41dd8a44807300546f38181001e031405a8d3300ba1e0c84886e7211e008c00280391be2)) (q (ReplayFast.packedGroup 6 0x3202155c0071f91030e00380c2806f001c01b42a7800e3eba143d0450f910a0616d82f084e714ec2a44255927225b416e8a2e83af0b4c16b896c83ab186c30a8baa837b06d474241ab8a4e147c4c4411d89b604720bcc09d1d8a05e41ce8f908337187430a8a4c82af14640ab4153a036431483d413b8c56027412041338d0a1f1a091c3a10fd5047621f8cb4820f0c6c5a840e58f421df2066c6231fb502fe0b38188817b0c9c81340b3800e043c8ce406f813a14d40bc90dd0c0901a68d0812a80cf0de4799406585ea0c7a02dc61b1b21012640282a08053044c64c86732331009e0898c990ce611f200cc2a10ce6205a003c13300921abc41e80b30312001c24980b3090e0642003c13300921abc02d85ff05920a2424980b30052006401381cf032213ac27791770b36040c7f186750cfa001c43288570d3a2172003c493004e00a402d8133000e01243578019039e02cc0c8859b05920a242ff84ef22ee13ac7f186750cfa12fc03782d904da371449081ab1245016e024862107dd012624980b30032009c05f90bf009203340c440498092001c24980bd00b636542b884b51b71016e02d8007092602f40f984b5020d016e0248007092602f40338eff096a15c47904049800e124c05e811d096a012408381f303ea3612024c0bd0926001c08e84b500ce01940248d651ac607bc6b04049817a124c003811d024612d4059818902e2059c0ac90bf00de01a4033805b009236646cf8d771a723614139826b00f605ec07686f10f060fec072856f1df9012605e8493000e047409184b5016606240b38069027607bc6d98d7b09160aac073817b00d236cc0038049094a370c66f413b817a124c003811d024612d409980b30312059c85f80bf00de01a46c78d891aea122c139826b00f605ec07385fd05920a94838840707f6365c2b78d928247001c24980bd00ca394c09d84b5024607bc6a5413b826e04d40f88e508247019474f411d804e02fc00c90bf0166062424980cd8bf6121c0e740bf8166064405f8493016618946568188817f0334003806f0266213c13680b3017a0a040138189017e0a640b88107041234da083c00700ce041c09a8f0903e23c82083c06700ca3a840f88ea6819b001c037884f04da02cc05e82810092019400c8027039e236c0dc8d891d4204d478440bf8166062405f852f09263efc8bb40bf8a5e001c037884f04da0b6402484930b6e16d42418cd311a2237c26d8152800f06f441390bf09de20b406681d7023a048c0ea8683037a12fc389806f104e42fc27580bf0ff21db43fb87150fde1e6c3f680070cee012402d8449027604c4083883b03361c3c3998287102a1b6c1a88255017a01a401382cf041e36aa143c70f0e660a1c02d870f0e6643442c688150db509562c690d082771a0c09d813c83af06f441390bf09d620c209dc6771c8e112412a86b70336119c0eb82f1008241843738f16817f1a646a98681120d001e0598191104e11040de80cd02760d2c0248007054e12340988555017e019c014856b1e8639b40b88e27007634fc1dd83c107663cfa246c0670ad63692153c1bd019a209c2758f0a800f15540ac80bf00d2019c0148f391b3e04c42b58e691e7a059c0b881831dbe388c073803b000e34fc79b83bb076504ee03480670c7e04ec1fd83fd0ad63cf209dc06900ce3ce4203856b1e85039603480671b4a101c6cf40cd83aa06f425f878d0d021a643fb871500ce01940668d6300d23aac02480b302720644858803d0aaa20a475640cd8e2620ec0ea81bd097e1a0434c87f70e2a0124059806900ca04e409d803d019a0644858856b0aaa3b2c76780cf07fa0a9a066c1bd0166075425f86810d321fdc38a813b027200f42e385c1032215ac85887ed0fde19dc1a588270092019402d8397106e3b5c7618ed9080e0bd43228eb504923c5c06686e720b61f0c5a48e9d091a05a40cd90d11c16039403c86d6906f02cc0ea81bd097e1a0434c87f70e2a04ec09c803d032215540248829819e0fec15348058ce612020dec1bd0f1b20ec389c5f5104d06f60de81d5908a17f441341bd837a209c2fd8836837b3a0c3fb8777037a07522dcc1130ff9075603488270736108c220843b111e20a427085210ac106f62c281331d061fbc3de879b0d2e0c4c2d281bd03aa06d435982c9104e20a4144832d054220b408184db08d515c603381f503de368a261c6731931119604e862b04850aee30d85851e0104ce099886f1156124c059806900ca06440c4852f10ce040c23288fd0576243c275878d19060a6c48c8c330ae206d428c844b07361b1c18985b90c2611a48648920857722ac099846511fa02cc0c4886702e2040c03380650986048c15d88788987130c05981910aaa21bc1b9806f00d2019c0328eb91ace3aa475e81391c0e42c4389871500763aec3cd876b07f6391c35b852505e207cc69f4465915e02cc0c481910a5e04cc437849300d211942758c83186615c41cd86c70b6607b48b344658166219c0818191026622ac03380650576124c402887510e61f0434c87ef0f36119429281ed10e1219e037901d115e0b84433413390de02cc0328191031213bc089813290df21bc03748b9822640948cc486f809222e4171886e9173019c03282ba915f0b8c03748ab9e3a01bc17185fd1ced22a636a84410cb1) (ReplayFast.packedGroup 6 0xb2434c87ef0f7a3a140da9177053619b41458605009e3094674818c97e70b8c5f94bf585d22c725f9c6850d2e0b2434c8bf30fde1ef43cd8e85036a45dc0818e85036a228c8bd8569219d2fce34b86850d321fbc3de8e85036a45148bb828b02e218125f6c5231df52f7e1cf8ce8979f04ec54a4bc996be0e845b84a7f8cce29fa5e2c66714fe0d742454bc3836a0c4c09d494785b60b4c4a3493385b60b644994b498c3246fa0ceccb3181e06724c7c6cb14550676487819c8e8b2d244c7425fa082097c054867100711a262c8874488871b54221443181a210c2248c6890921270e7e989c2966b3f4c59a487d9fa621f2066c43d0199009e29980268fcf01ec3f347e18cee1f8237bc4530ded2be635e88d686bf1a341af41258a5204923dbc24d0f6d097e7fa825e8927124c53d413b8276454c76248db80ae309241ac83511b62be25e0c4db09c62d42576cbc114660b545764bc185b20b4c5104bbf92920b7450942ef85de25da53eca7d05ae25225dec97705ae2bca57cc83515dd28fe5de8a3f05aa2be25dec2d905a628aa5ddcbbb12de0b745184bbb85b20b6c49d4aeb89b6133c58c497d97762bac16b896e92d325a457c82d712f91c3e332870e92d30b6c169896897770b6c169895c977318946744bb7864605421a2c05706892ed633a87e508e235b25d8cfd300522bdc64c4baf836a0a648984bad815e3ff40cf84bc9333266428e8bf097572eac293851912a52eae560851d129d2dbe562851f15b9265658d851716390f2e1e58b6e91c7238c4d8851b1329238e28e852917c11a46199832510de0a9c471448388f62eac241436386c61a4422883bf19792eae229886e82f30c4c0bc4ba99752259c16d8af497530b4c16b8978974f14ac56a4ba589c230424fac53313e929162678bc69387044c0149199039a2912217c4e7085d26b64d6852913852b0e2708ac28c7320cc31c852916b314745e44b498a2e264246fc8df133e14944ca48df8a4e14a45e746398d6e20cc46f863895a3133c5684a2989ce32f2447c88f05b20b4c514499b9d9a2f3428d8bfc9313262456248e9933623a2561c4db158527d6089912a91fb23f44fa8978966b044c45c8b09853a2bde199832509152b56348836309ce11441df912a957f149454a4aa995522adc2928ac29553148428f8ab4954300cc22b915894ff19cc8b54a7b85360a8c087848a94f302cc245829c942329e416c82d3142129e653e82d5142525364a685230a522ada50cc9490a4e2a5a50bca79142e185450c4a798c3218745724a6d882239ac5cd4961899e2ca233ec28b0cf925364a6852112a924ae4b085271255296e5b3852912f1248e491823c856f0c5415b4a4b81a608fa522c1c5054d21f6299811310fa009c23e84550555290e5228a430c2e2932522c6190c3e2eaa0cdc19b149618645e14a1b8c5630aa502c32b051621ba4fdcaa1153d26b64d6851b132527d616e8a3a938714745ee499b85a60b6451349898a322b5a12ecd2504b9261e8b981169307116449c4981854e11ea4b0c9fb0a5224b2495c5251255243e2c9890e92b338e415f425d83ce097411e49458a3a14a45ef4943a1e60fb249cc69516b1248e73a823e92431a5422888dc92330aac2c98358921f165443747458b261d12484c12b057d241e26784db17e923f616c82db128523a651d82d515e9223e51e82d515ed03a630d80e885f70bec44782d705ba286a472c0350042073a46fc51b13351e1e01c878691bb19d435f847c91b70b6c4b048d985b64702468c01f038e0a84462c04f0c0922f614e9111187122be337859710de11f2438c4cf09c62c02437c11510dd075643881d5178522ae299866f022211f2447c2db05f521e668783b290eb146428f8b3090e747046c8899a90e3075430b8ba88e73467c23e46478c8e13941a087388563103c158415581e20552139c51704e5101630f840490df043401b42c181de0b02433c63513f1213e4a58529154d119621e8465002232bc02c91ca8fbb0b6c8b741ab8356213c4c147a18fba1e844c3486585b2109a1eac4510a560f5242ec31310af139439c43d59f8613941ea484f8356148c5d848458c36109a40bc2d51b5d1b5e08986d7102d20f636b847c906f136c55441798a6a05e20abc157106e260a41dcaff05a62d4241bc5270a3a2eba418ca7f152629fc416c2e915d120a662487b8904f06e4749481580b20a9a139c4c704e514463d385108f771eec3a38e96900b11442da47eb854e11f23eec51d0a522e9a3d0c51b13011e76240804908aa114c0e381c1006d075e8e381d715d117462ed85d123651e3605b81888efb12043be87fc8f0f0704153477d88a213ea3bcc5330226009c3fe881700b2414a3a1cbc5099e2ee2399c4cf17491cc687e8fe48daf044c36b471380d20b12387c66f0ce61de2373c21f13851b5e33991228cfb09ec1504007800e1cc231fc0070fb9179600385e48b8f001c3a14111800e04420f2c00703c9097e003825e83b3001c0ec4261800e09822e0c0070f0d16d6003913a8b1b001c67f4073800e01ca2b8c0071f4d009600380248adf001c8bf4549800e327a25ac007183912960038d488927001c3ce4359800e0d62246c0072309122e003919a88cf001c8c443ef800e463a1a8c00719890d2e0038fd884ff001c13f42cf800e))) (q (q (ReplayFast.packedGroup 6 0x257213fc27f16c614744b7483794461464510482d925e1464496480192e214745b846098f7a4114727907f0c111f0621e8c7d0b4d1e8628e851b13211dfe4db851d18311dc667d85c10add1d3e27084db16e5167e3de879b0b3e197423446d789a62eca0bcc5690936040c0bc4685810a020412042558a4e095232fc5871a1a2f0c74246398c2e21ca2a0c61716cd041e18b810684ff14a428d8974812723dc13f80930185033681b80cc89ff1acc31c44178c2e2c4a1e5c671051a0a2c2dd8329067200da1b1c617143d095628c897483cb43cc1cd4149a29a0f2a099c1c103c9048e2c3859f1f36197a00cc7df0d22070400c40e181c2048c09984cf09c6136c2708ad315622b245708c230a56215c5d38abb184e0c4c5738e5915c904ce09180e109b6095409980e109c2138c171812316b62e546118ba70a56215c5b58b9f184e0c4c0a4425585c62de20a4ce59173504ce07084cf02460b8c5c241238266038427184db04aa048c54b8837029218542fd8ac48293253c16d8bab084d048e12a80e109c2138c2678133097e048c20b84ff02920d8c2958c271296213c55382db0e9d0d8e0a48955155a253455b82db0662185c1b187c70d022b7a27fc4e3099e17ec555441795322a4c54e852b184d048e12a80e109c2138c2678133097e048c20b84ff10ae0c4c2a09163155d150642b83130cee308c33f869b1a1a1fbc4ab88d9157113fe56e8955155a150430a82db0a2a1dc43e383130d020d8c56f4417899e254420b851d1599105e16d8ad10c2a109a091ca9915262a7454f885718462e9c1898a951546048c54d425581c2136c27184cf026612fc34b841704aa1f0456188370d0a1b5c27f86190c2e285455a84410efd13fe21384ff0be22b1a27fc7410fda20343f7904514ee3ac427f8e4c8daf0b644368a148d0b04cc34b80e1158619fc56288a3142a3a8c4e4454195ba2b3c556861515aa24048a58ade882f2a645498a970a8219fc18983311a1a2a7a099c2e302650bbe34b85fb07b10b7e75189fe8267038426d813322f50a1625f887c84ab038425f8697100104ce20b868501c212fc34b84cf09c6138414282ef05be04cc295882d0292309c52186d704aa1e843e3482d81c20bbc16f88710bf60a12099c4bf165205245398b050662309c2a0851502660b6c16c89408e2320f44d242ef850a038427084e3099e105c34282ef0a561c44613882c8e2317ec5a942ef94721c4430c85150a660bbc3e3428585c60a1241ec51d1811111e1648cd6882f0b8c20b883d01c1105e17180e109c6217434286770d361fbc14281c9033a23145a7896d03ae4702142c0e109c620c4342885d01c2133c45a84470d361fbc3de8677124a4704142885718460c4c7278b66850b22d407084cf0d0a2e0420b828515dd2496223869b0fde1ef416b8aef10ae0c4c7278af4888f25cc2238978916b038427084db17ea0b8c07084e109c6133c42e868516fe22d45aa48c583920cc412f48b598462f945b28617177a1f1a451c48705920e7a436cff5039245dc436914490bb0b8c42e486d821e2f1242ec69701c212fc400883d89b645f2400c533022620f23a7c617084d1c465bf8c2716a9111e42e8d0c882f1a6c3f786770b0e34348688313088d0fce1708a2a81c3038487241bf916a2002070c4170d3e1fe43b6871101c20fcc34b82c9037e1d3c436826d05020852436c0e109551d3e310869f0fde24cc4de861911462f7c49441bf8d3e1fe43b68a17037e12ac1368fa50502255a0dfc933037d105e38880e107e625245df89c7142618645f68a9d0d2e0b247d28a9f1df618845ef8a1887e70384388869705920fcc20b86970e9e0f9c50b474f8d2e0f9c40084ab05b23e944c48efa882f1a5c4de82d90c323bec1f38801139214644e643f381c21c444e38a130d2e3e941f38a9e81c31a5c16483f3118a03820dfcefb124a14744e640e18e220fcc43689470d3e1fdc38a87ef0f361c94108897b17563bec30a861712ae2b140828417037e04f40b280e10e9e31cc3c5497b8c4a0fcc34b82c917be0632494c9c90fba2492451c9cf17da2492436c71107e61a5c1648625118a2a7c30a886d17be2eac53e8efa90db1c4434b82c907e6231454f861512922a7453e8bec87e71a5c1f383f28eff376404a4493812a10ec6ec43f387e61c4434b82c90c4a2ff434f87ef0f7a124c3bf861523c11dfe3bf8b6f1df60b4c545477f8d3e1fbc82287bd0b0e39bc72781b5062604ec5548efb05a62a0c21f8a808927228c0da8e8513f50fce3888697059221b434f877f0fde2a7c3cd88b507e6335c2498a9702060c4c1948abf08d51dfe2c386150d2e0b2434f8e6f0fde06d43de904522ee228c7278103152e0c4c3bf8bce916b22e47e9832b0925111e2238cb08e230b8c34286990fde1e6c34b82c917e6304446287f50eb624a44bd87110c320bec34288b522f51c465198711146d25ee34b82c917e630440c6862117bd24a64948a050bde25ea502c1d3081923167fa81c907e6335c14d8a0511893076195848a98232fcc34b80950bf62fca462d1770cfa23146124c07995e129400848019146044c40088b897fb0e7c6564bf397e647825ccc5f517312fce1718bfd17e61a1434c87ef0f7a3a1430a82fb180e3bec28e90ce980f24dc0dc892897fb18945f986850d2e) (ReplayFast.packedGroup 6 0x1d6c33f871f05c22c8c58c8aff1aba2c82011c2fb035e008c5fc8ec10c32055c21340238d2e0ce440a85930cc619bc01181af01c20c54066887309fa1a2449c89d9022e013c61c82b51fae273c40340cd8d2e0ce418a88150b26008c0d784f906da276406681ab153e153403a814c83570bec0d5842706c618641d6ca1d05c228ba1b1cb0b05c22d6a18ac1af05f61a5c34f87ef0f3619fc1d685911486294418a9177020615a4529861917c10ce62a480e1035e1a5c26b83290672276408b80f512720d8c27e45919516294424d8a530c2e29ba2a4c697035e13e41ec863109ae07b40c644d78d2e35f48bb43638a5a0ce4310843d14be21c41f840238bf606bc17d802317f23b0430c882d084d008e0d7836305f620542c9869f0fde188426b8023105a3bea011c67713822764011852d05c2249a26bc67f05f624ac4eb8d2686c706bc310836309ae12fc2848ba089af20b417d867f1a4e0c4c4e0869f0fde1e6c17084d686c70bec4958a3c835f17bc070828906c60a8408a810d102a15240d788571c750d8e0708331033a0a2434b83630d2616447c480af131d0d8e17d8331033a0d8c36584e314850d8e17d819d06c61b2e13f842686c72aac070833106760c4c0ce828910aa0d8c3658aaf20821522557d059155b3e2405746cb8e821fd43aa82e10d952aae17d819d04fe28f64eb84268d972aac30f8a35147a1b2c5174aab96d22d843658b4e949f1b540c649d98d2e45da13fc27f1079275e38e861f13ae0b844f341af8512198c0d7906a931f2ed48bb46cb869e293a26bc9d913aa276c26b849a8a1714f42854363931e1b2c1b14aa989923e3a553c20504c927c68178fe484cb40bc13249c1938218644f84aa38fca282254fc643029520860408807104106be0d785490172079a534c0810c09208670f8820940328045344a9d88760e6a3ddc7bb1d092a6e5b68ba307422e42504c1a918a50996132906c93c33f4c089879d06660c94306c133006d0b363d490450e060b3482140938c4a024a166c2cd0c1926ce7398bee932f27844d9851b132d2786294851d17c525862708960800f19c40034097812e0a4c40349bf83722822493c9bf13ba27845a4892691b30b2446c4a9583d21b848d749a589c2269215dc31b05752a4e01c829b0382122a4d2c4cf1349299e1718b8a940313842678a66905b20b428e852714012a2e528861f0c32126c5f04a85899e304a4b8cc0506362fa231cc63912fe0b5c57d4947a1fe25c44a342538a3a094a541c2691cb51fa633c87e891bf139c2288b0908fd20ce5328bd10116268231cc2db05a625aa130c03704c203bc25b40239c8a013c011809f07d602dc18743ad8cee349c34c88df10661fbc3f88638807f00fc1d64a5f813e0354221427f85c209fa49dc61d12751d0e34b84e30e8526060868115006e1f944c0465b8cb628222e6c5850b9924f649e85270a3a297a0f2c1e507d524f649e8519127d2a068e491de8887420c2214a7d84262f7253cc61b0c3a28c2539c6791a592886311843b065a404a50cca21143129164aa895681cb12fc61e80e4930304544c04a398a32149c4d14a2b86763072510c2d505b22bea50cca2d05a6290250bc24102ee1b1a110c22105d22a145774929983608f2478c929180214744d0480184aa2002431d17d05c20b8c541485591e2218c42a4a158da61ac2509c52317b5282633c8e4a940b136c52249ff899e13845ea480394f607040e38a7885d7200c175896a939f19541f649c98b6e17fa4bdc297189122261bc8f10870322244bd81f31b7e0e046dd4889911227241c283871ea927266db83811b6122264448db8938f40bc83c49bd88a2439a4dbcffd22b200cc7eb49ab87ba376c11f499189c61364504498da1ae3a041bc8e889317101c1fe8dd292e30e0c1be8f52926732fc6ac492d80660d0a40ac6210b7511f6496833d0e92202c0898027102a11f2496c5330a6a0cf238bc7170681165631085950b75232e16e842686f70dec46547c192e2366a26fcd691266137a282c6230f81137e2828d6a81cb137c072448b891624b226fcfeb09bd236e79581351d51116e22d88da9313367c1bb8d9c818f488c7b680c71c7d25ee4bd8da1070a3cca4bdc38707023672465cf75119637024b8cf2506fa3ca2154cdcf0552375a403c807218e36540f98f08900f3c844038efe92af015c1a148899eae3d8a2eed18d0bba22224a8c5b712ad086e77c8e2104363c624a5c9511b45019e033894a92af44d41a149558066008408b49519e6a0de479d45dd8bba31224a7c571060207141a1494d9b1e364c1ba8d8c929736846ce83751b3d019e033838306fa3cc2033c0671e7125266a08d4706ea350a4a3cdb106ea36ca499c38306f23b2a492c05700b20a8a2ebc6070c020dd430145658bae24948808dbe89bf137c2668c1486f715946df837b1b7915961bf8564925f0a84339847e925b21bc14e48db91b63dba494c5270a3226ca492d0cb06ea36ea46dcdc106f23dd246cccd70392236c151415789c6055a462c54907de416245acbd30a3a2632439c6ef10e31e341d1486d8a42146c29489aa8c731adc31c8b5913151fee2d390870ddd142628487c08fb3339c83787fb0fb121762678bd6909f213c294851b127d213e49d851d14a520f641e85290a36258a41ecb0f0a3a)) (q (ReplayFast.packedGroup 6 0xc34070419f887610d421e83bb02b2190c32a8201076a02bc1ce8fcb20920e8c85786c900e218042df82f3081212140238c7b06b5064e070819f032602ba0cfc015069a03820c9c6230d7615dc0f185db0cb208040c98caf2015064e0cf81928aef3ff42ce85ed22e218dc32283a320760c9c472802887af18dc2f640158c4614cc3358673002a3d2c15880e1054e07841eb80eba1b203aa1ebc6231e9614cc15882a703c21144339866b1d2211c4656873123750ac6040808707e1005622984510ce619ac311843b056210d41d1801507ae3f4c15343d781c2190c78f4097812e2712052c0a518cd0f2633d8e9486eb0cc44e142298cf2187c3de87510e0640c41e4822886af13bc06b434f869e450c36c40738e92455440580728473014411c81ce869f0fe41de87ae81870dd41ab40b98bfa024e16485f3012602bc1ce819d0d91024e16486af01860b241a78c4f05323f4c05c801b005a07a405d802f010a17e40498343140620841eb857710610d3e061824581620622061c2c9127a1b441a7829901864434122856709ef14cc553424585921abc1a782c90186443449e833d052620c4122857712b220421a7c2c90da20d3c061910d0052044c2b385332082271a061c18d05921b441a7852b09e2062405a80b701850d3e41882c9127a0d3c886833d127e13dc4c687d39a1e1f4a4c6c14b1a1e0dba49fc93d069e0b24886833d10621abc2bbc52f19a61b442bb828d052a204449f814a8aef192c122434f85921abc2bb8831069e26163c6836e8aef063416486af059220c449e8a4503da0a541228437886e15dc40849838a661e7211dd10511e608ea4bec6d31f7124b600e892c92b3343c2bb493f99e616044f8424582961a94122434f842a2a344318221069e041426c8e8a927b17e416449398d1e2852397c6650e5d24ce79284071e59228646482e111410cae80e8055038a0cac1ac492b8b6e30e2494c9f305c2278a493c26d080923460e48c3886fb1a3c46842a98552377a080d05102010cae2c9869507de0cac01b42a985520df41c18f869247292c49149098352113a482cccf202215a2436c69510d90406148810091b32db4294897e8c171a3c46c4287850e182a446c1a31119231634988c491fb0a2482a919309520e6a074c67901d10046657801106260e7426e48af8d1e22bc46cc6d3120922be14480bb0d1e22bc37584510a9e1aec36186751b6a1cd47c948af8d1e22ba468c28912b24072160c2c113f121b61488a0a90cf2634499472f8cde19cc43342bb8cf2149415d447f91260d0423f45539e1a3c3c1be894c8187154c8bc80c2889f34844944207889e081a331c86d0cc5131e2918517098e268a331c72f0cc6284a462ce8f01de27e2422d0151089040622c8100847f0214040823e915f0a240158908911b462c691865883b30a2414d81c1203a25540ec400f8baa003a439c109180d215688582bc909b0c6418b8b5e9093272c8c1484596e2145c5b94835865a16e2246c0bd09190e661cb8399195d138627084db163920b630e89be8fbf10e4196888d19621f7c8da903707d9205649e87d9865a1ada3a2c7450a2e14744a0474594d6148c49f46b789de1f62272c0f503fa09fc5b382e1162509fe27280f503fa26b413f44e581c20a2427281fd01ea1ad430986b30c2e295c4dd874105421fbc3fc81030e4a1db41408a8302c913d647e842689cb07f407a8a5b1736185c13fcba9084d07f613f897d04fe038414482a109ea045435b84e505f620d47d887ef208a25a4312892903fa32241d0818a8d6f09fc0708289054213d408a84e50d6a0bec41a8fb10fde41144b485870c4a24a40fe860f07420662272c27f09ca1adc27a46cb8626458a35bc45105b60b4c4b4867f0e8234343fb87450eee25942708ccf0315139627286b709ea038413f828905420454228869505f62ef44b484e10d3e1fbc3de8e4f0626240436286bf12523484027c04f11ad1ade13f84f510ae0c4c8b1896889eb09fc08e883e89cb06340708695187203d435b84e509e91ade13f86b70d6a041c5e08e67107d11a618d846884ff1b2c30a827f100f2dac3edc2e116291e8663990768ef306e4113427f84fe21123a2c313062e32c44ad47338a52135a2cfc1030b3d1cbe43687448267007c09946fb851229fa344c0331305198e28b87a084bf072412f465b88320c3a05ec4530179174634985d08a23147428846058b3222ba2cac87d0ef116462708a848a9304140b244d78cb61f1a1eec31b0b510cee42482e110990ce628d8bc68657049c15f40a181961bea027c04f01410c56228832b127209ee19d832b1189097627184cf1309095e2718732835f2cc424d8b1c833b0884418834f1519053612b87da81eb1a5c1f38022819b1a54054c0af0ce9008e34b80cd0512008c7fa8671015228ac46c40cd80460a842f78697035e06742fd88d101c2255408b80f5029a008c15088d1035e0674070811701de19f430286290bde09742fd8955019a02a433182c4819b1d043f7879b01ea0384081869706260f740ab9147133a24e42358bfb019906be01182a10c52234418a827b0b2a3e240d7818c862b028430241af815e33a20d5c24f0485055e05781ec814324a405080b5041d053625f893907b1008e011869707cd008e2f785fb00450336397869f0fea) (q (ReplayFast.packedGroup 6 0x1fcc0488f231e4e0eec83e400d818e399405a80b7059e38846cd80b11e5a01dc0e5908f026204dc7548f2b01f204ac06184851e4a03547a3800c818f02c479680770e6e3b740bf8297016a02dc1678e2100f2366c01d80d91e36036c79480b11e5a0ff40e580c51b163be437680c7043e1ba412690a71e5e1fcc048811f1e4d030e07c90a2801b003479340b1a28202c479180db1e52366c0798f250186127479582af01ed030e0588f2301b63ca46cd80f31e4a01dc3338673016e02d425c82cf1c420f1c06140f3893212b446d40b181b63ca405883ff07f608c479740b1816e02d405880d31c420d2c6cd8f1b049603cc79581a702fa3b7409b87371cc9069e6cd803b00f201dc0e580c51eda362c09b82971cc903ce05880b7016a0d2c78d824b01a638846cd803b00ba01e424280770396031424c849d1e4a3aa40c087071eda04c43c08d8b1cca3d1c0d380f30ae23c9a03bc0f71b360e9c795807701b63ca41318f2311b604dc1578e651e4a12b471c426384c602c405b8077016a0d2c6cd83a71e56036c7948cd111b604dc7328e3901de12bc25684a70fca17941948f2484c701dc06d8f290776098a1d3c077016e15ac2a740c3816e036c79480c501861e548478d1b090a1be2194cf1b1df200fc85e83e084c70f0479383c71faa3c8a123c5b71b1501de06d8f29016e334479680770ab23cac06a8f25072a0904056836f0e1e3fca120c395093e125441440d5816a02dc79682cf1c42090479380d5016a02dc06d8f29059e388403c8d9b00ba036478d81cb048e084410f82171df23c641318f2f0a8a1eda123c0b5016e036c79482cf1c42366c1fe81cb018a473c3c5424181b63ca406c8f1b016a02dc1678e211b360ff40e582f9078209043f986f50de2423c3b78f470a760e9a120c0b50422087c10b83291df101de79680771e4a034c71080d9001a0ed4793400d9b3600ec06c8f1b001a036c79483fd0396031406a842b1a7e1e4c6c590a70f16084410b822a81ab036c79480b707760f1c06a411f87760f1c3e283011e45035683e8f22801b3cbc204807900c6036c79481cb018a0934218800d0f2100fe6cd8d8b007e3be203bcf2d00ee03547fe8f2681ab036c79483fd01aa1e543c990bb0eea318c204824d048e366c79781cb01b63ca406e8f2300820ef408f82f70dfa0c840fa87ba81ab072c06d8f29018a10ac1e08e2101aa47cc78d407780ee03de0698e2080ef036c7948f2d07fa072c062807900ee3aa402f8183048101de06d8f291e5a0ff40e580c5016e02d405886571b363c6c02e803b076a3c9c18384350f863b7407b83c500ed03de6cd80b11b1603dc6688c6f21fa1a5425084a91e56179409b8e64886b072c06d8f29018a1e442158431078e3cbc06e8f22876b366c01d8f1b01b63ca41fe81cb016a0f040508d3f0422085c6c58329992a3c62120c7830f22090421541cb81b63ca40e58f2b070e366a120c3bb07820ec479341cb8482036c05b83290bb2072a194c3290769102606c8f1a876b3cbc3668f2c8653036c794824118b23c8c13cc3831b35090606d87c084630374792422b84c63c62100c3930f71072e6cd8f290f820e0c61b8f22838710ec439414d829a21d44ca414d85c22112053c2c7073d008e1558022808b0fbc3e5400b8d7e0e041dd8211014e442c00581c3045616dc118919118d2447c1ce8ffd0d924224300915b076a16fc1008409008e05f4390400b814e442c1c0866d0cd2198433583bb042209e4194915b0b9217a4030800b0b7e02bc02283d322e2329c303820102fe0532053c66903960e0431481c90482029c005c00b015d0e062fc849286b314cc089879c867f298436342078992081a13cc5bb0d7a19d20d2c0e11b05025e36a809704f2069480d8830834b025c0d281e304f31b542c085f50a5e1e3413c863a812f1b542c086bf1086169c04b8373067a10d42b74097834a1b542c0852f0d8a210c2d380970bf20dcc19f83591afa0a821acc2891b050cfe1b985bb153e164c328409786e6069436a85810d7e210c2d381c9039a158419f89510c8a0ee42d78a9f015a0d642bb8293012e0e04494457786e62a7c3288033059214bc80441a58daa160429786bf1086169c34b84e50aee169c36a85810a5e191436281a51246145417d858314ae109a221c4430311160e33b85fb0e82290c87c41a58daa160429785a709ca06948c8457786e60cfc2b785af0b6e2a7c056835901c115be1b9833d0bfe176454f433f803600bc19f8651153d158621a84578b6e0cf221aca9f015a1944694868d0066115c25b8c4b02511006291856086cb20c40578021006600d47fe84a50bae190c10086cd1f9e18ca1adc4d512090d360e480f4864f0b1c049431196020b845a9430d8c2e29da0f1cb5d03b70b84586419f80c601fc200909083271b040ed411b894204b2088c0e10d260052038c05900a6235a037c533227e1ff422a89c6802b044c00a85330b3a1a5c8bb8aa70d2e044c0709177036a0a247e980150382260c01c82a7062644fc25f8aad0cea160c0c94015802a19bc2c186690ce2328c7e988ab022212fc08d831300e201bc0da81939f7a1a7a038c59d1012326200ac5bd0d2e00540c9843d0876067c0f180711fa6328c2b780e080e30c9c188836500e1078e00a86970b7a064c0cf84350746) (ReplayFast.packedGroup 6 0x224407a81b50d3e1fd487b834d051207340e28af3144a0a9c1368cf9000607ea079c12101e5047e08f8b41024317e407b411f89c62c1207bc121023e03da090cb0513ba01d459d8b4109c61a7c3f787f702421c540968313062e2c444248103027904b65a0867f1a1a2cfa090c4e30f362cec0238319035d047e163811f207e063208fc2c7160a277459d8047063201d46dd80fb858e1a3c144839f124a27da07bca8905c62bca079c0e1168103c6820915880971ef47428b3e8087010c0258d4081db161c3f440df877609fa06ec53109de2ec4089820513e1036621c81e481ab17e41f340c58d0e18bc06240cf856604b2063c619084d030e2fc80c2818b162c30b82870b95030e06180d907ce0622061c5ef0bf6188404a8442817f14a430f86dc81630cd419685fe815b44347df833c8143074c004409783420d42048c44b02f1023e62484b2811b1c5c7594077814e1a3c80e82890be6336c1be80771a5e07640bb88551fb901de61c82891a460af202eca950011014e2c2882c808f2dcc1708b1c808b0e3c8a8403f8a5a14bc272403b881e080200dcff10a9d00362ff8655048d00266cd800911b63cac09b8e6501de1f3c8274009801242c47944009811e00340c8800902e239946cd81371e56033c0b48edd02ea006c79283fb00c60034668856b0afa3cb4363817f00763c8c02987e307d208dc051803f1e3608cc85d87a31e3100ee00481691dba05c47328d9b026e3cac2b58f2d0afa155401d8f270a0e0d3a01dccd1001205d43638d9b019e05c473281691dba038c0ac801b1e4a0fec0318cef188a3c6200dc00900361f34732401b9b3604c475481371e56128400d8f23072a43f476e83830c922a3c1888f2708363cb4283853f069d006e004800d19a242047328131026e3aa479584a101860e34097872f1fe64542004c0090036236c6cd401b808e0024754805f1c42032c0068cd11b3604c473281891a2a02fc0ac81730ad615f476e86c71e5a039c1fe8c451e32096c117820a8013011c00d8f23001a33440048e3921fa39946cd813700763cac02284f909f614ac38d4045825600cc00e812f0d4618d468a85ad08c20d0a01dc0091c72399400d8f23026e0e5c79540098012413c732803b09423cac09b8d9a807738840048047025200ac04680cb1e4a018c8278e65008631bc76e815b0252037c018817d188a3c6412d80768013388400d8f23008e002404781591cca010c24280cb00f2108c6cd805d026e3cac2508497093a3c943e08f2d126646f47938087060200ec022818504a201643c1821b028d00ee0ac8e211cca010c34a8cd104b634840c280768013121400d8f231c42003404b8091010602140438edd1e323c9c84c8d9b0076032c21183ab00121bd4797908f01ba3c943e08f46812f3344181830520a9024602b8044808f006c7918e211b3600ec0478159008e3cac46d8387026e399471c904f01221214668847305fe3c9c8de8f248123023c00d8f231b36011c79581371cca059c76e88db1c72413c34a848500ae03bc1c381591c4200ec02e8f1b00f23344048838f1e4a46f4793808707de025c22884a712563cb453d91d702fe0eec3db90d91e5d025e0438f2519a212cc2f2832907763f52048c0910226255a023c01b1e46108c66880971d52011c1b987c105fe030c250836d025e1cbc7f94047811e05647108d9b00763c6c0238ef91b1603b485e91f4808f0284047801b1e46011c7938087060201642db880318c1011e04781591c42366c01d83c107f2011a050c0971d52023c0ac8e2100363c8c6cd803b0846334471c80ef209e015c24284a30942125c61c81a91e4a1f0425291bd1e4d025e047815900363c8c6cd81311cca059c76e817b08ee38846cd803b08460e5c04b8f250f820fec048833d0776011a04bcd9b00ba3c6c03c80dd0e763cbc77c8d8b2249024678d8e210b6e16cc77c8d8b04861b9a047c00d0311011e06591cf011d006e13c8e21078e0c4c211801b008e02341e380cb012205648e78896812302346cd805d078e032c2168791205602340658079084633440488f2f04b21e0c0c0817d1d5231ac76e4091896a0d1c2ba8096808f020c04280871dba3c641f682d11101006e6cd8e211e3602c43ba8d9b1e36388405890bb0dda07d4847805d078e011c1898079084602b4042801b0056021c78c8f2707da024410b82f7119e0314050831f1e4a13541ca8f2a81630f1c37a87950f160f843848211042e3be41158f2e815b3c6c6cd805d078e011c03c8cd1211e42ec3768d8b03ea024473280550162031479280ad209e38e434a80f3095212840d4897b04c102b602e8cd11d52236c1ca80c70f6e3cbc2a880ad06160a5c7cb40c78306048479684990621031673282f507f60d5403286f906421a2c22e84850b0a045c71c841502ce3aa43e48edd02f61edc2e640b19cca017401980df01de03c475488db1dba05ec3db8f2f0aa23c9417a83fb06aa019437c83210d16158c2e684150f9102466688103026e04c47958ea901223c941ca80c3094204ac01980fb1fe60db2048c6f9090a4074097408d87fe0ff479784b51e5901de03c820923220844797808d04b24472006c077016e02d416780d91c423c6c0068211042e3c640d88208801b003437a80b5016e0b3c7108d9b0076036c79480c518be))))) (q (q (q (ReplayFast.packedGroup 6 0xac4327823e8163017c2288289003e33ec34a801d00160d04058848105320af2058c01f051214cc2288cfb0016191c0c6405f803e0a242ea9058803f007422886bf089a0e7c02f801f0532120202fc01d08a21afc1cf82992352120200fc6690d2a0e7c1eb82b51759007602f89f500be02c42738c230512114400f847b0e720c94556905901ce00742cc8a6881cf308c00582890d2a114482c8625046d007e02f80b118461a5422886c50d7e007a058c4e71846002c144869508a244ac0bf8a29124244fc36286bf066604043428805046d017e14482a10c4a0a2401c828900be41640588685001605ec43785990bfd02c6144805f20b2002c0bd85970bfd017e058823b054a12142e486010b8a013402f8243006a0bcc46b90db194a057483b80e70e161b6c0ca8197086617a2121c2430d2a114422684bc84873fa4057423b8d0a0a2434a845108ee12e48ed82ff0836419c237801d88a200743b840b18d0a002c0bd82890d2a114409381af08ee015c11d87e50ee202c41a0423b815e0c047eb401f803e013a0d7c201035d08c62a9894d070622220d7c8570319002e1448cc70512002c82c862903921a14487400b815e002c31481c914e105ee11881af066a2ab40d78629046213a4144845120b20f0c2d8868502f506be11d8289222a13a434a80a7058e0ea445781ae847708c427482890d2a114436286bf0a6214cc23c90590fca08dc14785f700e211fa11bc59b1412007e00f844e846313a47c986c3203505fe1928a28804b11442408fc3013a38ec01290b11a2a05fc1f841018202007600e81270d2a08c41c78fee84630e5c00ec033003a04344ab401d803a1164093829100661a5411885c710da0e7c1e183e28463007422c8127052200cc01580310d2a08c47f782610d12106c2378cf884630b1c061914683bf464c66040cfa166033c33a41298726250a07cc0f9046e455440581288307077c32e818281f311448ac84b901f208c2094c1291e0508c622c8033003a08c465e423788a232f425c875d096d08ce2db88ea82530074094423191ba16b423f422f825208ae07c855c843f20440a54123929626241c2837f1e61036659582e11701008e01184bf0d2e048c10f80d904562e9443e834d134a280430c88ca8457030c06c821f0246008c118842709c608bc3ec822a8463087c271822f024612fc5d48705022601bc01382011fa60704348422b8c2e217206cc1230b2212fc271822f043e03641988ce708aa114c07a84cf121a0aaa10fc1230046087c2c884e3045e08ac26784270c361f645ec422b843e138c1178123099e1ad425f87410fde1ef45c282db013226a210fc615024612fc10f8feb04561d043f787bd013108ae10f86150046109c4d282d712c1087e0919163097e0c4c35b87fb045e0c5c12b412380462fdc17789070c2a109c34b915d05a62baa06cc4cf182d008e10f822b0246146c06c84bf0046133c5ec86cb0b71087e10f802301b21c14271822f899e0c42115c0d9097e087c011822b0e0a21f43a1422b81b212fc011887d0246146c42e4123845612fc011867f0d361fbc3de87ed01b2145433b822f02463a141418c9a845f133c606422b81b2008c14284cf181503668af851b140a08ac10f8515097e1a5c48383d90c4e0cbc2f880d884572fdc115845f22c508ae11584cf06722fc2115c023043e12fc115809d0a0908ae1158a5d0cfe0b7a115c21f097e1a0c68683130ff5008e10f84bf004608bc11584c10d0608c468683130d2e1fec27f423197fe14744cf422f899e087c11785290a3a2f4c27187d9062108be10f89a30a3622d43ec825c804712fc267822b045e268c4d3851b004622d2117c22b0a5214745e98023181508ae51c8998804702f460791ad08aa008a10fc21f1fd6053411584bf099e302428d883513fd08ae34b85170bd5087e10f84c70e22132c3b08813137218bc2fa877e843f155c02584cf05c22dfa10dce991b7d085e0e4829a841311441df4203858e17f4274809284033f4c1ac41fd8d1a0a543f2827704063c1a064cc7901a203246a341dd8a561a4424141d98c361ef4292831b0b3e163a03bc2c700ed073629e8b708397199422883270d6102665d88b350b72044c1498098838b0b1c1be41b186560a6a0d7c4510352260200cc4ef0031069e31383ca832704141ad41898dc208ea0c1c52508d1010e29989e0807b00f402140cf81f2033a099c02d0265048e30a812282ff18ac4d5417b86620c520bcc6230a1105de1448bc482eb0e0423240e581ca40b20b9c05912a1056e02c894e828f13540ef831b1b5104b64f282e113a9048630a865e823f2c1c1708b5681ef283457140918f361ea404840f3865a10e43ef90370325012e0258af2817f0b7405f40a1952a0282025c04b01ee2d02025c0e100962cec2fd80f28097277407b8b410e821fe43b687f70e2a1fbc3cd828901e6012c0da81b9144a0a84081811f12ca07f414081f5027a13846118960823f03cc5d88047029a138408e811f08d5012e07b8b410e82012c3f7411f86263a6c58840f78bfa03ce4ee8121168203cc531811f167a1a0434c87f90eda03dc07a81c915e643c4512411f8bde03da079c12116822c144ee811f01e62cf434086990fea43dc07b834d01ea2bcc51281b504da0772079c0f302422d044ee811f01ee) (ReplayFast.packedGroup 6 0x1874069401b8036000406282e3108d0316018800100360b6c002807b00f20b1c06288610c1624e46818859097e216c2938162818b000400d803100f601fc64e8723201a322c42f401b818a006c1718822818b00c416d807b00f201f413680c5044a1acc0b087290ed643c2062c5a30ed243c200dc01b036a0ea4002401b800a1a3c01882db00f201f416382890bf217cc44a801b0c3a161487685a0803701e403e883904da088c3a9873f200a07da000c12900f601fc0188001116e244400d8047018a1c8c80685131206001c1718876818b04a400080311222147464788b68037244445b82db00f601fc03c844b0a210006018807b00fe01e406287d70faa1cac3b981350a3a321c2898c8d000a1b4c0008177115a006c45840c5800a1b4c0a980c500f601fc48b851d190e144c28788fb121614e400383d4818b01fc03e80c482a7001403f807d0ee6030c0a980c58c2203120a9c00102ee230448b891f05b6147433c87190c3607b4477401b8a56006a094c03102520b5c16d887a8253148c03d807f00f204a409bc8b30f4e322a094cc9d02521c8a069c5f9117502b617088988063000440c82e1103500060008005913e0b844634001800202b416380ad000a01ec03f80791c7a00c477740ad815a034c171886881a70b84056c87b05d221aa051cc8b116500162b68004806305b483d4005800a05a401880d3014602b2069c2e318ed02b643582e110d1028e03c807d058e38a2018c17b000b00c4002820b041a030456c400580f601f477480ad00fa01ec7758005123a18bc062400580f601f436f8031000a3b9465285591dce034c09b918107be028c0108878826f01ec03e86ad1dc102b63688031015903162f98894815b106436f8ca501a646041ef80a300420eca018c0ad006201fc03c87e718da05ac66d4031806202b40a9807900fa3194886807d00f21b7c81e8e051c620ec40628797091e04da0a9d17102f600c4056807b00f2386c3668e1c806302b42b68fe700fe01e463687e7205e34042bc80310cea153c03c807f00fa38b4060841f08360fd444a8c7103ce389209bc8b105c22212056c0ad194a1b442b3814d013a04dc09487990f62054c47388b3111623d4169867b0e02186c2fc891282a71b440b3887b115a0ba4225815310d5059e29e82e10a02220a09bc8b705c2012a094c129026b22cc170888a8253403403d807f1915031681e83b10d1a15e425e40ad82de02b2000c52f000202b666d809780fe01e403e8ca5012e31940bd8c6c812f418c652400180f201f40008ca521be0ab2000ccd30bfa188c056852f000213b419382a3053a0a341324001815a334c309807b00fa16540ca8137000205a40948cef1dce3b8c1c28d788003334c05686130b2a065409b852f00f201f40008187026a025c0cb85f3043e06a444a83491056031442041378b660cf209ac07900fa34ec09b8e2e825301ec03f8ef71b0204dc72f40ad99a604a4056813502e20f6c0b387e6815b04a4089852f015904a6089810319a6184c094914902fe05b40ca81af035219340cb41af903e20ac417882505b2149426c82b6835306a403a80790c9625220d4c07f00f201f41d88e2d1a8a15fc0f98e24832f01fc03c8e331c6e34f41bc83b11c69065603c807d114a214409688d3119a0b6413691c5079105fe8a4812900f601e403e817f1c1e1f9c7098d35030e15fc1d880971c1a3854708837903e604b20bfd149049d04a62fb84f3026a10e4371839b02ce1f34094841b0fce0d741d141358da613cc80d824f02ce01ec03c8e191a6a413c09a8e0282f7376c8174177a0a2329206fc07900fa0b743bc402b805600cc549820481bb0b4c02540b181621874108869701be1d043f787bd02ee14cc2ce811322ee06d42d483130b7203743be41778162037c085c5330422167434b8113154e45da06fc61d0cfe084417d87c71e820b847b840b181620b643a780b105aa0b644e980df01621a7c3f787bd042223fc2fa888e81bf053430e869701be219426840df829a187434f87ef102e02c416c80df1f4a2ba43f7814d0c3a412c5bc40df825a412c4f440b18cfe053430e87c6811f037c0da808f0c36042c05882dd0e6502c608580df036a023c058893112ee0b64136874104521fba058c0df036a186c29080b08217023c30d810b128219fc29082fb0f8d042e30d80df036a14a4058c2fb09ad023e0478a3b05c2289a047c61f077626d427a405f8c46438a012c05f001606bc7898025015e2ee202fcfc3004b063400fc113000e038429991151b050076315809d1a2a2fac3a5903a8037286c00590ab06bd002e4fa82450016001c0e0801b064a21bc8a788de8017006c199832511ee119c47b800b000e410400d84e708a20e3c8ac868d0591006e3c789008017139c08a81770535001e144800b003a001c611801b064a398c00e82890016001c00d869508a206a42738aa3046a049c02c83251fe210bc82c854f1f860a6434a85d50579006e273869508a2215c4808a290d7e01540d4801b14120d740478fcd0735006e2738451046a10bc67d81270035001e005800702f617fa003c01d038e017c0bf800710da0a6400e40078512007c82c8695003a11440d480b102fe049c012802b20a2001a012c02b0c5614c40858025091905fe00f80b10c5614c4144880501cf)) (q (ReplayFast.packedGroup 6 0x61405481f30e3a004c3df40a99292262c6e88de11b5a0f1c2d540a397ce099a046c02d008a0b1c015407d8cca1a5491684f880e700b4163917680b3003c017814b008a10f4007802f0296015c21b804480af003c01786030c02015c1bb863080af0114007802f0af6175a022c02d058e003c022800f005a0b1c02b86bf01ca18c202bc18d00ae003c017814b0fa614d410f4057805a0b1c007804589f613f44de818c805b003c01785652162116a015c0c30bfd003e02b85ef00ae1a4c022802f051200ac016839f053e09dc238800f0ce900b6017804500ae00ac16382890d260ad402c87e500fa01cc016407d8c463c1c8bb4073851200bc02280570056326434982b500b2293c15084790d8d00b64ab82a080571a4c01582b5005a016633483d7235100b601582c70532016434982890fca08cc039808d005a14c40f686411e3e073c03e87ea805701643498289073e1f9411985d100563c7c016803680fb001c27d405780ae17e403e4097a2520a82046c0590119015e2ff82c70da203ec375837c808b0114163805700ff17fc03ec0c300d302540c6405780fa01a404b81090512326402b869300fe17bc13b407f851219ac03f91ba812f025c2f78a44812f015c3498289021a11c4162807f8d260a240f085d5094a02a203ec26f00d3011416380690d262722034c045058e272402c82890b6e01a449689f702b602ba034c5b7008a016414c82c7005e46ac144802d00fa084400381c1007201a42b885df0602455423f83bb07a63fa427d91bb03da170c23785bf0c0e442c1fb8419043233d40658d5480fb01641448421058901a602285b7005a0a6414481c100d24554057858c80d30a2401c82c7000e224c0ab84fa805b016401680870e92073c05785310c56039a022c289008a1a4c15f404585120afc34789c9238500be022803306160084144802f006a0c1c057863f06121dc41b780b718921a3c2ff80c3032101164078289008a19241b680af0bc2174c3894045808a0b1c03483670bfe02543c6406986d611bc1448ff3095217848dd4045901e0a241cf804500d20a242ff836d06d602ec0d84069901e0a2436885f320360db425082be808b3fcc2e985e10c6a3a3c254812a80831b4c27881cb19cd00e601c82a68027004c201840707fa102c0208ed51da6025c76c4041880e0ff40208f7b1f32011425484b107fa100c7d1840b1f56000c06f4045880e0ff47cc84031f46102c9028faa8083000c20183fd07ee010403484a1008a0dbc1b48c211ef2179c2f180a280d3000c20383fd08160fdc7b98f9d141e01a432d807d01a6464a03ec003019e1a9c164406980060acc15c8fb28083101c1fe83f700d20e547b985f5008243f477a812f054a0ad40a18f391e9a0bb40f986451eb1010650783fd080e000c05583f70082196c3d691928083128c24b837300060a9415a82b302863ce48c98e7f1e9a0e5c7c180410ffe07c40568f1080d3101c1fe840b072a3e72009c40707fa102c03480131db23eac610807d1f39004e03480030806101c20583f7002642c47d48f7f1f420c1c03f86491ff212a4069830f0ce901fe06d84410321004e034807f080e102c76d8ed10722004c09640698c8601a2056c5af1411028e62580ce80d3000c201840707fa0fdc29c80ad00d2028c7b98f99141e031424b84a301bd028e0018d13014643cc25084b11ef6037e069865b0ce9034e15987ac81473de40518fa280d3000c0698c571f4612842f385e300d1034e00180d31ef63e642f385e300d2178c2548c55056608ba069c0030bb23dcc062865b045603fa062c65b025e29d409540ad9daa3b4c04bc0971d95028e25083710066312c08d407f8806101c1fe826d00fe19143218f5f1ec63d6404bc3070aa101fe201840707fa102c03f8f651ed23adc7b08f5d060e0e4461a407f880e0ff420583f70caa3b647d58c211f3a0e5418382c280fb0e54022c4a10c91004e02280131db235cc1c380a31db501160098ed9008a01fc763404580263b6465083731ae60e1c76d80450ba6025c7f98f9708da13e2009c0ad1d8e0e2c2f98373015a3b1c20787350026328475f82c923620dcc0568ec700fa3b6c2078f671d5e35cc39d8ea503e22642056c3731ae60e1476d807d80fa028e3578ebe80fb328403e8097a03e3afa022cca106e60114763809706d60c2c6b9836f06120e1476d8ebf0d5e41541644097881e3b6403fc3831ae501166508373186e01141c58d7301763b641c38edb1d7e1abc16485ff0b5a030c8c3827b09f901f620782410bb901ee005807b0a7241bc5e5407b828a002c03d854d02ba2ee203dc14502b232dc5dc818c80f313ac2d3403185b2014a008c09100221ecc2ad401b8c320d4a002c313040100060188001003602b400240318002001401887410fde1c9448f80c3123a327406a881c806300043e880010062225403d807f00fa01e42f788ed0e82185c3f7860f0f5219747da891280f3000401888950bde333404b862300f601fc3d48913190e322c47c8ce9123500c603f807d0c21001600280c311760004460801b8e8232446494005916e000403d807f0e821fbc3d480a2800301ec03f8079000200c400d884b05ba001445b8523026d0016002801b104a00044258031018603142f988bb112a037c87588fe818b006c000884b000a) (q (ReplayFast.packedGroup 6 0x1fbc3de8e85036a0214686802d09ca2ec4043831b05c22d8a043c2e100550216070867f0d361fbc3de8e85036a0a2430a879b005a02142728bb10542040c58781831635021633f869b0fde1ef47428587208a02140908a23219e06b44ed408592c6020e33f869b0fde1ef474281b5005a19dc0ac84e5010614542138fe105b62bc2041c6230876182431785f51719020649d899280ff023c5dd407d94fa084c30e8a5280f70a94070407783fa0c9a00ac781002901ce036806880231354008406d813a0e642824019919201dc31c897f00322e5c782806d16da14c41968c23170e2884044807314821e740818ce5155101ce0368b6d18462e1c03b8019172e25fc2fd8b9d0cf218748df87b3155101b603b897f0bf62e7433c89f300da29040dc80fd03fe2e8a036c5fb173a00645cb80770c7203a43d9897f00162aa45c3401980ee25fc464807300f62904036801880f717ec5ce8b6d12fe27cc0dc808b0d6e0c4c46c8b6d17462a6c2c383ce80ef2324089807709de00641ab806e80ef27d45c381130a662e5c7f2813f040e2e42039c4ef12fe035c079806d82aa01ec5c84069801e360a033c1b9124d018633589b7015d004629e80108003150c0004059801e20c202bc541173501560158519146d011601582550292118a006c51d0e0500260e485fb0bf218a40048685034e003c1648216801317ec00785f9059218a406185ef0bf60024692833703d623cc85a8c1e801317ec06180f50bf217bc022800901ee01540048b4b03a600345598abd084a086a02ac0f50bf2274417189f2808b17e4223403f97060b84596402b805e011c0e6803f16f600bc3a7802b16ee00fc5bd802f008e053434387b4807f218c01ec5fd001d00be0618b7500562ddc01e8b7b005e18943a087ef208a01140da803f005a11045bc871f0c2a29dc3048bc8808b00f45bd87410fde1ef40618b751d0a2de201ec9e9005e18940618b750daa00ac5bb85fd16a201d401e84ed0d1a003c54b81d300aa07e40da805719c20114057803505fe25f40f4884d1b39015e0078aa10df60a841df89570cd6048c0a586c707ca062202ac61516f1011667086d506d630fc84680c123b2196201ec9e90bfa00ac5bb81c50126028454b402f805e003c8be402f818600bc2fe8b7a805f2dd4519861d00562ddc41389e8805b003c070402b8be62dec07080298bea003a00bc5fb001d0006000806c802b000438340138002005a007c289001e00ac188802f1f621fbc3de8029069a047c00986d5002a06d47428362802b18941888fb10fee1c5401182a1007e040c36380030279004e00982c7005e00a41a685ff001e047c015802306221a0c14483630c2a44bc0da82a10206005477d86e503ae044441d40158052004c163802f069a003c08f85ff0d26053400a818c8053003c009802f058e00b40148069023d00b600780c3023e066c1d6802b005e008c007812d1f4a06e40168b5a805f003c00982c703c500ae0078045007a011401781b5001e00ac08f85870c2a004c1638d4d03b50116007802b023e004c163812d16ba2d6c3a0867f0c2a1fbc7518d0d0f7a4114517800716a2041c5a7812103ae45bc4b6402f801e00bc01ec2e1161500be00982c70056003c08f812d0c2a161c01e826904da0b845868a1d1a9a1d043128007047a07bc0fa87ef15fe442c3ee811d09b6368c4ad8afd02ea00ba01ec00f00260b1c144803d05020b84586895b19320a8457f81030e4e2c0a01ec013058e003c3b387f10e82078a015c5ef00260b1c03f401385120a6c00980552039004e01581a30772003c022812d007a17fc69181e71a4a02540e480b503c6027c3a087f90eda0eb40098412807b1a4c14482bf007a38e414e403d808a003c144869500ae0a6c81f839f046601640428081010e21fc45388e1007a23546958ec505a619fc26d81d50f56349a02cc02b0512015c14d81a3073e4074084810f008a18fc48c85d50bfd015e34a802b008a407402b88d1000e30e42ff81c70baa0e7c4c34057801e00f480e802b05123304093839f0536015448c8420807b04b4041808510fe229c4298a0304da00f2015c2890f960a24022805700561a4c15e4057a03a06340228289118a1432022c04500ae001c03b405785121a3c14e82c10da21a3c14482bf0d1e1ac40228c39073e0a2414e805501de38e4681800703be125c08b85d507c6361c05a80c1088a189444640458bf21a3c14488bd057900f677682d11e8900be27d800709f900b6007812d0e8235343fc85870eda43c4526402981620eb2009d0f1031d003e0228059001e15cc02b8810801f016402b80450daa00f401682c7001e00bc02280130532030c2ff805703da08c402c84bf0512184c31e86250c9a3c7c4a3806109ca00a427c912701661eac77d821d06750186007802f005a0b1c00982990c4a01140618231148e2d1c0dc89288027015c02c8045002612ea01ec5750d8d004e046802d00e6016402b8045001e00bc36086c5018618f440886250c9a3c7c43389470472032400982b50afe46ac26f856b0496060401e82a90d9a04c40544013800201cc017800f008a023406180570d8a1b0401682c70c7a3c7c11c88110c9a251c0648867007a18942de805900fa12fc15285ed00ce19bc0308249245a13e42b582a9097a028c08c8c950d9a) (ReplayFast.packedGroup 6 0x41aa022c3231d350086010803500920a2415081c312a900760708289001a1d043f787bd003a3a140da82a1208a18542c38e4f062604ec016804910e2040c377814d0002109c393883e803b00b403584390a5a003402480e100aa007402e809b0c56011443883ea808b00043a087ef0f360034189804d0046126c02282e1164501ae006802d003a063202ec02d0092003431580e100aa007402e88d700d605440c6406b801a071c0da87410fde1e6c3de8313009a16942d480230cba1acc231806596460b845bc401d80da007202ac00d0e821fbc3de862b0d0a06d4742889b05c2230a026c101022e1832006c00d009a0244666807b0cee019420880550e0501960268091199a01ec33b80810e060b8441b404d81221d043fc876d199a1ef403d80b1005a0dcc220804d013201ac87882e11cf50136058861d03da00040268e4f206201fc503404d877602c42aa861d06261bbc1ce86070d920fec17a84290f2a423c3ba835519d6013403f80648123025408580010b3a295c3a087f100f619dc048805b01320b8450f409d8a6632640898aa68133167401680e10e820a243f787bd010a00ac0ec89e7146246e45b54093805a02167e980848103185430e859d07e629b2006c07b005a0264024808101261d043f78677001a0002049c59d14ad0206016809900921674049861b0101024e33b807b0e821fc404c802d0092027404982e112b9027653c809312dd026603d859d0002026428e809d14da109a04ec51d0e821fbc03d867700d6003430a83f281331d043f7807b013202746d782e112690276170895e813320046d78936812b012401640939b220002048cc2d1b22295203fc519084d01ee03f8aed00f61d043f782890cfe1ef404882a102061a740004091836a3a1451f408f91fa0bf482a407b80f6284203fc59d005a0124047807f1762044c27b408f8cfe00b4277802d0d6a1a6c3f787bd01320bea046c61b07b90216277807c810700d4099407d822616e4013913f00de11f457b878680c3112c28f827480bb070433e405182960e6c02c403f80a20184028805d0be600fa02ec9eb03a616f4152805101720172030c03d153101465c3869700c21d043f7807d17020144015915d087e2d8457780010a32205c0488a3480a301f40288b8080fb0354030405180c200b45d881b50e821fbc3de805080c325cc030802b0cfe35bc0004061805a25cc02484e516c21d043f787bd0fe206d433b80bf146a0d345c080519d0a2e12024c5fd034a10ec024862b065a308c298805103ca13bc657818c80a30124298832d195e02ac0c640498a6202840308a2102820e8c2fd80b700a201245d88f80809314c40508a21028217ec03083a3016e0144196804880a30814028809f022627c2030c6f7206e288201cc6730071000603080012069018617082e3150e000601e80ad0002020c0304001815a01f40308001011a023c04280c3012a0dd40a6408d80020f9c599407d815202b4030834d010601840468b3280ef0c4c18b86b700b101c6007809280c32ce41708b9080830c6402c4001800217f4020400180022e4400082e116710106000804100d1013e0dc8e788083003c03e804114ce2b5a020c041009e016403a807112ea2004030802a80e30164020804f00ea003c171895317562b04030c31909b2152a027c00f13da0b8c4e64041801e01f4020820301261a94030818d001e024c42b80771f8501062f986d1009e003c02c807d0dd6063402084f1130a0dec21e8655101644dc0f48d8b1389013e1228625001e01f402781c100e221bc1b2809d08ea0d8204ec00f00fa013c0e0807110de0d9414b809d0d861a844c0409da0021b1a038c07d009e071c0e082a709120632027c07105460a6c08a866d0516122c02780bd0d52286a027c29b0516013c1514071a082003c10180930d4a1aac0e5915900c2286c04e8071125d027608a82950b6a2424624909280e3410440582ff00e200da03ec0010bf217ec0078adb05c62e42000c0e1001e17ec3a087ef0002027404280a900fa36ba054ca2305c228da051c5fb005901f603e800101c2003c05180b10142257c170880080fb01f427281b50152198c06189ad1d2600b42fa80b2815301f404e842680fb00b400085fb00f9000600080a90c2a02b659b82e1171d0006070800f0002027421380ad107a1f644af40ad81c20274213851501521d043f787bd001e000405a85f5015902d627281bd11c502b622086250fb202b4304862f122902ce4a289ae815b02744d8916f17fd02ae00784390c560ac4349828909de07743029029065a078433580eb0a0502a61a68084800303841a68001010b021459940018e821fdc3bb80a90002001c05582e100962aa45934001815202740a684270c3602ac170804b1636041400040ab85c2258a000c7410ff21db43fb87770fde1c9400783730cfe0b847648165110e276c58d82f11de21b5c0be80cb04d60002054c7410fee1ddc38a87ef0f361c941528211013a02a40a68975171200ac2698b8908022aa4082904d02be059409c87a118bd02a63a087f70eee001c4ba8b8915522df2051c745102a213a050c0f306ad02760c58198811f0b54063408d810602161708b8a810718540418085011a023c1708974811f19fc34d87ef0f7a3a14822812105c2433a046c67f0d36)))) (q (q (ReplayFast.packedGroup 6 0x2d604f90a0814f029c06a87e0814f026c04980a70a4a0382054c2e100a9029e01d80ad0e061d94053804d21e20202053c0a705c2016a053c03b015a0b8403c80db012f06e418d800a803f0b8400f406d8c3602f201dc03b00a3000c30a8056807717ec03440378bea0102005c0ed00ad001e00580070349009604f87e8801717f42f984e9000e1a34005820908a2009417f8036804b13a400385f30d1a002c1048ce1015e043408a86f308a23e4c81386c50d861bac14c829518921ee401d802503420142005c00b0be601b2005d1150d7e13a465e85f90d1a001c228800b071e44a4078406d89d21e2465e85f90d1a001c07c4037a09e2922012c685121200da003c0170d2a001c228806d022a025c0018007001e27d4228869500da045404b809908a2001c34a828900da003c08a810d012e012404a80b5004a10bc2e0909701990096058867913ea027c36e8785004a24041898e56812f029c40483a880db1a5400384510512003c8958a290d7e025a023c0010a6a14bc29980d9008e02a4170802b00f201b403f40a9808e036429780010a6614d402a804b005e01b633d806189aa0182023c0d90a5e000429985350a7a01b4025804701aa02a400140d98a5e000406e853d0a5e037429985350002037c02a802f01aa000c18d80d881bf036c29a82d300f214cc015852f01ba000418d84d509ba0e8402b40dd81ba01fa062c0c50096036626a80d8818b0b4c1658a5900fd02a6000844b0a5e19e4054853d01c902a67e28056804b02c405480b10a2a028401280df0c36031418d8a7281bf0094073852d01bd039e01286bf0d861b140738c2b01bd039e01280e701d30b8401140e780020094049819301cb0b8403f40c5818a14ac04940c58c360eec05085150a6e29cc062803185c20062012c0010162008401285310a5a00bc0c9804a804b007c28a80810062013401080a10cf2167402a861b05761c640178777004a14ac0478aa9009502a62c28515000214d4297853301c202a40258147005d02a6070861b01ca01fc05482d314e503962c281470125038602a80df85c201e206dc3e7000503668878500807f01fc7d6803e81af0134045805481a7145c28d806c80b30e2402c407580ea0162067c4d900b1032e26680588193131402c407d90fa01f2042c5fb0109028e29182db02c90076878801c813f028c04f80c7809201a2062c31700b102fe3778ffd153902f6004800280a3196420e8050817712fc682406b801e228a02bc05705c201aa001c003168d01ce001807280d3000c03440198006006205cc00322e902de0018832816b000c45040b38006291a058c003169502b600189288157000c4d940a9800625c2051c003132d02860018638813f000c478409b8006286204cc00305d50256001877a8127000c8d2409180063d6a047c003165d02360018c148103000c57d407f80062e5a03dc00317a101e60018b6c80db000c5f4406b80062e8a032c0031549017e0018aca80bb000c532405b8006290202bc003169901560018b16809b000c516404580062a42017c003164900b6001889c8047000c4bf4021800625aa00fc00313c5007600189fc801b000c4f940059342000e051801f003a000c01684e5000219fc0028049001a259c6b78b1e801b000433f800505c200bc6b78978800700740028ba9000200340da802d000626b4213804d0041000e36a87410fda20343fa90f7000a07b400181fb04d2017c31688131f2a14e403c80d8803f007c02580050045007e00f850b0001007e00e800512ce00141708978803b00143a087ef208a00040228b45003a2c4c1d0830d005a17d45a1401d808a007c000801d00da00b200ec7410fe2001433b88e9003a364403f8b13012a2c7a022c01f008a001400087410fde19dc016806d0126266c026870305a600bc5cd8b67059a18bc5cc404d800a0b8402b4045800a00044748045009a0b84536404d805a012403f8086808b1d043f880050cee295c0498d9100fe2f3200fc005003e012c011c2e11725008620b8b44803f00043a087f70eee333c00284bf0046405c601401d968a1864513400d814600144f782e113bd00163a087ef0f7a007400284e5036a3a143f88001003e19dc4b4805a800b00140da8044800b007c3a08021001a1fbc3de861b000a16a2022c04509860082022c0e10042007c30d87410fde1ef40168045003a13940da85a9062632c40c640458a662ec45d7903e803f0114010801d001a013400f811116c22da43a087ed101a2dac00085470d9d013600e84e5036a1d043f787bd1d0a2dac022c01d0fb61d043f787bd004200740068e4f1d0a0c4c0da820109c9008607087410fde1ef401081b5008a0234742801d100d01163a087ef0f7a00840da8e8500c90086016800d003a0a2415080210206000402287410fee1ddc3f7879b0e5a15a46678046808b1674006801d09ca0a2415080210c4a01140818001009a1d043fa875b0fde1e6c3de87f10cee186c0c18d910056011c169827300aa09f414482a10c4a194c32a8a17041e00d40d98b19068a023a02ac5f503a22c8c2068b20809b189414481ab0541011635d86bf1a1e0cfa010c4e50c4a32b405783b7006a05c457c401d81c20034315802d051200740108045031a0c8c0198bb703da05e4377909f0cc213ac1d788a922d2) (ReplayFast.packedGroup 5 0x44b402b4013800a003410881bf000e00260048070802306fc0038070801300145d882050011003604f80030cf20014003800b001a0284008808f00aa01b4380900d0002446c02b401180d200c4002400d816600340338022801b002c04a8099013e000c33c800d00f21ae43b6801c801b002c04a8099013e018c0018679000a001c045800d00ee1bfc35c87010eb21db4395900d00220f341fd816102fa0004724803f0df20b9417882710029004600186790132027c0058095000a003403b87030f661ae4395808b077a0584000855f028a012a006c00b012a026404f80030116018c33c86b900f60f44092876d0e560fec17c816102ca05f40718011037606dc009801705e2003200bc24b01a2067a008c6790dfe1d341e880fd080a1fa465480d10b1208b2005c0c70009002600285fb00922ec40218b3505260272002c03b000a002400187e1001600bc040802d0022027c05080210e061c0438c87b3201a1ca43b180170626010418d831d00aa041410880010ad212fc00d80bf0095006e0518d7f05ca0b9c0a7855e802f00ec37f874d1cae02c4171802900890046002800b005e00243f0803b002e053400080170096006c00880548037005c025800900060c6c29e80c500c1005e0048003090e01cc02a831b015e0edc180860080170014312803b0016003c1448017008e006c36a848700e6110445f801f0b0213ac0578cc3076e03042fa80350066079c835401fa12e02ba00dc017000200140048003029a0b84015807f09aa0044667807922261eca00bc0e9000a00243f080010076021c082825280170ba41708064800b009400b80c30fc2001400d809b0076000400585190125002e0618003087a14b431186ff0b46007c0dc8f771d0e002a012c0bd0035005e00d80bd0036007c00d814d007642a433d87e105c6005c02f401b813600ec02d802b0cf6009400180c3029a1c043a385ef0162015c00d81ff01010096006802b00b6026c01d81b900ae161c02e809f004a014c01b405d800a026c02b805d0112016c04081ff001a06e40158623007614d404b80a58a32000204bc0570ebe002c1ce910880bb016c00681b9005600ec04081ff044e1d4c3c288ff195200de01b80b0800b00ec05680a7013e026405280030fc2001402e8079012e016a03dc1b900150176053805d00cf0b84010405d8076029c04c809f014a1f840568003017a1ae43ab82e101ae3dda002c07b00ba00ac0338004814b029c04c80ad0076030c066805d005602dc13680b520560292066c0a7015a00ec066807900b6008c0458023013e026433d87190e521522066c0990cf602d405ec2e10099)) (q (ReplayFast.packedGroup 4 0x16f40ce8585029a218c020844908c61e7c3a687550eb6169402c81f10b9d00362f98a8c801300042fe8001001a002468186d3044227141cf80cb00ea37042788863000a47840208dbb02e63ee422b400d80021b4c80d84f3001d002600086d3001213cc1d24009800217cc0008d03001213c401389850017003c4e2819d00ea36f2004c001001e340c43189c5033a01d46de91511b7601042fc91e0800b17e400040038bfa000600280070002000c7fa85fb04be28ac038821680070004061818d000a00042fd80108003004c006809b00a20004034800b0012000c33c8005000e021408980d3012201bc38084bf01761e94248808c8027005c006c0030cf2004c0508051013e1c048068001001a00542a3870d00ad005e034800b000a02140028fd3000e0004048854d0a6601a400580090226080403e838d1d1a1cc46eb81311d9d0056009800b0151004e034800500320202006c005000e0b840474009801a00140038013001206fa009c013000a00340018201062600540248bb1010a00640da82d30002015c05580d301d90056006800502263f4c0418039227e001c27d806b0019004e009800d0006013400a800f114600140898fd3010600e489f800709f5005600282010626044c299800700922ec40428055036a02e47f2813f0002) (q (ReplayFast.packedGroup 3 0x600e8000801b006c00b800b138a001400582e313f6002c0208075019e003425580a50a960854007801d801218c200dc01b002f002c00b401b8016001400a89c5000e01d4067801180123732003c007002100660038a44802f001c431400f801e361a00ac0070679004e003802a801b40c439e804e800f001c006401190c601048f04001a21a0002007c6d10001002600086af00110036004800300e1002e01e80008013000401e80010bf20004006800100060e7c8f089c500121b44005800710c6010403a8dbb067a188c7e3818c801716f400191e1138a0024007800b22a20dbc45c8ffa801f08843458a810192) (ReplayFast.packedGroup 1 0x6003400980050016271400380cf00ea004400a8001042a006408280091ab5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33573 : (runProg 6 (evenMask 217) (s33573,get4 s33573 0) p33573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h63 h64 h68 h76 h79 h80 h84 h90 h93 h94 h96 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,(R (R Z5149 u84 84) u109 109),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5766 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2723,Z6900,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5420 u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2187 u122 122),Z6144,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),Z7147,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z5523 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2299,Z6524,Z2299,Z2299⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4991,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1829,(R Z5619 u96 96),Z1829,Z1829⟩,⟨Z2501,(R Z6773 u68 68),Z2501,Z2501⟩,⟨Z3651,Z7797,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1089,(R Z5225 u93 93),Z1089,Z1089⟩,⟨Z2024,(R Z5858 u117 117),Z2024,Z2024⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6961 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z295,(R Z4416 u93 93),Z295,Z295⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5438 u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2224,Z6232,Z2224,Z2224⟩,⟨(R u116 Z3102 116),Z7204,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u12 Z500 12),Z4686,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1735,(R Z5546 u93 93),Z1735,Z1735⟩,⟨(R u62 Z2362 62),Z6656,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,Z7584,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z830 1),Z5019,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z5645 u96 96),Z1879,Z1879⟩,⟨(R Z2582 u52 52),(R Z6813 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3713,Z7829,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4175 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),(R Z5245 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2073 120),(R Z5968 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7000 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4455 u96 96) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,(R Z5465 u109 109),Z1391,Z1391⟩,⟨Z2245,(R Z6364 u28 28),Z2245,Z2245⟩,⟨(R u126 Z3201 126),Z7265,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z603,Z4930,Z603,Z603⟩,⟨Z1761,(R Z5570 u93 93),Z1761,Z1761⟩,⟨Z2408,(R Z6723 u68 68),Z2408,Z2408⟩,⟨Z3512,Z7623,Z3512,Z3512⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z5060 u84 84) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨Z2629,(R (R Z6844 u28 28) u68 68),Z2629,Z2629⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R u121 Z2954 121),Z7088,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5490 u117 117),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u12 Z2261 12),Z6452,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3326,(R Z7333 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z676 u16 16),(R Z4970 u93 93),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1797,(R Z5599 u96 96),Z1797,Z1797⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6750 u68 68),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3609,Z7722,Z3609,Z3609⟩⟩,⟨⟨Z958,(R (R (R Z5111 u84 84) u93 93) u117 117),Z958,Z958⟩,⟨Z1961,(R (R Z5728 u109 109) u117 117),Z1961,Z1961⟩,⟨(R u116 Z2649 116),(R Z6877 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1072 u117 117),(R Z5155 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5789 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2740 u61 61),Z6910,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z247,(R (R Z4390 u93 93) u109 109),Z247,Z247⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5424 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2196,Z6168,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7153,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z472 90),Z4603,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1700 65),(R Z5527 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2313,(R Z6552 u28 28),Z2313,Z2313⟩,⟨Z3422,Z7518,Z3422,Z3422⟩⟩,⟨⟨(R (R u80 (R (R Z805 u76 76) u79 79) 80) u96 96),Z4995,(R (R u80 (R (R Z805 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z805 u76 76) u79 79) 80) u96 96)⟩,⟨(R Z1842 u52 52),(R (R Z5625 u96 96) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2516 57),(R Z6795 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3668,Z7802,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4146 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z5230 u93 93),Z1102,Z1102⟩,⟨(R Z2051 u56 56),Z5898,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u126 Z2816 126),(R Z6972 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4426 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1355,Z5444,Z1355,Z1355⟩,⟨Z2230,Z6252,Z2230,Z2230⟩,⟨(R u116 Z3114 116),(R Z7217 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4908 u84 84) u96 96),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1744,(R Z5552 u93 93),Z1744,Z1744⟩,⟨(R u62 Z2368 62),Z6676,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z7592 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),(R Z5025 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5657,Z1894,Z1894⟩,⟨(R Z2586 u52 52),(R Z6821 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3735,Z7839,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4200 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5988 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2914 120),Z7017,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4464 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5469 u117 117),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u12 Z2249 12),Z6392,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7272,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z618,(R Z4953 u96 96),Z618,Z618⟩,⟨Z1765,(R (R Z5577 u93 93) u117 117),Z1765,Z1765⟩,⟨(R u63 Z2417 63),(R Z6731 u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3521,(R Z7651 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u90 Z908 90),(R Z5092 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1942,(R Z5709 u109 109),Z1942,Z1942⟩,⟨Z2633,(R Z6857 u68 68),Z2633,Z2633⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨Z2161,Z6060,Z2161,Z2161⟩,⟨(R u121 Z2958 121),Z7100,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4524 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5509 u93 93) u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2271,Z6472,Z2271,Z2271⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4975 u93 93) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1813,(R Z5603 u96 96),Z1813,Z1813⟩,⟨Z2486,(R Z6756 u68 68),Z2486,Z2486⟩,⟨Z3617,Z7729,Z3617,Z3617⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5117 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨Z2658,Z6885,Z2658,Z2658⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5208 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z5796,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2745 u61 61),Z6921,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z270,(R Z4396 u93 93),Z270,Z270⟩,⟨(R u121 Z1277 121),(R Z5429 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6188,Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z7158,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z484,(R Z4623 u109 109),Z484,Z484⟩,⟨Z1706,(R Z5535 u93 93),Z1706,Z1706⟩,⟨(R Z2320 u61 61),Z6616,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,Z7547,Z3428,Z3428⟩⟩,⟨⟨(R (R u80 (R (R Z809 u76 76) u79 79) 80) u96 96),Z5005,(R (R u80 (R (R Z809 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z809 u76 76) u79 79) 80) u96 96)⟩,⟨Z1849,(R (R Z5630 u96 96) u109 109),Z1849,Z1849⟩,⟨(R u121 Z2535 121),(R Z6800 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z7812,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4154 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5236 u96 96),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z5926,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 Z2839 63),Z6979,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4435 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5450 u117 117),Z1369,Z1369⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨(R Z3120 u122 122),Z7231,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4914 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1752,(R (R Z5559 u93 93) u109 109),Z1752,Z1752⟩,⟨(R u126 Z2391 126),Z6708,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z7605,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5032 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),Z5665,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2596,(R Z6831 u68 68),Z2596,Z2596⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4207,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5258,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2112 121),(R Z6005 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7039,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4474,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1461 31),Z5475,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2253,(R Z6412 u28 28),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7277,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z625,Z4957,Z625,Z625⟩,⟨Z1779,(R Z5588 u96 96),Z1779,Z1779⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6738 u28 28) u68 68),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3528,(R Z7696 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z917,(R Z5100 u84 84),Z917,Z917⟩,⟨Z1950,Z5715,Z1950,Z1950⟩,⟨(R u116 Z2640 116),(R Z6862 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4326,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1196,(R Z5290 u109 109),Z1196,Z1196⟩,⟨Z2171,Z6092,Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7120,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4540 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z5513 u93 93) u96 96) u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2280,Z6492,Z2280,Z2280⟩,⟨Z3372,(R Z7357 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z689 80),(R Z4981 u96 96),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1817,(R (R Z5609 u96 96) u109 109),Z1817,Z1817⟩,⟨(R u80 Z2490 80),(R Z6761 u68 68),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3632,(R Z7747 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z973,(R (R (R Z5123 u84 84) u96 96) u117 117),Z973,Z973⟩,⟨Z1974,(R Z5753 u109 109),Z1974,Z1974⟩,⟨(R u116 Z2695 116),Z6890,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1080,(R Z5218 u117 117),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z5818 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2781 62),Z6928,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z291,(R (R Z4407 u93 93) u117 117),Z291,Z291⟩,⟨(R u90 Z1328 90),(R Z5434 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨(R (R Z3092 u52 52) u64 64),Z7167,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4642 u109 109),Z493,Z493⟩,⟨Z1726,(R Z5542 u93 93),Z1726,Z1726⟩,⟨(R u62 Z2354 62),Z6636,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z5012,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1861 116),(R Z5638 u96 96),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2548 121),(R Z6807 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7823,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R Z4167 u84 84),Z35,Z35⟩,⟨Z1121,(R Z5240 u96 96),Z1121,Z1121⟩,⟨Z2067,Z5950,Z2067,Z2067⟩,⟨(R u120 Z2858 120),Z6987,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4446 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1377,Z5458,Z1377,Z1377⟩,⟨Z2239,Z6292,Z2239,Z2239⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7250 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4925,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1757,(R (R Z5564 u93 93) u109 109),Z1757,Z1757⟩,⟨Z2401,(R Z6718 u68 68),Z2401,Z2401⟩,⟨Z3505,Z7613,Z3505,Z3505⟩⟩,⟨⟨Z877,(R Z5038 u117 117),Z877,Z877⟩,⟨(R (R Z1923 u109 109) u117 117),Z5674,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2605,(R Z6835 u68 68),Z2605,Z2605⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4215,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5264 u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2125 121),(R Z6020 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2928 120),Z7046,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4486,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 Z1515 62),(R (R Z5484 u109 109) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2257 12),Z6432,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z7286,Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R Z4966 u93 93) u96 96),Z652,Z652⟩,⟨Z1790,(R Z5593 u96 96),Z1790,Z1790⟩,⟨Z2459,(R Z6743 u68 68),Z2459,Z2459⟩,⟨Z3545,Z7713,Z3545,Z3545⟩⟩,⟨⟨Z940,(R (R Z5105 u84 84) u93 93),Z940,Z940⟩,⟨Z1955,(R Z5721 u117 117),Z1955,Z1955⟩,⟨(R u116 Z2645 116),(R Z6868 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4567,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2292 u76 76),Z6512,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z703 u94 94),(R Z4985 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1822,(R (R Z5613 u96 96) u117 117),Z1822,Z1822⟩,⟨Z2497,(R Z6767 u68 68),Z2497,Z2497⟩,⟨Z3644,(R Z7754 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5136 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6895,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z5150 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2729,Z6901,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5421 u93 93),Z1235,Z1235⟩,⟨(R Z2188 u122 122),Z6148,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3021 57),Z7148,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨(R u65 Z1694 65),(R (R Z5524 u93 93) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2304,Z6532,Z2304,Z2304⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),Z4992,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5620 u96 96),Z1831,Z1831⟩,⟨Z2507,(R Z6774 u68 68),Z2507,Z2507⟩,⟨Z3656,Z7798,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4131 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1097,(R (R Z5227 u93 93) u109 109),Z1097,Z1097⟩,⟨Z2030,(R Z5874 u68 68),Z2030,Z2030⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6964,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z296,(R Z4422 u96 96),Z296,Z296⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5439 u96 96) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2225,Z6240,Z2225,Z2225⟩,⟨(R u116 Z3105 116),Z7208,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z503 12),Z4702,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1739,(R (R Z5547 u93 93) u117 117),Z1739,Z1739⟩,⟨(R u62 Z2364 62),Z6660,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,(R Z7589 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R Z5021 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,(R (R Z5648 u96 96) u117 117),Z1883,Z1883⟩,⟨(R Z2583 u52 52),(R Z6814 u68 68),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3715,Z7833,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4176 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),Z5247,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u120 Z2076 120),(R Z5976 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7009,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4456 u96 96) u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1392 u95 95),Z5466,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u12 Z2246 12),Z6376,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3202 126),Z7267,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z606,Z4931,Z606,Z606⟩,⟨Z1762,(R Z5572 u93 93),Z1762,Z1762⟩,⟨(R u63 Z2409 63),(R Z6724 u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3515,Z7624,Z3515,Z3515⟩⟩,⟨⟨Z897,(R Z5061 u84 84),Z897,Z897⟩,⟨Z1930,(R Z5694 u117 117),Z1930,Z1930⟩,⟨Z2630,(R (R Z6845 u28 28) u68 68),Z2630,Z2630⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5273 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,Z6052,Z2157,Z2157⟩,⟨(R u121 Z2955 121),Z7090,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4516,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5492,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u12 Z2262 12),(R Z6456 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3328,Z7335,Z3328,Z3328⟩⟩,⟨⟨Z677,(R (R Z4971 u93 93) u109 109),Z677,Z677⟩,⟨Z1799,(R (R Z5600 u96 96) u109 109),Z1799,Z1799⟩,⟨Z2481,(R Z6751 u68 68),Z2481,Z2481⟩,⟨Z3613,Z7723,Z3613,Z3613⟩⟩,⟨⟨Z961,(R (R Z5113 u84 84) u93 93),Z961,Z961⟩,⟨Z1963,(R Z5730 u109 109),Z1963,Z1963⟩,⟨Z2651,(R Z6878 u68 68),Z2651,Z2651⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5170 u84 84) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5790 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2741 u61 61),Z6912,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z267,(R (R Z4391 u93 93) u109 109),Z267,Z267⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5425 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7154,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4607 u117 117),Z473,Z473⟩,⟨(R u65 Z1701 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2316 u61 61),(R Z6556 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z5002,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1845,(R (R Z5626 u96 96) u109 109),Z1845,Z1845⟩,⟨(R u57 Z2518 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7803,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4147 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R (R Z5231 u93 93) u117 117),Z1103,Z1103⟩,⟨Z2052,Z5902,Z2052,Z2052⟩,⟨(R u126 Z2818 126),Z6975,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4430 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u31 Z1358 31),Z5445,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2232,(R Z6256 u28 28),Z2232,Z2232⟩,⟨(R u116 Z3115 116),Z7220,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4910 u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1746,(R Z5553 u93 93),Z1746,Z1746⟩,⟨(R u126 Z2386 126),Z6680,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R Z7593 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R Z5029 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z5659 u117 117),Z1895,Z1895⟩,⟨(R u116 Z2587 116),(R Z6822 u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3737,Z7845,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4203 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5252,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u57 Z2089 57),(R (R Z5992 u28 28) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7018,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4470,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u31 Z1450 31),Z5471,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2250,Z6400,Z2250,Z2250⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7273,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z620,Z4954,Z620,Z620⟩,⟨Z1768,(R Z5579 u93 93),Z1768,Z1768⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6734 u68 68),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3522,Z7660,Z3522,Z3522⟩⟩,⟨⟨Z909,(R Z5093 u84 84),Z909,Z909⟩,⟨Z1945,Z5710,Z1945,Z1945⟩,⟨(R Z2634 u52 52),(R Z6858 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨Z153,(R Z4319 u96 96),Z153,Z153⟩,⟨Z1187,(R Z5285 u109 109),Z1187,Z1187⟩,⟨Z2162,Z6076,Z2162,Z2162⟩,⟨(R u121 Z2959 121),Z7102,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4530,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5510 u93 93) u96 96),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2273,Z6476,Z2273,Z2273⟩,⟨Z3353,Z7342,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z682 80),(R Z4977 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1814,(R (R Z5604 u96 96) u117 117),Z1814,Z1814⟩,⟨(R u80 Z2487 80),(R Z6757 u68 68),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3618,(R Z7741 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5118 u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,(R Z5739 u117 117),Z1971,Z1971⟩,⟨Z2659,Z6887,Z2659,Z2659⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5209 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5798 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,Z6924,Z2772,Z2772⟩⟩,⟨⟨Z287,(R Z4402 u93 93),Z287,Z287⟩,⟨(R u90 Z1316 90),(R Z5431 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2216,Z6192,Z2216,Z2216⟩,⟨(R u121 Z3059 121),Z7163,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4627 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1712,(R Z5536 u93 93),Z1712,Z1712⟩,⟨(R Z2321 u61 61),Z6620,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3433,Z7548,Z3433,Z3433⟩⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨(R u116 Z1850 116),(R Z5632 u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2541 121),(R Z6801 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7818,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4158 u84 84) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z5237 u96 96),Z1112,Z1112⟩,⟨(R Z2056 u56 56),Z5930,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 Z2842 63),Z6984,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4439 u96 96) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1370,Z5452,Z1370,Z1370⟩,⟨Z2236,Z6276,Z2236,Z2236⟩,⟨(R u62 Z3191 62),Z7241,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z550 12),Z4922,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1753,(R (R Z5560 u93 93) u109 109),Z1753,Z1753⟩,⟨(R u126 Z2393 126),(R Z6713 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z7607,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R Z5034 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R Z5668 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2598 116),(R Z6832 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5260 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6008 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7040,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4475,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u62 Z1504 62),(R Z5477 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2254,Z6420,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7278,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4958 u109 109),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1787,(R Z5589 u96 96),Z1787,Z1787⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6740 u68 68),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3530,Z7705,Z3530,Z3530⟩⟩,⟨⟨Z926,(R (R (R Z5102 u84 84) u93 93) u96 96),Z926,Z926⟩,⟨Z1951,(R Z5717 u109 109),Z1951,Z1951⟩,⟨(R u116 Z2642 116),(R Z6864 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4330,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1199,(R Z5294 u117 117),Z1199,Z1199⟩,⟨Z2173,Z6100,Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z7121,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1659,(R (R Z5514 u93 93) u96 96),Z1659,Z1659⟩,⟨Z2285,(R Z6496 u28 28),Z2285,Z2285⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z691 80),(R Z4982 u96 96),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1818,(R Z5610 u96 96),Z1818,Z1818⟩,⟨Z2491,(R Z6763 u68 68),Z2491,Z2491⟩,⟨Z3633,(R Z7749 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z976,(R (R Z5125 u84 84) u96 96),Z976,Z976⟩,⟨Z1975,Z5754,Z1975,Z1975⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6891 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4071 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R Z5222 u93 93) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R Z5819 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z6929,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R (R Z4408 u93 93) u117 117),Z292,Z292⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5435 u96 96) u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2221,Z6216,Z2221,Z2221⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7181,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4651,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1729,(R (R Z5543 u93 93) u109 109),Z1729,Z1729⟩,⟨(R u62 Z2356 62),Z6640,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z825 1),(R Z5013 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u68 68),(R (R Z5639 u96 96) u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2556 u117 117),(R (R Z6808 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,Z7824,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z5241 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 Z2068 120),(R Z5956 u68 68),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6988,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4447 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1388 u95 95),(R Z5460 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,⟨(R u126 Z3195 126),(R Z7252 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z4926,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1758,(R Z5566 u93 93),Z1758,Z1758⟩,⟨Z2402,(R Z6719 u68 68),Z2402,Z2402⟩,⟨Z3506,Z7614,Z3506,Z3506⟩⟩,⟨⟨Z883,(R Z5043 u117 117),Z883,Z883⟩,⟨Z1924,Z5678,Z1924,Z1924⟩,⟨(R Z2611 u122 122),(R (R Z6840 u28 28) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3775⟩⟩,⟨⟨⟨Z88,Z4219,Z88,Z88⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),(R Z6028 u68 68),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4490,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u62 Z1516 62),(R Z5486 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2258 12),Z6436,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7289,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4967 u93 93),Z657,Z657⟩,⟨Z1791,(R (R Z5594 u96 96) u117 117),Z1791,Z1791⟩,⟨(R Z2475 u64 64),(R Z6744 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,Z7714,Z3546,Z3546⟩⟩,⟨⟨Z941,(R (R (R Z5107 u84 84) u93 93) u109 109),Z941,Z941⟩,⟨Z1956,(R Z5725 u109 109),Z1956,Z1956⟩,⟨(R u116 Z2646 116),(R Z6869 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4371 u93 93) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5308 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2183 u122 122),Z6124,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4575 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1674 1),(R (R Z5519 u93 93) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2293 u76 76),Z6516,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R Z4986 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z5615 u96 96),Z1823,Z1823⟩,⟨(R u80 Z2498 80),(R Z6768 u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3645,(R Z7759 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5138 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5761 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6896,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,(R Z5151 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2735,Z6905,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4387 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5422 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z7151,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4598,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1695 65),(R Z5525 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2308,(R Z6540 u28 28),Z2308,Z2308⟩,⟨Z3388,Z7515,Z3388,Z3388⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4993,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1833,(R (R Z5621 u96 96) u117 117),Z1833,Z1833⟩,⟨(R u57 Z2509 57),(R Z6793 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,Z7799,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4139 u84 84) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,(R Z5228 u93 93),Z1100,Z1100⟩,⟨Z2041,Z5878,Z2041,Z2041⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6965,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z297,(R Z4423 u96 96),Z297,Z297⟩,⟨Z1341,(R Z5441 u96 96),Z1341,Z1341⟩,⟨Z2226,Z6244,Z2226,Z2226⟩,⟨(R u116 Z3106 116),Z7214,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z519,(R Z4906 u84 84),Z519,Z519⟩,⟨Z1740,(R Z5549 u93 93),Z1740,Z1740⟩,⟨(R u62 Z2365 62),Z6664,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,(R Z7590 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z843 65),Z5022,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z5654,Z1888,Z1888⟩,⟨(R Z2584 u52 52),(R Z6815 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3716,Z7834,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5248,Z1129,Z1129⟩,⟨Z2078,(R Z5980 u68 68),Z2078,Z2078⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7011,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z334,(R Z4462 u96 96),Z334,Z334⟩,⟨(R Z1393 u95 95),Z5467,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2247,Z6380,Z2247,Z2247⟩,⟨(R u126 Z3207 126),Z7268,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨Z1763,(R (R Z5573 u93 93) u117 117),Z1763,Z1763⟩,⟨(R u63 Z2411 63),(R Z6725 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3517,(R Z7633 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5088 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨Z2631,(R (R Z6847 u28 28) u68 68),Z2631,Z2631⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z6056,Z2159,Z2159⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4518,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5495 u117 117),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2269,Z6464,Z2269,Z2269⟩,⟨Z3337,Z7338,Z3337,Z3337⟩⟩,⟨⟨(R Z678 u16 16),(R Z4972 u93 93),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1805,(R Z5601 u96 96),Z1805,Z1805⟩,⟨Z2482,(R Z6753 u68 68),Z2482,Z2482⟩,⟨Z3615,Z7726,Z3615,Z3615⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5115 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨Z2655,(R Z6880 u68 68),Z2655,Z2655⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5176 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2743 u61 61),Z6919,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4392 u93 93) u109 109),Z268,Z268⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5426 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2200,Z6180,Z2200,Z2200⟩,⟨(R u121 Z3047 121),Z7155,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4608 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1703 65),(R Z5530 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2318 u61 61),Z6604,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,Z7539,Z3425,Z3425⟩⟩,⟨⟨(R (R u80 (R (R Z807 u76 76) u79 79) 80) u96 96),Z5003,(R (R u80 (R (R Z807 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z807 u76 76) u79 79) 80) u96 96)⟩,⟨Z1846,(R (R Z5627 u96 96) u109 109),Z1846,Z1846⟩,⟨(R u57 Z2521 57),(R Z6798 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,Z7808,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4150 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z5233 u93 93),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z5910,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4431 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u31 Z1359 31),Z5447,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2233,Z6264,Z2233,Z2233⟩,⟨Z3116,Z7222,Z3116,Z3116⟩⟩,⟨⟨(R Z543 u76 76),(R Z4911 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1749,(R Z5554 u93 93),Z1749,Z1749⟩,⟨(R u126 Z2388 126),Z6688,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,(R Z7594 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R Z5030 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5663,Z1897,Z1897⟩,⟨(R u116 Z2589 116),(R Z6828 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4204 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5254 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R Z6000 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7026,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4471,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1455,(R Z5473 u109 109),Z1455,Z1455⟩,⟨(R u12 Z2251 12),Z6404,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7274,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z621,Z4955,Z621,Z621⟩,⟨Z1771,(R (R Z5582 u93 93) u117 117),Z1771,Z1771⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6735 u68 68),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3524,Z7668,Z3524,Z3524⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5094 u84 84) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1948,Z5711,Z1948,Z1948⟩,⟨(R Z2635 u52 52),(R Z6859 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4320 u96 96),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1193,(R Z5286 u109 109),Z1193,Z1193⟩,⟨Z2164,Z6080,Z2164,Z2164⟩,⟨(R u121 Z2960 121),Z7104,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4531,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u31 Z1574 31),(R (R Z5511 u93 93) u96 96),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2274,Z6480,Z2274,Z2274⟩,⟨Z3357,(R Z7343 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4979 u96 96),Z683,Z683⟩,⟨Z1815,(R Z5606 u96 96),Z1815,Z1815⟩,⟨Z2488,(R Z6759 u68 68),Z2488,Z2488⟩,⟨Z3619,(R Z7743 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z969,(R (R (R Z5119 u84 84) u96 96) u109 109),Z969,Z969⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3903 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1078,Z5212,Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z5800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2777 62),Z6925,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z288,(R Z4403 u93 93),Z288,Z288⟩,⟨(R u90 Z1317 90),(R Z5432 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,(R Z6196 u28 28),Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z7164,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4630 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1723,(R (R Z5538 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,⟨Z3437,Z7557,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z814 1),(R Z5008 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1852 116),(R (R Z5634 u96 96) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2542 121),(R Z6802 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7819,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4162 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z5238 u96 96),Z1114,Z1114⟩,⟨(R u120 Z2059 120),Z5934,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z2848 u56 56),Z6985,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4442 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨(R u62 Z3192 62),Z7243,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4923 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1755,(R (R Z5561 u93 93) u109 109),Z1755,Z1755⟩,⟨(R u126 Z2394 126),(R Z6715 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7608,Z3501,Z3501⟩⟩,⟨⟨Z864,Z5036,Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),Z5670,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2599 116),(R Z6833 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4212,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5261,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2119 121),(R Z6012 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7043 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4476,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1509 62),Z5479,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2255 12),Z6424,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7283,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4959,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1788,(R Z5591 u96 96),Z1788,Z1788⟩,⟨Z2454,(R Z6741 u68 68),Z2454,Z2454⟩,⟨Z3531,Z7707,Z3531,Z3531⟩⟩,⟨⟨Z932,(R (R Z5103 u84 84) u93 93),Z932,Z932⟩,⟨Z1952,Z5718,Z1952,Z1952⟩,⟨(R u116 Z2643 116),(R Z6865 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4334,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1203,Z5296,Z1203,Z1203⟩,⟨Z2175,Z6104,Z2175,Z2175⟩,⟨(R (R u121 Z2964 121) u122 122),Z7123,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4559 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R (R Z5515 u93 93) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2289,Z6504,Z2289,Z2289⟩,⟨Z3375,Z7378,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4983 u96 96) u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1819,(R Z5611 u96 96),Z1819,Z1819⟩,⟨(R u80 Z2493 80),(R Z6765 u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3635,(R Z7750 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z982,(R Z5128 u84 84),Z982,Z982⟩,⟨Z1976,Z5755,Z1976,Z1976⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6893,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z5223 u93 93),Z1087,Z1087⟩,⟨(R u71 Z2022 71),(R Z5821 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z6931,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,(R Z4413 u93 93),Z293,Z293⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5436 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨(R (R Z3094 u28 28) u64 64),Z7183,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4659 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1732,(R Z5544 u93 93),Z1732,Z1732⟩,⟨(R u62 Z2358 62),Z6644,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z7581,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z827 1),Z5014,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z5641 u96 96),Z1871,Z1871⟩,⟨Z2560,(R Z6810 u68 68),Z2560,Z2560⟩,⟨Z3710,Z7826,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),(R Z5242 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 Z2070 120),(R Z5960 u68 68),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4450 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1389 u95 95),Z5462,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,Z6356,Z2241,Z2241⟩,⟨(R u126 Z3197 126),(R Z7253 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4927,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1759,(R Z5567 u93 93),Z1759,Z1759⟩,⟨(R u63 Z2404 63),(R Z6720 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3509,Z7615,Z3509,Z3509⟩⟩,⟨⟨(R Z885 u26 26),(R Z5058 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1925,(R Z5680 u109 109),Z1925,Z1925⟩,⟨Z2613,(R (R Z6841 u28 28) u68 68),Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4222 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5268,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z7060,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4500 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),Z5488,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2259,Z6440,Z2259,Z2259⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z661,(R Z4968 u93 93),Z661,Z661⟩,⟨Z1793,(R Z5596 u96 96),Z1793,Z1793⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6745 u68 68),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3550,Z7717,Z3550,Z3550⟩⟩,⟨⟨Z942,(R (R Z5108 u84 84) u93 93),Z942,Z942⟩,⟨Z1957,(R Z5726 u109 109),Z1957,Z1957⟩,⟨(R u116 Z2647 116),(R Z6874 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4374 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5418 u93 93) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u122 122),Z6128,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,Z7145,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1675 1),(R Z5521 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2294 u76 76),Z6517,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,Z7496,Z3382,Z3382⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4987 u96 96) u117 117),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1825,(R (R Z5617 u96 96) u109 109),Z1825,Z1825⟩,⟨(R u80 Z2499 80),(R Z6771 u68 68),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3647,(R Z7763 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z1023,(R Z5146 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5762 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6897,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R (R Z5153 u84 84) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2738,(R Z6907 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4389 u93 93) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1256 u26 26),(R (R Z5423 u93 93) u109 109),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2194,Z6160,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7152,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z455 12),Z4602,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u65 Z1698 65),(R Z5526 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2310,(R Z6544 u28 28),Z2310,Z2310⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z799 80),(R Z4994 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1836,(R Z5623 u96 96),Z1836,Z1836⟩,⟨(R u57 Z2512 57),(R Z6794 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7800,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4142 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z5229 u93 93),Z1101,Z1101⟩,⟨Z2043,Z5890,Z2043,Z2043⟩,⟨(R u126 Z2815 126),Z6968,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,(R Z4424 u96 96),Z298,Z298⟩,⟨(R u31 Z1352 31),Z5443,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2228,Z6248,Z2228,Z2228⟩,⟨Z3107,Z7216,Z3107,Z3107⟩⟩,⟨⟨Z535,(R (R Z4907 u84 84) u93 93),Z535,Z535⟩,⟨Z1743,(R (R Z5551 u93 93) u109 109),Z1743,Z1743⟩,⟨(R u62 Z2367 62),Z6672,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,(R Z7591 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),Z5023,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5655 u109 109),Z1893,Z1893⟩,⟨Z2585,(R Z6818 u68 68),Z2585,Z2585⟩,⟨Z3733,Z7836,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4195,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5250 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5984 u68 68),Z2083,Z2083⟩,⟨(R u120 Z2913 120),Z7016,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4463 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1424 90),Z5468,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2248,Z6384,Z2248,Z2248⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7271,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z615,(R Z4952 u93 93),Z615,Z615⟩,⟨Z1764,(R Z5575 u93 93),Z1764,Z1764⟩,⟨(R u63 Z2413 63),(R Z6726 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5089 u84 84) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1937,Z5708,Z1937,Z1937⟩,⟨Z2632,(R Z6856 u68 68),Z2632,Z2632⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4314 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1177 u95 95),Z5278,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2160,Z6057,Z2160,Z2160⟩,⟨(R u121 Z2957 121),Z7099,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4523 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5499 u117 117),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2270,Z6468,Z2270,Z2270⟩,⟨Z3351,Z7339,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z679 80),(R Z4973 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1808,(R Z5602 u96 96),Z1808,Z1808⟩,⟨Z2485,(R (R Z6754 u28 28) u68 68),Z2485,Z2485⟩,⟨Z3616,Z7727,Z3616,Z3616⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5116 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R Z5734 u117 117),Z1968,Z1968⟩,⟨Z2656,Z6884,Z2656,Z2656⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5188 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z5794 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2744 u61 61),Z6920,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z269,(R Z4394 u93 93),Z269,Z269⟩,⟨(R u121 Z1276 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6184,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z7157,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4614,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1704 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2319 u61 61),Z6612,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,Z7541,Z3427,Z3427⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),(R Z5004 u109 109),(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨(R u116 Z1847 116),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2522 57),(R Z6799 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3677,Z7809,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4151 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R Z5235 u96 96),Z1106,Z1106⟩,⟨(R Z2054 u56 56),Z5922,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 Z2836 63),Z6978,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4434 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1361,Z5448,Z1361,Z1361⟩,⟨Z2234,Z6268,Z2234,Z2234⟩,⟨(R u116 Z3117 116),Z7226,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4913 u84 84) u109 109),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1750,(R Z5557 u93 93),Z1750,Z1750⟩,⟨(R u126 Z2390 126),Z6700,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,(R Z7596 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z853 65),(R Z5031 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R Z5664 u109 109),Z1898,Z1898⟩,⟨(R u116 Z2590 116),(R (R Z6829 u28 28) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z5256,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z6004 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2920 120),Z7031,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4472,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u31 Z1458 31),Z5474,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u12 Z2252 12),Z6408,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7275,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,Z4956,Z623,Z623⟩,⟨Z1773,(R Z5587 u96 96),Z1773,Z1773⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6737 u68 68),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3525,(R Z7693 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z913 u84 84),(R Z5095 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,(R Z5713 u117 117),Z1949,Z1949⟩,⟨(R Z2637 u52 52),(R Z6860 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4322,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1194,(R (R Z5288 u109 109) u117 117),Z1194,Z1194⟩,⟨Z2166,Z6084,Z2166,Z2166⟩,⟨(R u121 Z2961 121),Z7110,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4539 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 Z1608 31),(R (R Z5512 u93 93) u96 96),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2279,Z6484,Z2279,Z2279⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z687,(R Z4980 u96 96),Z687,Z687⟩,⟨Z1816,(R Z5608 u96 96),Z1816,Z1816⟩,⟨(R u80 Z2489 80),(R Z6760 u68 68),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3620,(R Z7744 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z971,(R (R Z5121 u84 84) u96 96),Z971,Z971⟩,⟨Z1973,(R Z5748 u117 117),Z1973,Z1973⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6889,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3939,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5803 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2780 62),Z6926,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z290,(R (R Z4405 u93 93) u117 117),Z290,Z290⟩,⟨(R u90 Z1322 90),(R Z5433 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2219,Z6208,Z2219,Z2219⟩,⟨Z3071,Z7166,Z3071,Z3071⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4635 u109 109) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1724,(R Z5540 u93 93),Z1724,Z1724⟩,⟨(R u62 Z2351 62),Z6632,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7561,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1858 116),(R Z5636 u96 96),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2547 121),(R Z6803 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7820,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4166 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5239 u96 96) u109 109),Z1118,Z1118⟩,⟨(R u120 Z2064 120),Z5942,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2857 120),Z6986,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4443 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,Z5457,Z1376,Z1376⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨(R u62 Z3193 62),Z7247,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4924 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1756,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1756,Z1756⟩,⟨(R Z2396 u109 109),(R Z6717 u68 68),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩,⟨⟨Z871,Z5037,Z871,Z871⟩,⟨(R (R Z1922 u109 109) u117 117),Z5673,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 Z2602 116),(R Z6834 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4214,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5262,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z6016 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2924 120),Z7045,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4478,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1510 62),(R Z5482 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2256,Z6428,Z2256,Z2256⟩,⟨Z3317,Z7284,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4960,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1789,(R Z5592 u96 96),Z1789,Z1789⟩,⟨Z2455,(R Z6742 u68 68),Z2455,Z2455⟩,⟨Z3534,Z7708,Z3534,Z3534⟩⟩,⟨⟨Z938,(R (R Z5104 u84 84) u93 93),Z938,Z938⟩,⟨Z1954,Z5719,Z1954,Z1954⟩,⟨(R u116 Z2644 116),(R Z6866 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3809⟩⟩,⟨⟨⟨Z164,Z4343,Z164,Z164⟩,⟨(R Z1205 u56 56),(R Z5299 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4560 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),(R (R Z5516 u93 93) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2290 u76 76),Z6508,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3376,Z7384,Z3376,Z3376⟩⟩,⟨⟨Z696,(R Z4984 u96 96),Z696,Z696⟩,⟨Z1820,(R Z5612 u96 96),Z1820,Z1820⟩,⟨(R u80 Z2495 80),(R Z6766 u68 68),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5130 u84 84) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R Z5757 u117 117),Z1977,Z1977⟩,⟨(R u116 Z2700 116),Z6894,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5224 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5845,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z6955,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z294,(R Z4415 u93 93),Z294,Z294⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5437 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7202,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4679 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1734,(R Z5545 u93 93),Z1734,Z1734⟩,⟨(R u62 Z2360 62),Z6652,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z7583,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z828 1),(R Z5017 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,(R (R Z5643 u96 96) u117 117),Z1876,Z1876⟩,⟨(R Z2581 u52 52),(R Z6811 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3712,Z7827,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4174 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R (R Z5243 u96 96) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2072 120),(R Z5964 u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2908 120),(R Z6996 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4451 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1390 u95 95),Z5464,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z7256 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,(R Z4929 u109 109),Z599,Z599⟩,⟨Z1760,(R (R Z5568 u93 93) u117 117),Z1760,Z1760⟩,⟨(R u63 Z2407 63),(R (R Z6721 u28 28) u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3510,Z7620,Z3510,Z3510⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5059 u84 84) u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1926,(R (R Z5683 u109 109) u117 117),Z1926,Z1926⟩,⟨Z2626,(R (R Z6843 u28 28) u68 68),Z2626,Z2626⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4223 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5269 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z6040,Z2147,Z2147⟩,⟨(R (R u57 Z2948 57) u61 61),Z7062,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨(R u31 Z1554 31),Z5489,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u12 Z2260 12),Z6448,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,Z7325,Z3322,Z3322⟩⟩,⟨⟨(R Z675 u16 16),(R Z4969 u93 93),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1796,(R Z5598 u96 96),Z1796,Z1796⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6747 u68 68),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3555,Z7718,Z3555,Z3555⟩⟩,⟨⟨Z943,(R (R Z5109 u84 84) u93 93),Z943,Z943⟩,⟨Z1960,(R Z5727 u109 109),Z1960,Z1960⟩,⟨(R u116 Z2648 116),(R Z6875 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4376 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5419 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2186 u122 122),(R Z6132 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7146,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5522 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2297,Z6520,Z2297,Z2297⟩,⟨Z3384,Z7497,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4989 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5618 u96 96),Z1827,Z1827⟩,⟨(R u80 Z2500 80),(R Z6772 u68 68),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3649,(R Z7765 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z1032,(R Z5148 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6898,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33573 ok33573)
