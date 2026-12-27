import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28993 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1106022) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 7896125296833490157620) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480325) (lf 138001460928574) (lf 15906480325) (lf 15906480325)) (node (lf 13651122103079349665842) (lf 7969885235038023893014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 24740152582149) (lf 128653330300956) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 13691027532) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 1130511268944838682) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 8560262135479863541828) (lf 3252619) (lf 3252619))) (node (node (lf 5838725143) (lf 8265105207707556298792) (lf 5838725143) (lf 5838725143)) (node (lf 8120705065) (lf 1053944574500454458) (lf 8120705065) (lf 8120705065)) (node (lf 1008928926440472734) (lf 1130534361910591562) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195211)) (node (node (lf 123158188507292) (lf 9150503889449974857772) (lf 123158188507292) (lf 123158188507292)) (node (lf 14161633475) (lf 9150593983432754987092) (lf 14161633475) (lf 14161633475)) (node (lf 16644907176) (lf 8191246156226359771144) (lf 16644907176) (lf 16644907176)) (lf 3424633))) (node (node (node (lf 1335435) (lf 117654589980683) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 8634040095779488186420) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 1130522262853320712) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 8560054952304818077732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253963) (lf 1008892084881145884) (lf 253963) (lf 253963)) (node (lf 91882494649641645491191848) (lf 14362132566) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120901719) (lf 1130507971215212582) (lf 8120901719) (lf 8120901719)) (lf 3277079)) (node (node (lf 32437673631771) (lf 6862999537914772619308) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 954868680830386240) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 12013887651) (lf 94564711612460) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8634085150467459645526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234498218) (lf 7010429357724455305228) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 131950724382822) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350187) (lf 1080962874132430900) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 1130525561656688652) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 7969849215037097885734) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 9150638988642703196188) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863656) (lf 15704342628) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136904298930389) (lf 1130531061228175402) (lf 136904298930389) (lf 136904298930389)) (lf 3195179)) (node (node (lf 10478020865789331144716) (lf 117659287601196) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 8634085138372831739968) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 7969687068957837836296) (lf 61029808365607) (lf 61029808365607)) (lf 3457381)) (node (node (lf 810742502202319010) (lf 102266661453876) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047159817) (lf 6845923418) (lf 7047159817) (lf 7047159817)) (node (lf 7584211023) (lf 8560054939110678544396) (lf 7584211023) (lf 7584211023)) (lf 1080956278874701864))) (node (node (node (lf 2751602697) (lf 7822230220953321111580) (lf 2751602697) (lf 2751602697)) (node (lf 1062946280693907620) (lf 131953878499386) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 1130494776001740822) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056429) (lf 7969849220534656024624) (lf 2056429) (lf 2056429))) (node (node (lf 5704491029) (lf 117659019165736) (lf 5704491029) (lf 5704491029)) (node (lf 4094074901) (lf 9150449853951027707962) (lf 4094074901) (lf 4094074901)) (node (lf 14832804045) (lf 1130534361105285182) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 1302683) (lf 8855274919476792344620) (lf 1302683) (lf 1302683)) (node (lf 4362575921) (lf 9150593979034708475980) (lf 4362575921) (lf 4362575921)) (node (lf 66527500754985) (lf 7231889363602151653384) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)) (node (node (lf 2751782949) (lf 837768493448773684) (lf 2751782949) (lf 2751782949)) (node (lf 129206509461699) (lf 8855491120846208843872) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792662138928) (lf 8191327227616722354196) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 98965375451188)))) (node (node (node (node (lf 548883) (lf 16107233392) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 8633995059783214399540) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 8191327228716233981974) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 837755299309240348) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 8191327264458147414166) (lf 1130525562596212762) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 8191327255104513048646) (lf 3482023) (lf 3482023))) (node (node (lf 117657878806662) (lf 1053934678895706152) (lf 117657878806662) (lf 117657878806662)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 193520556818520) (lf 1103512765488545886) (lf 193520556818520) (lf 193520556818520)) (lf 3391821)) (node (node (lf 2617548835) (lf 954857685714108460) (lf 2617548835) (lf 2617548835)) (node (lf 5704884293) (lf 1117009263874310228) (lf 5704884293) (lf 5704884293)) (node (lf 61030076801099) (lf 8560199052099731406856) (lf 61030076801099) (lf 61030076801099)) (lf 3187075))) (node (node (node (lf 1597603) (lf 9328967770) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 98962758123572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 666609718516678668) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 7231979450987862016036) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 1116978477548650524) (lf 1302667) (lf 1302667)) (node (lf 97318524526761) (lf 15033172058) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769429) (lf 1130522264866586662) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 85231410240267290920763402) (lf 7896017206044386557996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126002723126591642) (lf 9150539929242110165056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772442787) (lf 8559955857719852957704) (lf 15772442787) (lf 15772442787)) (lf 3539291)) (node (node (lf 55528357437477) (lf 1116987273641672748) (lf 55528357437477) (lf 55528357437477)) (node (lf 117661100425350) (lf 1053959967663226966) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175177963) (lf 7969660049559096819724) (lf 16175177963) (lf 16175177963)) (lf 10470088732))) (node (node (node (lf 13221666949) (lf 8633832917002489233436) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 8855491096656953032756) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 8121147481) (lf 7969885243834116915238) (lf 8121147481) (lf 8121147481))) (node (node (lf 3422773267) (lf 7822194198753371848744) (lf 3422773267) (lf 3422773267)) (node (lf 3557187603) (lf 16107044966) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007636) (lf 1130512369932877872) (lf 136354476007636) (lf 136354476007636)) (lf 3457325)) (node (node (lf 121506572230805) (lf 11543560236) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405487) (lf 1116998268758032448) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 7305649318299359805448) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)) (node (node (lf 810742502202318980) (lf 117659824472116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 128649974825050) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7231979437793722482700) (lf 7449927727) (lf 7449927727)) (lf 837764092583575559))) (node (node (node (lf 92368171745412) (lf 810733701679185948) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1130511268676403222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 137455329968348) (lf 7453367415764194721854) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117108525670547) (lf 11275124776) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 8634031091878768312378) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1130525565414785092) (lf 53332690034775) (lf 53332690034775)) (lf 3244351)) (node (node (lf 10671579287) (lf 8265006130714777223212) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 963886874530332756) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 7969786148149640167432) (lf 62129454227497) (lf 62129454227497)) (lf 3441009)) (node (node (lf 57727649128487) (lf 9150422829054728552500) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053954476615417994) (lf 131948912361572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175194289) (lf 7305604289999667413014) (lf 16175194289) (lf 16175194289)) (lf 12886007872)))) (node (node (node (node (lf 1138821) (lf 102263641817146) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 8265096207105371308084) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7305766421785276301338) (lf 2023635) (lf 2023635))) (node (node (lf 774704907278172292) (lf 8265096193911231774748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040583343) (lf 14227898452) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 1130496975964553252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 8781695125257353756746) (lf 3195149) (lf 3195149))) (node (node (lf 188425) (lf 1080956277062664232) (lf 188425) (lf 188425)) (node (lf 33539064422427) (lf 918839883140268096) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321433) (lf 5534653800828964536328) (lf 15101321433) (lf 15101321433)) (lf 3391829)) (node (node (lf 6644129827) (lf 9150539918246993887276) (lf 6644129827) (lf 6644129827)) (node (lf 117111747289283) (lf 8855491114249139077204) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 8560289124092278980616) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 1053965467167572064) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 1116991671688183860) (lf 129205167022243) (lf 129205167022243)) (node (lf 16174932173) (lf 1130488178260787212) (lf 16174932173) (lf 16174932173)) (node (lf 2007221) (lf 8560289139485441769508) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 9150593952646429409308) (lf 1433735) (lf 1433735)) (node (lf 106114751766697) (lf 16107044954) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120901717) (lf 1130500274902138922) (lf 8120901717) (lf 8120901717)) (lf 3178789)) (node (node (lf 102815008792731) (lf 810742497772208172) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 8634040102376557953088) (lf 4094124077) (lf 4094124077)) (node (lf 13134604255219359170596) (lf 7010438362724686807048) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3375457)) (node (node (lf 95119098552483) (lf 1053936877919043628) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047012421) (lf 1080981565830119510) (lf 7047012421) (lf 7047012421)) (node (lf 16175177901) (lf 7969669056758351577100) (lf 16175177901) (lf 16175177901)) (lf 11275395112))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 11068316684945203691532) (lf 112162668904506) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437736) (lf 7010555475006696325162) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013707411) (lf 7527082322370501181480) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 1130534360165761072) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 990878240020267148) (lf 7084387488397454164012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105565935583390) (lf 9150639008433912496192) (lf 105565935583390) (lf 105565935583390)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 10847144907794593103878) (lf 12080431156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 1117021358502264922) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436268750) (lf 7969732111551181389844) (lf 131957436268750) (lf 131957436268750)) (lf 94567328858156))) (node (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 12885737536) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 7449862207) (lf 8191246185913173721150) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136348821) (lf 837761896513224744) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566636692) (lf 102261427224634) (lf 134152566636692) (lf 134152566636692)) (node (lf 6376087639) (lf 1130522267014070342) (lf 6376087639) (lf 6376087639)) (lf 3211591)) (node (node (lf 14966579351) (lf 8855301941074556616748) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 8855401042256591503444) (lf 6644392003) (lf 6644392003)) (node (lf 8121098345) (lf 8781505937789120135176) (lf 8121098345) (lf 8121098345)) (lf 3359091)) (node (node (lf 26940786647049) (lf 864790090541957172) (lf 26940786647049) (lf 26940786647049)) (node (lf 182524098199620) (lf 1117024657037197412) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175145137) (lf 7969741119849947774998) (lf 16175145137) (lf 16175145137)) (lf 14228217940)))) (node (node (node (node (lf 1204359) (lf 112159515000908) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 8855392017465150701620) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 6494001601647080685604) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 9150539909450900865052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 1130525563267301412) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 5972860937) (lf 1116985074618515496) (lf 5972860937) (lf 5972860937)) (node (lf 11584834534455804051498) (lf 9150503900445091135552) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305049) (lf 5682263782215928414216) (lf 15101305049) (lf 15101305049)) (lf 3359063)) (node (node (lf 15235063971) (lf 8634040091381441675308) (lf 15235063971) (lf 15235063971)) (node (lf 116561454579844) (lf 117654590013526) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407546245291) (lf 6051198665889813790732) (lf 131407546245291) (lf 131407546245291)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 136348502524004) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 8855446060660679245876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16107815116) (lf 1130500272888872972) (lf 16107815116) (lf 16107815116)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 1116978477548732444) (lf 1695919) (lf 1695919)) (node (lf 864788446912544936) (lf 128657893703776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 991321) (lf 1130512369530224682) (lf 991321) (lf 991321)) (lf 3260711)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 1053947873035239488) (lf 4362575901) (lf 4362575901)) (node (lf 61029942616135) (lf 8191029983444245594120) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 95119098552453) (lf 1116987273641771052) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047012361) (lf 123152148201562) (lf 7047012361) (lf 7047012361)) (node (lf 62129856929895) (lf 7969732107153134878732) (lf 62129856929895) (lf 62129856929895)) (lf 92368037249064))) (node (node (node (lf 1368199) (lf 8633850931400998748188) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 123157785346106) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 1130525562193559572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056427) (lf 7969849217236121141290) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 864793389747929146) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 972881980969123902) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473717)) (node (node (lf 6375596059) (lf 837764094731173932) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 963882476483821644) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 7453232278088559411208) (lf 57731273498665) (lf 57731273498665)) (lf 3506539)) (node (node (lf 95668787273862) (lf 7527109350565335220276) (lf 95668787273862) (lf 95668787273862)) (node (lf 99740291233317385788735498) (lf 1080987063388242016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344681134) (lf 8191237155624174780436) (lf 131407344681134) (lf 131407344681134)) (lf 12080734260))) (node (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 116561923440716) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 765696606900404250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014103650366) (lf 8781650082664010203198) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 954862087519248530) (lf 7822338313941447966760) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 434217) (lf 102261427306554) (lf 434217) (lf 434217)) (node (lf 123710025162911) (lf 1130522267282505802) (lf 123710025162911) (lf 123710025162911)) (lf 3408201)) (node (node (lf 15101075615) (lf 918828888023990316) (lf 15101075615) (lf 15101075615)) (node (lf 15235326147) (lf 1053958868151517268) (lf 15235326147) (lf 15235326147)) (node (lf 108807751488355205487820840) (lf 8560172030501967134728) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506547)) (node (node (lf 7046832169) (lf 8633941016587685855284) (lf 7046832169) (lf 7046832169)) (node (lf 14832738507) (lf 9150666053121420951658) (lf 14832738507) (lf 14832738507)) (node (lf 974931) (lf 8781505945485701529622) (lf 974931) (lf 974931)) (lf 15033491552))))) (node (node (node (node (node (lf 286731) (lf 1138790) (lf 286731) (lf 286731)) (node (lf 128104447402149) (lf 918833286070501428) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758931085) (lf 138001997799494) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669))) (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819243183) (lf 13691043916) (lf 12819243183) (lf 12819243183)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 8781695121958818873412) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 9150548923247225389096) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 991297) (lf 1080966172667330618) (lf 991297) (lf 991297)) (node (lf 122609909481630) (lf 1130525566756962392) (lf 122609909481630) (lf 122609909481630)) (lf 3244363)) (node (node (lf 15033958558) (lf 7896161321232462676012) (lf 15033958558) (lf 15033958558)) (node (lf 15235375299) (lf 116555078467668) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880488) (lf 8560181037701221892104) (lf 136355549880488) (lf 136355549880488)) (lf 3449251))) (node (node (node (lf 1597579) (lf 1053959969609433174) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 8855401024664405458996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 7010555471708161441828) (lf 2007157) (lf 2007157))) (node (node (lf 385055) (lf 85768618590236) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 128657222615126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 729175) (lf 1130511269750145062) (lf 729175) (lf 729175)) (lf 3293463)) (node (node (lf 50029725442067) (lf 7084360466799689891884) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078634) (lf 954868680964603968) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 15235113123) (lf 94564845830188) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 8855446079352376918102) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 136348502524006) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1116991671688265780) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 16645021910) (lf 8191210143922015158310) (lf 16645021910) (lf 16645021910))) (node (node (lf 1204243) (lf 9150666010240467468316) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 16107044964) (lf 1466419) (lf 1466419)) (node (lf 123159866687700) (lf 1130534359763107882) (lf 123159866687700) (lf 123159866687700)) (lf 3244331)) (node (node (lf 10537361557) (lf 11543461932) (lf 10537361557) (lf 10537361557)) (node (lf 4362592315) (lf 8855446067257749012544) (lf 4362592315) (lf 4362592315)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671)) (lf 3506533)) (node (node (lf 774711505958748292) (lf 105565196386356) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477237858288320580) (lf 128649974808666) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7449960551) (lf 7010555458514021908492) (lf 7449960551) (lf 7449960551)) (lf 1116985075625295912))) (node (node (node (lf 335881) (lf 810733700873879580) (lf 335881) (lf 335881)) (node (lf 1062946280693907596) (lf 136351925076026) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 1130496975025029142) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 7305793455477668479024) (lf 2056413) (lf 2056413))) (node (node (lf 5704687637) (lf 11275026472) (lf 5704687637) (lf 5704687637)) (node (lf 3557072917) (lf 7822338323837052616762) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 1130512371275055172) (lf 14832803997) (lf 14832803997)) (lf 3473723)) (node (node (lf 1302679) (lf 7527136367765052981292) (lf 1302679) (lf 1302679)) (node (lf 12953575601) (lf 1117004865827799116) (lf 12953575601) (lf 12953575601)) (node (lf 7047274537) (lf 8560054936911655288840) (lf 7047274537) (lf 7047274537)) (lf 3342703)) (node (node (lf 22542605918217) (lf 837768493582991412) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 9150639026026098540640) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317723713584) (lf 8781650059574266019860) (lf 202317723713584) (lf 202317723713584)) (lf 1053941277911760948)))) (node (node (node (node (lf 548899) (lf 16107266160) (lf 548899) (lf 548899)) (node (lf 97318121808009) (lf 8855355988668131672116) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 8560262110191096102934) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 8633913981795782049820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 1130531060154433562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 8560262136579375169606) (lf 3514795) (lf 3514795))) (node (node (lf 117658348609670) (lf 1116985074618417192) (lf 117658348609670) (lf 117658348609670)) (node (lf 34638710399019) (lf 9150666026733141884986) (lf 34638710399019) (lf 34638710399019)) (node (lf 23623114846) (lf 1130534363252768862) (lf 23623114846) (lf 23623114846)) (lf 3457357)) (node (node (lf 2885984291) (lf 954857685848326188) (lf 2885984291) (lf 2885984291)) (node (lf 6778626117) (lf 1053958868151615572) (lf 6778626117) (lf 6778626117)) (node (lf 61030076604459) (lf 8191327221019652587528) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 128649974726663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 98962892341300) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 1103463281961631756) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 7969849213937586257956) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 1008892085149630492) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 819290) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 1130525563401519142) (lf 6510288981) (lf 6510288981)) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 810742496966901804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 963875879414054976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139264581) (lf 5682272789415183171592) (lf 57731139264581) (lf 57731139264581)) (lf 3211615)) (node (node (lf 55528894308389) (lf 1008900881376870444) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661570228358) (lf 1080981565830103126) (lf 117661570228358) (lf 117661570228358)) (node (lf 15906726093) (lf 8191020978444014092300) (lf 15906726093) (lf 15906726093)) (lf 10470121500))) (node (node (node (lf 13221798021) (lf 6641602571436743295004) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9150639001836842729524) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 8121032793) (lf 8560199068592405823526) (lf 8121032793) (lf 8121032793))) (node (node (lf 5570256915) (lf 774711501729923112) (lf 5570256915) (lf 5570256915)) (node (lf 3959840803) (lf 16643981414) (lf 3959840803) (lf 3959840803)) (node (lf 52232909905995) (lf 1130514568956166192) (lf 52232909905995) (lf 52232909905995)) (lf 3522861)) (node (node (lf 10537312397) (lf 128654404042796) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405471) (lf 1053947873035337792) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798918) (lf 7969732104954111623176) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615)) (node (node (lf 10846892702916925472774) (lf 12080332852) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 50032947060803) (lf 131948912361562) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 5682272796012252938260) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 864785690750451719))) (node (node (node (lf 11275411590) (lf 8633886960198017777692) (lf 11275411590) (lf 11275411590)) (node (lf 3288719403) (lf 12885639232) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 1130512368188047382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986864223) (lf 7969876249829001691198) (lf 7986864223) (lf 7986864223))) (node (node (lf 117110136283283) (lf 128654135607336) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751396) (lf 9150539925943575281722) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510338139) (lf 1130531062973005892) (lf 6510338139) (lf 6510338139)) (lf 3309887)) (node (node (lf 12819095707) (lf 864785693166534700) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 8560081958509419560968) (lf 8121032805) (lf 8121032805)) (lf 3457393)) (node (node (lf 2751782921) (lf 7527136372163099492404) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576127045770) (lf 136347495743588) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 7969687076654419230742) (lf 16175177961) (lf 16175177961)) (lf 12886040640)))) (node (node (node (node (lf 1204357) (lf 102263910252602) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 954862083760619572) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 8191246166121964421146) (lf 2023603) (lf 2023603))) (node (node (lf 918820095354028164) (lf 954848889621086236) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 14227914836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1130500274499485732) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 8560289168072744091736) (lf 3162383) (lf 3162383))) (node (node (lf 5972877321) (lf 1116985074618499112) (lf 5972877321) (lf 5972877321)) (node (lf 34638576115739) (lf 8265060184905422045248) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321433) (lf 6124949611188743929864) (lf 15101321433) (lf 15101321433)) (lf 3424597)) (node (node (lf 11208532131) (lf 963864884297777196) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9150639019429028773972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545428901930) (lf 8781695088973470040072) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 9060532324) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1008905279289163828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079631) (lf 1130493675819008012) (lf 16175079631) (lf 16175079631)) (node (lf 2023543) (lf 8781650068370359042084) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 85768752889884) (lf 1695879) (lf 1695879)) (node (lf 132503030833321) (lf 16643981402) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 855777395541000234) (lf 8120967257) (lf 8120967257)) (lf 3162407)) (node (node (lf 711654513434574986) (lf 8633886968994110799916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4094124061) (lf 9150548936441364922432) (lf 4094124061) (lf 4094124061)) (node (lf 107598678058756990325784612) (lf 7305586267904576503816) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3408225)) (node (node (lf 99517145063587) (lf 1116987273641754668) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294601) (lf 1117010363385954390) (lf 4765294601) (lf 4765294601)) (node (lf 15906480301) (lf 6272586616372495335436) (lf 15906480301) (lf 15906480301)) (lf 11275427880))) (node (node (node (lf 581639) (lf 774704903854850076) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 1103489670777962516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905708437720) (lf 7969786166841337839658) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161191059) (lf 7822230227550390878248) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 7527136375461634375738) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 1130511271360757822) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375413)) (node (node (lf 1302559) (lf 7527109346167288709164) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 9150666030031676768320) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 62129454243941) (lf 7010510420318724866056) (lf 62129454243941) (lf 62129454243941)) (lf 3391851)) (node (node (lf 783718705347707014) (lf 128654940913716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99739700883462732043010058) (lf 1117024657037197402) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268718) (lf 7231979442191768993812) (lf 131957436268718) (lf 131957436268718)) (lf 94567328956460))) (node (node (node (lf 352267) (lf 105563585773596) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 128655746220096) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 1130534358420930582) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652382) (lf 8781541996272953114686) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117110136283269) (lf 8633913988392851816488) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362510377) (lf 1053944574500356154) (lf 4362510377) (lf 4362510377)) (node (lf 6376087583) (lf 1130525565549002822) (lf 6376087583) (lf 6376087583)) (lf 3227975)) (node (node (lf 14966841503) (lf 9150449846254446313516) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 7305793433487435923464) (lf 66528037642281) (lf 66528037642281)) (lf 3391859)) (node (node (lf 2751766537) (lf 8265006135112823734324) (lf 2751766537) (lf 2751766537)) (node (lf 1495237412451287052) (lf 1080992560946430054) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085498367919587504) (lf 7305703369191469744150) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 116557293076564) (lf 1335431) (lf 1335431)) (node (lf 1044931881915941000) (lf 9150539922645040398388) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1695947) (lf 1130511267736879112) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 8560036937906308562980) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 963856088204754972) (lf 139275) (lf 139275)) (node (lf 62125695672337) (lf 14362034262) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973401685) (lf 1130534359360454692) (lf 5973401685) (lf 5973401685)) (lf 3293455)) (node (node (lf 729109) (lf 8855491090059883266088) (lf 729109) (lf 729109)) (node (lf 11584834534455804051482) (lf 7896161332227578953792) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1843421) (lf 6051198663690790535176) (lf 1843421) (lf 1843421)) (lf 3424599)) (node (node (lf 11476983971) (lf 8855401020266358947884) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366468) (lf 1053959967663145046) (lf 116561924366468) (lf 116561924366468)) (node (lf 130307900137643) (lf 6124985642184786214924) (lf 130307900137643) (lf 130307900137643)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 136348770959460) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 9150593965840568942644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107962574) (lf 1130507969470382092) (lf 16107962574) (lf 16107962574)) (node (lf 974951) (lf 8191147093527231856678) (lf 974951) (lf 974951))) (node (node (lf 927837191354269830) (lf 1053928081826037788) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1080961229026328744) (lf 131956428636256) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622509781) (lf 1130514568553513002) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 33537051025429) (lf 105564659515436) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074925) (lf 1080969471202115648) (lf 4094074925) (lf 4094074925)) (node (lf 61029942616103) (lf 8559964864919107715080) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 99517145063557) (lf 8855491092258906521644) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047159877) (lf 1053965465221333082) (lf 7047159877) (lf 7047159877)) (node (lf 7584211051) (lf 8560027917512914272268) (lf 7584211051) (lf 7584211051)) (lf 92368305684520))) (node (node (node (lf 1630343) (lf 98966515908636) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 12483067962) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486509076) (lf 1130534358286712852) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056379) (lf 8781505956480817807402) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (node (lf 4094074931) (lf 864793389882146874) (lf 4094074931) (lf 4094074931)) (node (lf 15101305045) (lf 1130522266477199422) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 4228112407) (lf 837764095402262572) (lf 4228112407) (lf 4228112407)) (node (lf 4362592317) (lf 963882477154910284) (lf 4362592317) (lf 4362592317)) (node (lf 66528037642343) (lf 7969741112153366380552) (lf 66528037642343) (lf 66528037642343)) (lf 3162479)) (node (node (lf 95668720124038) (lf 7822257255745224917044) (lf 95668720124038) (lf 95668720124038)) (node (lf 113813212455107) (lf 1117015860944076896) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385)) (lf 864790093830291508))) (node (node (node (lf 1400971) (lf 123155772080156) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 117661435084876) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1130496975293464602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 8781695118660283990078) (lf 3187075) (lf 3187075))) (node (node (lf 954862087049461892) (lf 918826689671823400) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 1053944574500438074) (lf 8120606761) (lf 8120606761)) (node (lf 123160269340878) (lf 999910175803162698) (lf 123160269340878) (lf 123160269340878)) (lf 3424585)) (node (node (lf 15101075613) (lf 8265060173910305767468) (lf 15101075613) (lf 15101075613)) (node (lf 13624729795) (lf 1117009263874228308) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803241) (lf 8781532959386884407304) (lf 136905372803241) (lf 136905372803241)) (lf 3252619)) (node (node (lf 57727649128457) (lf 8855301945472603127860) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 137999045009434) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091)) (lf 15033524320))))) (node (node (node (node (node (lf 548875) (lf 15704580202) (lf 548875) (lf 548875)) (node (lf 97318121824393) (lf 8265060178308352278580) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 138003608412254) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 8560181045397803286550) (lf 2056437) (lf 2056437))) (node (node (lf 42334217707533) (lf 136349911810076) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040468655) (lf 128656551526476) (lf 16040468655) (lf 16040468655)) (node (lf 135804116066455) (lf 1130514567479771162) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 8560199086184591867974) (lf 3318163) (lf 3318163))) (node (node (lf 86871553228934) (lf 92365688356904) (lf 86871553228934) (lf 86871553228934)) (node (lf 991273) (lf 1116994970223165498) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 1130534362850115672) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 15033958556) (lf 954857685043019820) (lf 15033958556) (lf 15033958556)) (node (lf 8338874188302428700867) (lf 1053958868151599188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549880488) (lf 8781541966586139164680) (lf 136355549880488) (lf 136355549880488)) (lf 3473785))) (node (node (node (lf 1335443) (lf 1117010364392734806) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9150548929844295155764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1130531058946473992) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 7969786163542802956324) (lf 991349) (lf 991349))) (node (node (lf 647199) (lf 1053928081825939484) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 131955757547606) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901719) (lf 1130512369261789222) (lf 8120901719) (lf 8120901719)) (lf 3195163)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 8634031095177303195712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 7969660047360073564168) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 1351717) (lf 1053936877918961708) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 9150593984532266614870) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224435015574619766954) (lf 7305577262904345001996) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 136348770959462) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 1080962874132447284) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 1130485979774369812) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7969876236634862157862) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 94569274638376) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 16643981412) (lf 3959857203) (lf 3959857203)) (node (lf 136354006221012) (lf 1130507971886301232) (lf 136354006221012) (lf 136354006221012)) (lf 3260715)) (node (node (lf 10537361549) (lf 123156845821996) (lf 10537361549) (lf 10537361549)) (node (lf 4362592287) (lf 9150593972437638709312) (lf 4362592287) (lf 4362592287)) (node (lf 65428391780423) (lf 6493992579054663139336) (lf 65428391780423) (lf 65428391780423)) (lf 3539301)) (node (node (lf 810740302977712260) (lf 112162266251316) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12101532535097922191368) (lf 131948912345178) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7449960527) (lf 7969786150348663422988) (lf 7449960527) (lf 7449960527)) (lf 11543830572))) (node (node (node (lf 92368171745412) (lf 8264952078723155656732) (lf 92368171745412) (lf 92368171745412)) (node (lf 1062944631225090188) (lf 112163071557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 1130500273559961622) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 7969876242132420296752) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 918836584605384762) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832738461) (lf 1130514570298343492) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 1564831) (lf 7822284272944942678060) (lf 1564831) (lf 1564831)) (node (lf 12953567408) (lf 1053954470105104460) (lf 12953567408) (lf 12953567408)) (node (lf 66528037642341) (lf 7231916385199915925512) (lf 66528037642341) (lf 66528037642341)) (lf 3375473)) (node (node (lf 3288670247) (lf 8633913994989921583156) (lf 3288670247) (lf 3288670247)) (node (lf 8634004080183119200394) (lf 9150666047623862812768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317723664432) (lf 8781695095570539806740) (lf 202317723664432) (lf 202317723664432)) (lf 12482723847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644104312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 9150503893848021368884) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 7010510430214329516058) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 8633941003393546321948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 14227816532) (lf 12819226791) (lf 12819226791)) (node (lf 9076770979996205891734) (lf 1130534358689366042) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 8781623065464292442182) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 9150593959243499175976) (lf 1543675913) (lf 1543675913)) (node (lf 34638710399003) (lf 7822338327135587500096) (lf 34638710399003) (lf 34638710399003)) (node (lf 23623114840) (lf 1130534363923857512) (lf 23623114840) (lf 23623114840)) (lf 3490125)) (node (node (lf 2886000675) (lf 8634031084182186917932) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 1080980466318491732) (lf 6778691653) (lf 6778691653)) (node (lf 58830516477995) (lf 8560262102494514708488) (lf 58830516477995) (lf 58830516477995)) (lf 3375485))) (node (node (node (lf 1089541) (lf 128652189450330) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 1053941275965472820) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 1130484879725854732) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 7969885242734605287460) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 8634085118581622439964) (lf 1695883) (lf 1695883)) (node (lf 106114751783081) (lf 835674) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120901717) (lf 1130531060959739942) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 85232590957989897477251082) (lf 8264952087519248678956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575931) (lf 8265105220901695832128) (lf 4362575931) (lf 4362575931)) (node (lf 57731139018789) (lf 6124994647185017716744) (lf 57731139018789) (lf 57731139018789)) (lf 3277151)) (node (node (lf 55528894341157) (lf 8634085127377715462188) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 1117010363385938006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726061) (lf 8559955859918876213260) (lf 15906726061) (lf 15906726061)) (lf 810740300963545128))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (node (lf 33538124849165) (lf 9150666023434607001652) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 1130496974890811412) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 8781559997477323096102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659219) (lf 8633850937998068514856) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 1130522265537675312) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 14832345237) (lf 131952938975276) (lf 14832345237) (lf 14832345237)) (node (lf 864796144299262110) (lf 1080969471202213952) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 108203214782563847118798886) (lf 8560027915313891016712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 88859811084653856798556166) (lf 123157382692916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 136347495743578) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 7010438369321756573716) (lf 132507192090831) (lf 132507192090831)) (lf 94564040146951))) (node (node (node (lf 1138699) (lf 8855247889082935050268) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1130514567211335702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986864191) (lf 8560172060188781084734) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516339626117) (lf 131952670539816) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566751380) (lf 963872581684478010) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510338135) (lf 1130534361507938372) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 14966579355) (lf 864785693300752428) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 963886875335639124) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 7231979435594699227144) (lf 66527500738601) (lf 66527500738601)) (lf 3482023)) (node (node (lf 7046766631) (lf 7822284277342989189172) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1080992560946430052) (lf 1679437) (lf 1679437)) (node (lf 132507057856689) (lf 8191048005539336503318) (lf 132507057856689) (lf 132507057856689)) (lf 13691347020)))) (node (node (node (node (lf 1335429) (lf 1053944576446644282) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 954862083894837300) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989319) (lf 1130496974085505032) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 8191327230915257237530) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 8634031075386093895708) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1130507971080994852) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 729111) (lf 1053934678895804456) (lf 729111) (lf 729111)) (node (lf 34638576050203) (lf 918839883811356736) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843423) (lf 7969624018563054534664) (lf 1843423) (lf 1843423)) (lf 3473749)) (node (node (lf 11476967587) (lf 8265105209906579554348) (lf 11476967587) (lf 11476967587)) (node (lf 116561924366530) (lf 9150666041026793046100) (lf 116561924366530) (lf 116561924366530)) (node (lf 1630361895557480490) (lf 5534689831825006821388) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 9328967780) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1008905279423381556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079629) (lf 1130494775330652172) (lf 16175079629) (lf 16175079629)) (node (lf 991351) (lf 7305676356389798494246) (lf 991351) (lf 991351))) (node (node (lf 1433759) (lf 1053928081826021404) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 15033204832) (lf 132504104607917) (lf 132504104607917)) (node (lf 794713) (lf 1130507971483648042) (lf 794713) (lf 794713)) (lf 3211559)) (node (node (lf 837756402579759242) (lf 8855247897879028072492) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362575925) (lf 1008911876090445888) (lf 4362575925) (lf 4362575925)) (node (lf 13134604253569890156580) (lf 7453160220494521352200) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440993)) (node (node (lf 99517413499043) (lf 1053936877919060012) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159879) (lf 9150639020528540401750) (lf 7047159879) (lf 7047159879)) (node (lf 1080994218401956012) (lf 7453178237092054122508) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 954855489039663144))) (node (node (node (lf 1122439) (lf 8264916049926136627228) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 117660227125306) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 1130512368053829652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1121531563521933528) (lf 8560081977201117233194) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403111059) (lf 810740297943646248) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 7822284280641524072506) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 1130512370872401982) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391797)) (node (node (lf 2080595991) (lf 7822257251347178405932) (lf 2080595991) (lf 2080595991)) (node (lf 105565935485086) (lf 954875277900152908) (lf 105565935485086) (lf 105565935485086)) (node (lf 66527500755045) (lf 7231871349203642138632) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)) (node (node (lf 783718705347707014) (lf 131953475846196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99740291179273090748661770) (lf 123152148234336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 7305793440084505690132) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1053936880133685292))) (node (node (node (lf 614411) (lf 112160655638556) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 131954281152576) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1130493676758532122) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652350) (lf 8560262132181328658494) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 810733704834072708) (lf 864783493472190504) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532533) (lf 1116994970223067194) (lf 532533) (lf 532533)) (node (lf 105784551419033653416149022) (lf 1130531063107223622) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293511)) (node (node (lf 12953313437) (lf 7822338316140471222316) (lf 12953313437) (lf 12953313437)) (node (lf 13624713411) (lf 1008922871206723668) (lf 13624713411) (lf 13624713411)) (node (lf 7584161833) (lf 7453367386077380771848) (lf 7584161833) (lf 7584161833)) (lf 3424627)) (node (node (lf 7046766629) (lf 864790091213045812) (lf 7046766629) (lf 7046766629)) (node (lf 182524098150412) (lf 1117021358502264934) (lf 182524098150412) (lf 182524098150412)) (node (lf 958547) (lf 7969786155846221561878) (lf 958547) (lf 958547)) (lf 14362435670)))) (node (node (node (node (lf 1597575) (lf 1053958870097805396) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 963869282344288308) (lf 1400875) (lf 1400875)) (node (lf 1695943) (lf 1130512367248523272) (lf 1695943) (lf 1695943)) (node (lf 1859763) (lf 7010528450110397169700) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 8634040082585348653084) (lf 253969) (lf 253969)) (node (lf 62126769446953) (lf 123159664394326) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288983) (lf 1130496976098770982) (lf 6510288983) (lf 6510288983)) (lf 3326223)) (node (node (lf 729097) (lf 9150666016837537234984) (lf 729097) (lf 729097)) (node (lf 11584834534455803985946) (lf 954868680159297600) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843417) (lf 6124985639985762959368) (lf 1843417) (lf 1843417)) (lf 3490135)) (node (node (lf 12013854883) (lf 9150548925446248644652) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1080981565830021206) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 6272559594774731063308) (lf 131407411962059) (lf 131407411962059)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 128649974824967) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 98962892423220) (lf 1417261) (lf 1417261)) (node (lf 16107962572) (lf 1130512367516958732) (lf 16107962572) (lf 16107962572)) (node (lf 974935) (lf 8560081975002093977638) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 1080949679992913948) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880044) (lf 136354475212896) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903762043093) (lf 1130522265135022122) (lf 136903762043093) (lf 136903762043093)) (lf 3326247)) (node (node (lf 1279055281468424212) (lf 112161729380396) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094074909) (lf 1116998268757950528) (lf 4094074909) (lf 4094074909)) (node (lf 57731273252903) (lf 6125012661583527231496) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 99517413499013) (lf 9150638997438796218412) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973254153) (lf 1080987063388209242) (lf 5973254153) (lf 5973254153)) (node (lf 62129856929839) (lf 7010528436916257636364) (lf 62129856929839) (lf 62129856929839)) (lf 92368305700904))) (node (node (node (lf 1122313) (lf 6862999529118679597084) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 12483084346) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 1130488178931875862) (lf 121510330785989) (lf 121510330785989)) (node (lf 958525) (lf 8781541985277836836906) (lf 958525) (lf 958525))) (node (node (lf 1220629) (lf 112161460944936) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 8633941019886220738618) (lf 3557187605) (lf 3557187605)) (node (lf 15101305037) (lf 1130525565012131902) (lf 15101305037) (lf 15101305037)) (lf 3227961)) (node (node (lf 6375596055) (lf 837764095536480300) (lf 6375596055) (lf 6375596055)) (node (lf 35738356260913) (lf 963882477289128012) (lf 35738356260913) (lf 35738356260913)) (node (lf 7584161895) (lf 8560036922513145774088) (lf 7584161895) (lf 7584161895)) (lf 3211631)) (node (node (lf 1384489) (lf 837768492777685044) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 1053965465221382240) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913457) (lf 7969885233938512265236) (lf 62129856913457) (lf 62129856913457)) (lf 963869285364187188))) (node (node (node (lf 1663115) (lf 10469802012) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 13690945612) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1130500273828397082) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 7969885260326791331908) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957683957892) (lf 7896161319033439420456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991285) (lf 1080966172667314234) (lf 991285) (lf 991285)) (node (lf 123160269340830) (lf 1130525565817438282) (lf 123160269340830) (lf 123160269340830)) (lf 3457353)) (node (node (lf 12886196380) (lf 918828888695078956) (lf 12886196380) (lf 12886196380)) (node (lf 14161600707) (lf 1008922871609426004) (lf 14161600707) (lf 14161600707)) (node (lf 16644964585) (lf 7453376393276635529224) (lf 16644964585) (lf 16644964585)) (lf 3375481)) (node (node (lf 7046766601) (lf 9150449850652492824628) (lf 7046766601) (lf 7046766601)) (node (lf 121509793849485) (lf 137999850315814) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059)) (lf 1106020))))) (node (node (node (node (node (lf 286739) (lf 15704612970) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 918833286741590068) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 138004682154094) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 7969903249436533407766) (lf 2007267) (lf 2007267))) (node (node (lf 24740957888517) (lf 8264979100320919928860) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452199) (lf 131955086458956) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 1130522264061280282) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 8781560015069509140550) (lf 3416479) (lf 3416479))) (node (node (lf 963857191810515078) (lf 92365822574632) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405189058732654632) (lf 8855491099955487916090) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 193520556818520) (lf 1130531064717836382) (lf 193520556818520) (lf 193520556818520)) (lf 3342667)) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1080980466318475348) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7969903241739952013320) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 1597587) (lf 9060532314) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 1008905279020679220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1130534357481406472) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 8560081973902582349860) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 1080949679992815644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 136353804124246) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6510288981) (lf 1130514568285077542) (lf 6510288981) (lf 6510288981)) (lf 3244315)) (node (node (lf 50031738740763) (lf 7822230229749414133804) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998013082) (lf 8855392024062220468288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15772442819) (lf 8191020976244990836744) (lf 15772442819) (lf 15772442819)) (lf 3490139)) (node (node (lf 29140078370853) (lf 1080958476085837868) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263053914246) (lf 117654590095446) (lf 113263053914246) (lf 113263053914246)) (node (lf 9224444022773874507946) (lf 7453151215494289850380) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1138695))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1116991671688282164) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1130488178797658132) (lf 14430150867) (lf 14430150867)) (node (lf 8121147497) (lf 7453376409769309945894) (lf 8121147497) (lf 8121147497))) (node (node (lf 1812127763) (lf 7527046293573482151976) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 15704342630) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007638) (lf 1130511270421233712) (lf 136354476007638) (lf 136354476007638)) (lf 3309867)) (node (node (lf 86322065875085) (lf 11543543852) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 1053947873035321408) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65428391780391) (lf 7231862342004387381256) (lf 65428391780391) (lf 65428391780391)) (lf 3359079)) (node (node (lf 810742502000967812) (lf 116560312827956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477237858288304136) (lf 136347495727194) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7449960495) (lf 8560081960708442816524) (lf 7449960495) (lf 7449960495)) (lf 11543863340))) (node (node (node (lf 9195012228) (lf 810733701544968220) (lf 9195012228) (lf 9195012228)) (node (lf 1062946280693858444) (lf 116561118134336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 1130507970141470742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 7969885249331675054128) (lf 1941725) (lf 1941725))) (node (node (lf 99516339626131) (lf 11275108392) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 954865382295502906) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826911) (lf 1130522266879852612) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 1826975) (lf 864785692495446060) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 9150639015030982262860) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 7305703361494888349704) (lf 7584161893) (lf 7584161893)) (lf 3408241)) (node (node (lf 26940786663433) (lf 8855274923874838855732) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228362) (lf 128649974825060) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175194345) (lf 6272586621870053474326) (lf 16175194345) (lf 16175194345)) (lf 12483387450)))) (node (node (node (node (lf 1106053) (lf 16644137080) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 954862083089530932) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 954848888949997596) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 1130494776941264932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 8560289158177139441734) (lf 3178765) (lf 3178765))) (node (node (lf 188437) (lf 92365822656552) (lf 188437) (lf 188437)) (node (lf 33539064487963) (lf 7896125303430559924288) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025212121) (lf 5460866824533992112136) (lf 123710025212121) (lf 123710025212121)) (lf 3375445)) (node (node (lf 3422904355) (lf 8855392013067104190508) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 1117009263874326612) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 8781623031379431981064) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391869))) (node (node (node (lf 872488965) (lf 136348502523994) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 1080962874132348980) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101190349) (lf 1130485979237498892) (lf 15101190349) (lf 15101190349)) (node (lf 2007253) (lf 8191264186018032074788) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 8855446047466539712540) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 15704342618) (lf 132504104607919) (lf 132504104607919)) (node (lf 729173) (lf 1130534359494672422) (lf 729173) (lf 729173)) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 810742497637990444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124085) (lf 963875880085143616) (lf 4094124085) (lf 4094124085)) (node (lf 13134604255219359170628) (lf 6493929528659879837704) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 9150593961442522431532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270597) (lf 1053959967663243350) (lf 5973270597) (lf 5973270597)) (node (lf 16175177933) (lf 8781316788803793485836) (lf 16175177933) (lf 16175177933)) (lf 810740301231980584))) (node (node (node (lf 188423) (lf 6862963500321660567580) (lf 188423) (lf 188423)) (node (lf 11068316686594672508964) (lf 105565599039546) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 963886882651390098) (lf 1130500273425743892) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136905775456473) (lf 8560262118987189125158) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 136355146301546) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 1130525564072607792) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 14832345229) (lf 136350985551916) (lf 14832345229) (lf 14832345229)) (node (lf 105565935583406) (lf 8855491103254022799424) (lf 105565935583406) (lf 105565935583406)) (node (lf 108203214755541699262988326) (lf 6272640657369000624136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342697)) (node (node (lf 10847144907794660253702) (lf 12080414772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829979639883) (lf 1080992560946430042) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 7969669061156398088212) (lf 132507192090799) (lf 132507192090799)) (lf 94567060422700))) (node (node (node (lf 106507) (lf 9150395794262824747036) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 12885721152) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 1130522263792844822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986733119) (lf 8781532989073698357310) (lf 7986733119) (lf 7986733119))) (node (node (lf 117108525670533) (lf 136350717116456) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098977826827436180) (lf 102261293006906) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338079) (lf 1130514570432561222) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 12819095703) (lf 8633941012189639344172) (lf 12819095703) (lf 12819095703)) (node (lf 5570650179) (lf 8634040113371674230868) (lf 5570650179) (lf 5570650179)) (node (lf 7047258153) (lf 7969849198544423469064) (lf 7047258153) (lf 7047258153)) (lf 3506545)) (node (node (lf 3288670245) (lf 7896071253637961613364) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 1117021358502264932) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 6494001593950499291158) (lf 16175177905) (lf 16175177905)) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 105562445217856) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 8634031088580233429044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 8560262112390119358490) (lf 2056403) (lf 2056403))) (node (node (lf 918828892453707914) (lf 8855392004271011168284) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401685) (lf 1130514568150859812) (lf 5973401685) (lf 5973401685)) (lf 3244303)) (node (node (lf 172041) (lf 1080956277062680616) (lf 172041) (lf 172041)) (node (lf 32439015923739) (lf 8633995066380284166208) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305049) (lf 5534689829625983565832) (lf 15101305049) (lf 15101305049)) (lf 3490133)) (node (node (lf 12013838499) (lf 963864885103083564) (lf 12013838499) (lf 12013838499)) (node (lf 112163408068740) (lf 117654455795798) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407546245323) (lf 5682263784414951669772) (lf 131407546245323) (lf 131407546245323)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 131950724382820) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810634) (lf 8634085131775761973300) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15034073292) (lf 1130496974353940492) (lf 15034073292) (lf 15034073292)) (node (lf 8121147495) (lf 8781415882289246978086) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 1080949679992897564) (lf 1695903) (lf 1695903)) (node (lf 132504104607913) (lf 15033221216) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967257) (lf 1130511270018580522) (lf 8120967257) (lf 8120967257)) (lf 3227943)) (node (node (lf 837756402512576650) (lf 9150395803058917769260) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362575917) (lf 105559827890240) (lf 4362575917) (lf 4362575917)) (node (lf 13134604255219358924836) (lf 7969669054559328321544) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3490145)) (node (node (lf 99517413531813) (lf 1080958476085936172) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973270537) (lf 9150666042126304673878) (lf 5973270537) (lf 5973270537)) (node (lf 1957999) (lf 7010501415318493364236) (lf 1957999) (lf 1957999)) (lf 92368037167144))) (node (node (node (lf 1237127) (lf 774704904660156444) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 12482986042) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 1130514567077117972) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905574121688) (lf 7231979454286396899370) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12013723795) (lf 8264952085320225423400) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 864793389076840506) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 1130514569895690302) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424565)) (node (node (lf 4228112411) (lf 7896044227642150830124) (lf 4228112411) (lf 4228112411)) (node (lf 105015844126878) (lf 9150539935839179931724) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047274597) (lf 7305658325498614562824) (lf 7047274597) (lf 7047274597)) (lf 3457387)) (node (node (lf 92370185240710) (lf 136351522422836) (lf 92370185240710) (lf 92370185240710)) (node (lf 99740291233317385855918090) (lf 1053965465221365856) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436039342) (lf 7969876226739257507860) (lf 131957436039342) (lf 131957436039342)) (lf 12080701492))) (node (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1130494776270176282) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 8781623061066245931070) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 954848892909928580) (lf 8265006128515753967656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705077) (lf 8634085135074296856634) (lf 8120705077) (lf 8120705077)) (node (lf 123710025162959) (lf 1130534361642156102) (lf 123710025162959) (lf 123710025162959)) (lf 3342663)) (node (node (lf 15100797085) (lf 7896125292435443646508) (lf 15100797085) (lf 15100797085)) (node (lf 14161584323) (lf 116554944168020) (lf 14161584323) (lf 14161584323)) (node (lf 8121032745) (lf 7969876220142187741192) (lf 8121032745) (lf 8121032745)) (lf 3473779)) (node (node (lf 3288670217) (lf 864790091347263540) (lf 3288670217) (lf 3288670217)) (node (lf 13758980293) (lf 1117024657037197414) (lf 13758980293) (lf 13758980293)) (node (lf 974947) (lf 7969849206241004863510) (lf 974947) (lf 974947)) (lf 1138778)))) (node (node (node (node (lf 1204363) (lf 1117009264881107028) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 8265105214304626065460) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1130514566271811592) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 7969759141945038684196) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 9150548916650155622428) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 14362116182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288983) (lf 1130500274633703462) (lf 6510288983) (lf 6510288983)) (lf 3227927)) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 8265096213702441074752) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 15235080355) (lf 1008900880974168108) (lf 15235080355) (lf 15235080355)) (node (lf 6912925767) (lf 1008923971121053782) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234498250) (lf 6493920523659648335884) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 128652189450342) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1053941275965554740) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7231979452087373643814) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 8855491083462813499420) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880040) (lf 835684) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 136904298930391) (lf 1130525563669954602) (lf 136904298930391) (lf 136904298930391)) (lf 3162411)) (node (node (lf 1279055281468424204) (lf 116559775957036) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094009373) (lf 1008911876358930496) (lf 4094009373) (lf 4094009373)) (node (lf 61029808365639) (lf 7305604282303086018568) (lf 61029808365639) (lf 61029808365639)) (lf 3424613)) (node (node (lf 6641602578041397330052) (lf 9150666019036560490540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7046995977) (lf 1117015860944044122) (lf 7046995977) (lf 7046995977)) (node (lf 7584211047) (lf 7969759128750899150860) (lf 7584211047) (lf 7584211047)) (lf 1053934681110429736))) (node (node (node (lf 139273) (lf 7527082315773431414812) (lf 139273) (lf 139273)) (node (lf 792728653582860428) (lf 128655343566906) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1130493676490096662) (lf 121510599237829) (lf 121510599237829)) (node (lf 25502318652) (lf 8560262121186212380714) (lf 25502318652) (lf 25502318652))) (node (node (lf 3557007381) (lf 116559507521576) (lf 3557007381) (lf 3557007381)) (node (lf 4094074917) (lf 8855301948771138011194) (lf 4094074917) (lf 4094074917)) (node (lf 15101304989) (lf 1130531062570352702) (lf 15101304989) (lf 15101304989)) (lf 3277113)) (node (node (lf 6375858207) (lf 8633913990591875072044) (lf 6375858207) (lf 6375858207)) (node (lf 4362592305) (lf 1117004865827717196) (lf 4362592305) (lf 4362592305)) (node (lf 8121032807) (lf 8781397851398063046664) (lf 8121032807) (lf 8121032807)) (lf 3244399)) (node (node (lf 26940786663461) (lf 8264979113515059462196) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 1080987063388258400) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723713640) (lf 8560181044298291658772) (lf 202317723713640) (lf 202317723713640)) (lf 1008905281637974068))) (node (node (node (lf 1155085) (lf 10469818396) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 123158993305676) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 1130507970409906202) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847))) (node (node (lf 954862087519248516) (lf 954855486690852904) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 532521) (lf 1116994970223149114) (lf 532521) (lf 532521)) (node (lf 123160269275294) (lf 1130531063375659082) (lf 123160269275294) (lf 123160269275294)) (lf 3490121)) (node (node (lf 15033680028) (lf 8633995055385167888428) (lf 15033680028) (lf 15033680028)) (node (lf 15235342531) (lf 8634085149367948017748) (lf 15235342531) (lf 15235342531)) (node (lf 16108036264) (lf 7969885227341442498568) (lf 16108036264) (lf 16108036264)) (lf 3408249)) (node (node (lf 97318121824421) (lf 7822338320538517733428) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738501) (lf 138000521404464) (lf 14832738501) (lf 14832738501)) (node (lf 679987) (lf 8560172038198548529174) (lf 679987) (lf 679987)) (lf 1138788))))))
set_option maxRecDepth 524288 in
private def p28993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c7c6c77b0d2d3e2e7c58c8902ba31727c5c15502b231c27c4c111182d00061388659053e3d1c3668001009e014c33d8c6318d61afc77a82250b1631b27c3c07100e631ea7c2cf7d18c53e0e63e815518c93e06632810f189d3d0e03b814b1e853dfe38083d48d531d843544f7d821e31327bdc165017523c632d821f0b8623c27bac659119a170c4654f6d851a3d527b5c16506ad0276330865b0cb202747b580771eda3dd41468f5d04c2066c11d4f759eda326c65781e11eda0274330865b1eea054c7ae82611ef30a241ab4f759eea3d746684f759eda32bc7b58077013a08f4330865b0cb20a541308289047600540128221191a01c47ba8f7301823ae46134f77890e041a7bac65b051219647b580770476006c2068f41017605cc6854f7384da014432d8f719e8e0d641a74f6d82ca3db27b7c1450f9d3db67b5809d04b233447b68c270182013412b8cc304d608f432d834f06ae0d641468caf03ee063414f86cd0cf61acc0e54f6d9ed6010c75c4f6b813a3d747b4c6610cb61964131826700f60a247b3c195047502767ab8cc31eba334404e8243188601dc11f8c9b00863cf4048814b18b6010c08b8067184d3d960538f638d4a3d863c586949ebb059432d828306c60d4a3e7c65b0f9b01e409a422182d63cca0e4c0cd020902760e4809d03ba08840518c9b03de0d8c6684221813a077430c860505d60bb402381c3032632bc0f281eb184e3b2466841c982ca196c1a9809d051a0a0c65781e519a1027632d8165069e0d647ab8cc30cb607244ac8659134a08843e787cd013a01cc7a9828319a23af46858f411eba3d1a0e4cf570392330a7afc79d0ee13d5e32d8659038301ec0e041c9814201cc7a883590392059404e865b1eae0d5a7aec0bf0182310c6138f5b8072019a7abcf410cb202ac05c8269051a0a0c7a48caf19a232340288f47099a02fc7ab8d009eb30fec1f34f5787ce0fec62141c9839202827aac1651ea7196c1ab4edb80fa3b6a0e4cc73009e059432d8f41039201d42668c8d1ea20d641ab80790cb604d404e8269050633447a380bf028a310a7a8c65b069d1a1634286ba92af0cb432f41c989d613c42738165128e301c32d86590c2e1834680807d1dea07242488cc3132a255c4cc85230b1e1d44346878d1ea2323409a8137004e0fac05c817b06a53d46188865e9e9f1e7c3a9c7910ea53d2e35d80a70d0a1a6a7a4c65b1e91072632d865903830a2411b40a19d7a342a04ec65b02a602747a58356813b0274646815518e6015c0a9894701420412051c1c1002a0722050c1dd02aa31cc32d86190c0a004c01280cd0386326c17781ab1256049c490409d82a6028404e865b00f204d409b81430272051400980d518b6310c639803501161a4433f86cf014607740868ebf184d028e0a980a3013a196c7a5835306b20d8c14f8cd09e9b06340e54f4b82a6196c05580b9051a0a0c1448f4b195e33446618d0b031a13fc1a781530146028404e83591e9a0a7c64686cd0cf61afc0bd8223024e04844294f4d8cb605ec09a4f4b8cb605740ac8c73191a3d2606a81369e8f0a7c7a2c0a70d9a1e243494f43808202427a0c659082a104479fccf71dea340279ec65b015e02c41ab4f3b8c1a18143284f3988c603ea79bc059051a1dae0c981d48d131a243b54ea18c6a19d4750864c9e6b005c01481be9e67196c1a8c079026d0d3e1a880b5069d067e31784bd0ca506760ce819f0c411a2e34587869e6318bc3344f2f8c6e157c3264f2d8c6a19da795c64d0c4a1a1c3bf46d58f221b52794c68d1e4f1e3432f4f258c7e0e7c23c4f198cbe142c78c878e9e47142439986878d0e1e3c32f4f218a1218a422087350e26115278fc62d088e12f407884689e3b141c78dc7111e331e443994f178926142278ac62d0ca51dd63ba86008e271e0c3894f138e4e1ce43724f118e1e3c3e3ce871e9e1b1c7c3ce877c9e1711e438787198f3a1c62784c65b064a0c9c16a82348daf1e0c36b4f07855e02ea30ac6150c0e3aca782c28904653c0e33985df0f361e743b24f018f021e0c39a4eff8c52125c2208452832f065c0ca83289dfb0c94194807b032a0a2411a4ef989b63be277dc4dd1df3061477bc17f02ca0d9277ac07d08460dec1f54ef38c620baa778c2a30d663bbe3c486cc8653196c1944eed816e05fa775c05b074d3ba63b086a09dcf0b3c1754ee582ce13fa771c0ad016600aa770c6270a6e3b7e32f873f0f061e4a1d2c05b08460e9276ec07d0cb2308c76dc42507d53b660b1817c9daf13ac2854ed582c605fa769cebd1d893b4606680f69d9f16cc33446578c5a195a766c5151d97107c21d4ec980aa082c034448f80aa083c0344489891e18442444ec78a3619a2762cc1f099a308a761c4fd09113ade03e83751d6d13f620e805b06e60e9a27dc4fd016e13ea760c41d08753afe02a80689d7b059c28a841f09fd3aee02a841d074d3ae602a80669d6f0fdc20d83e29d6b185c3048eb389ca19a2758c3cd09a23abe32f871f1d5b1e743c64eab8efe1cf63c8873c9d53197c364876d0f293a9e30b86090b663a9626e86689d470f3426b4ea18efa3a7e3ce879a9cf32c9c19b898e9ce31124225802a9c8739e473885491c853a760cd828703b53a6e274844509a13a6624e8e949d2f0a64127464d8c4a193274ac39f0785) (ReplayFast.packedGroup 6 0x1440c68153044a1ad43afc78b0d811a3604e8f6d03ba026c090816f053613bc2c58659099a2f22277c07302de170432c8ef51e92015c6428ca719fa056420c8f730943030405f8c1f1eb630fa14dc0730b82196477a8f4904e2077411e823f048612842ed8299053613bc6428ca719fa0564028815308323d2a329cf8d0d6d13be0ee86590826162c34684ef00a2194c41544ef83ba104c2c5868d00e619647dd807709de1a0435b815318ee323c20e84cd008610ec3af8b3889df01dc32c8697014e056427784f318ea2eec59c80430ebf05ec048468d80e6310464c8cab00ee010c028809502a60fb420186b519d219fc1b58f7e894317047a4827103ba1284209858b0b961d7c34086b70d1a32ac3aec05102a51a360ee8659107a2f240a98653899a31da250c243047e08f403985c10cb23bd41388c3f194e325c67e805102a6010c20c86b50d6e19fc34086a50ebe172c10f84a08b8310a47d844a180ee196477a8f49190a10740488fb1027233f40ac8129018a3d0c62b412182de3d2404e809b04e207747b686610242128403b8653047a08fc12085c10d1a17cc2a88f590eba162c6778c970086083c04a8c1f08060ecc672475d9f8a01cc7c486590b962f9c3ae875f0cfe1a0438086b702a63294653836d07aa1d6e1c58ee08b8308fc11e80731f1209c40ee865916060a6c10f8bc90b823d643ad80a7024e13cc75e8c888eb701dc0398f890d2a1a5c33f86810e021adc0a98ca5194e323c1b683d500863eda346c65b0cb23ecc5f94653894204840398f6d1f1205bc7a4809d013609c40ee865318ee06340a986b50cfe1b04112858b1eb23212329c661024208743298261034a12840398f6d1f1205bc7a4809d013609c40ee83411eb23f14346875b194e06340a986b50cfe1b0411285bb117a3f34681475b8cb619642c58b0117922fcc5f38311024a177477088bb0716023c5b2468d8cc20874130827103ba196c32c85db0be615ec1078d030b162c045e48be717ea172c26686270eb63cb433d879b0d9a1a34150878d12ad340e6538c1f02a603047784653894204840398f6d02de3d2404d81dd013a196c32c89a312ba26d42c585c51eb2329c6428127024a3dcc42b80c11f9a3b4a250c16f0136027432984a10832105c75e8cf28ca73d2402b86170c1a030405f8c091d7a3f340338ed5002614747bb44a19ed204847b6809b03ba02747c4816f1e9209c430b860d0c0a3af47dd824313463f4432984871372265c27884a11a053eee0398c35186231047e1815282433db40908257197230547dd83b7197a3f460b78f4900ae198c28e817f039205427ddcfbb02423db412b8c15197201dc1d98cb70806011404a4fbb82423db412b8c1519723da41db83b3197a32dc2018fbb0172147421b42578cb6196403d8289046e095c7b4412180ae196c32c812100f60a2411d801500cd04867b68f8902de3d2404e809b04e207743308f87193a31ec65c84171f9a048445e85f3041e09846488189039a1acc33d86cd1f9e30dc05f824b05453f3e03b80390121048613881dd0cc219642ee8cc1041e09846488189039a1adc3408697160604842dd88ba8243048409280a70536268a581c65b0cb216ec58048bd8cb62f2c581812511793f3602b8fcb80ce3f263318039007605427e3c5bb136d3d6620d8f589f8b104c20b8cee9f871adc0ac8fc18d023efe34b80a684af01dc32d8659051208dc12b82129f7b1dec3794fbb82de3d4a7d2c6bb0e5e1bd27c4c05100a632921f7c1870475054e0c681cc81373db404e83ef02a63e2402b8f5b193e05bc7df8cb1031a3d2463e8057013609ec02881dd0cb6305c75e8213199e010c7d2867f0d6a07342a48357199202e427e83ab198e12041de8ccc9f4b01dc7d486c10e023e947ac8ccb0b16133411283d7047a3ede1f680949eb301dc32c8f589f1331947c483ef1f6b01547ad4fb3843e2c0a7c1c36d08ee0e820a9c3ef00ee02747d48f6d193e09ec02881dd1f06054c0b58c7d00e23eda7c1c3ef00ee3db464f809d1f7a3efc6588f53016202e47d98f831f753ece0c68fa904f601440ee86591e9231f47da81cd0a92332477a8fb31996029c2c586950cfe1c047d88ccf099a0f641b383a69f6b3d2463e8fa904f6014435b86810d2e3ed40534fbf80ee196c32c8289046e095c11d80150036019c1094fbd8cb61964038807318fa32c47998289004a08ea7ddcfa904f601440ee8fb7814e1a5c34086b700a2196c32c81cb1e9a061c6588faf851208ea7c1cf6f1f050fbe04e8fa91eda327c13d80510cb63da461c8f5700de32c41a783ef1f5e0594053835701723edc6328f8302ba1f3c6678fb982f613fa7dbcf4918fa3ed60ac8ebd199d3ece7a48c7d02b2333c7d8c4830a053ebe13d805103ba3eb634b86810d6e3d321f7cf691eae32c461c8f6d193e027405e8c1707de3eae01e8eb887df30e4649824707de33242a4894887df30e433186610cb23bd427e8ccb198e102c2c583ef12fd3ea632c8413082e3e9e6658ef519913e9620c841b083a332c664858b06da13341ec4f4980f23d227d1c03b1d7100060398243017e00027d0cc831dea3212247c03d091d3e7e01e80689f3b1e2c3674f9b80763afa7ccc07d1f2f106c05d4f958cb61964530894d043e2b327c9c05903a93e4602c80689f1f)) (q (ReplayFast.packedGroup 6 0x31661488f5289e7049c2798c88987b02dc2ec4bed8cb2176245ec42101751ace14a80010d1b0a447aa4221819e08822a2c54517da30da340c65919763bd465c467b80a209c405386970d021adc349867b0d9a196c34681528cff06342a481d08a8f1dec35b45458496090c64844a18cb2307c77a8c1c82e7162c65341218cb2104c20b8ca71dea329204dc04f014e3e3c08140019eda02740ee809b024222f40b98ca70cb23bd4652841718c2196c1a781651eaa0d6405c82890a8e3274000854482e705cc090809d0136196c32c8f3d069e3d5405580b90512128477a83eb002e0dd433f8c6b18d20ecc0338c0c8cff0d640ee867f0222019c60a467f80a209c432d8f4d0d6619ec3668c3d017e2ff42a48a5d0b76087c15044a18cb60d3c1ac8f3d00a205cc45e809d013609c40ee867f031a072c359867b0d9a128461ec271186716ec1534c038f3a1b8229fc53b0a9233d212bc51d030505ce32d834f024214fc0b9825718c505ce29f88bd02423db404e867f02e6095c64e4957816e0d5a0b9c6591dea05cc1448c03197105ce32c8ef500fa196c30b860d06ae02dc0b983eb092200a411d8cb9197e152423b8bae8cff095c65d453f917a048404e809b04e207747b680730a7e31b4653804f031a3d3435a867f0d82089411e8243187e3d0c0878c568a7f3db40908f55017202ac10e8359013a026c32c83eb004e08844ab8c3318c214fc1078111182530ce32c8ef5043a077475e8f8b185e2ff46798419000130be32c8c038a922b1a4abc6610be6255a5fec65900fa3bd41f383fb18792f9e3608f9d054522f645e809d0826048404d81dd0cb619641a781651eaa0d6405580b905122f9c631858b17fa00046178f6f18ba300c11e823f18be010c048817b09fe31c42668aae9807162c03a827103ba340c41e4bfd813a04847aa828917ce318c2c580b902ca196c1a7809b0cb22ff43e78f6f02f63da461784ff048631c427989a497fb04846014be782423d5405c81650cb60d3c5f3815d17fa300e75e8f8a97fb3ccc3e780cf02f613fc0878c5897cf04847aa82890cb60d3c1ac8165117a027420983c90136077432c811117ce2ff460a858b00022abc6048f6f1da6303a5fecf550512196c1a783591e7a104c0ee86610cb2083c1308f5b1f463df42c5800112962fb611f8c3297cf19842f989570b1633042ee853b1591255e32c8acd0b7e2b1a45ec09d0242026c7b686610cb218343028c6104ae32742c5853f0222304c10785f3195a19442ee8bf317f215545f6454782aa057463b8cab1f721f3a29fcc9d0cc219641308c8f047e252a12bc2891ea904867b6865b0cb2095c09044ef994e15246774121824205bc7a4809d1eda3e1c45e853f0a8213bc65385c30a8d1cae7a282a28a8f3db404d872b013a196477a8ca50a7232b42df85468e5702fc2a24547813a3db432c8ef5194a105c7c4809b04e2077439582a30d9a19ec2a389a510573d647b4472b848615167ac8c3489df02747b6816f1e92048429f88bd1f0e026c0ee86590a76151477a84ef19fe08f411f8243192e30fc1078c1f1e86045c62b4545813a15240c6809b04e2077432d8cef0e5620ac11286bf0cf61b341a78359053e02fc2a2482b8b860272395c09d0a92026c12185459eb230f22a0c65918ee32142a48ef5190514fe45e816f1e923e1c090809b1eda02742c5853f18ee14ec2a48c8b1906150411f8c75041e303c02b841d09fa0eac6408481077a321a2a0c18d17cd14fe04e88bd02de048404d8f6d068215047a48f870b161cac65585c1194a151429f85391f1232b45fe858b082609c40ee86610cb619644158f7704820c442a3895f0cf609840db85bf0d9a279419a82a09057198432c8f71034a08fc13089a48e57104c02b82710cc6196430b860502b213345e1872b194a107427e83ab194612041c689568e571964415836d073e0f64380867f0d2a1cac05384f5018214146098fcd1da9151e34986bf044a089c0c58127191e029c10780c11825150604e88bd02de3d247c3812101360d042a385490a82340c1208f77180617046024ead8c02197c75687709eef19dc7b9c65f1d5a1e6a7b8c6610cb216fc5e785f30af62f445e186250a623cb47afce9f0e75340e0c6858b17cf09c40ee865b044a1afc33d86cd069e0d642df82a096cb18047af873a8a83048404e853b0a8222f40c680510b1605bc7a48f87013609c40ee86610cb619642668af30b7e0c445e785f30af62f445e1862516ca0894360867f0d6a072a5b2c23f16073b7c29847938f26197a4abc46716f122f60b78f491f0e048404e809b04e207747b6865b0cb2327463d80510a9232e477a85c112ae32ec65f841302b2029c349867b0d9a1a361a783590b7e0a9a14dc043012104860b78f49013a026c13881dd1eda19640908ef50b820a6c3468c9d197e31ec65d841900ea255c028816f0b8232fc32d8159117a3dc24abc057018202fc60a8f5b186d22f60b785c1197e13340ac807500a23d2411e88bd014e030405f8c15186e3f347e748bd847a01d4028865b0d2a1a5c33f86810d4a1c0435b81cd000e002c1ab812b07a602ac09c83ed0112025c61b468d8cb6196412bc07b051208dc12b8f6900ae3d6a14dc16f024217047a4809d013609c40ee8f6d053613bc2c5883d18ee1a34655483d80e6) (ReplayFast.packedGroup 6 0x407611f8c90a037196414885d8a0333d7466550178842405632c828b0bb1404e66983bf19bd404667483bf1a0d403e685847718e540367ac8c429fb7337461d84cd1fb5402e65f8c37099a3d6465d500998e633840638315025d401e6338c6d1fc63fba7c6c6711f191a767fc8cb4844f1a74053418f862a162c26684cf044e08a4602866d067e063a802cd0b099a3cfa801ccf70ce233ca7fecf7d17da1a042098cc29f173e2c7fe4f3f8cb23cfa800c65919aa337477a84cd19ad3ffe34084cd197d3ff665a827719c13fee1d9837519a53fe67f58cc29fef0fb41f34191876633b20c7c191031e3ab27fac8051fe7340c6464ff1987e310c2668fef8b160f627f6c6711a013fae3388cbe9f1709d47c54fe9876632da7f3c16702ca33727f2c33f1d593f8e13a83150012002c09783d104513f863388cce9fbf3bd467e4fc59f8a33dc2078d009fbb1a4c0534fdb9eb2335a7eccf8f04de32d27d0c659082210547d04fd78cb2104420a8cd71fab3bd466a4fd39fa609ec13e8ca09fa732bc13c8ce086e3058c1b84fd187d633cc1ba83b319d13f3e1ba8c81876632021b7c67119690c5e65b83b30d010c462c58af307b20c4418b866b06dd3f0e2c58af29e973d2c0e64371822202dc05a86591f8604440b38c71016a19c47aa8c6686df0dbc1b88eac9f8717646394fbb8b1632d23b9c7910ee618027dcc34311b13ede2f882be868f0c541a34f75816a02a432c865b030e06347ba4f9599861bdc64d4f8f84ea09ac6624f8d8b1633f27c5c27d19853e1605b80b517d93d0620c8f408ca7194c0e74f678cb60d0c52b46e18dc22b727b0c00d014e3d8433e469b8d36088c363c72f0d8d324e32c865b192632c403d8f669ee30a142ec46f7832a3dc2355c15700e21aaa375c6ed0ded095603b86590cb6095411b46ab868e04a4375872f0d553e0634a80a69ec70c540538f6302513dfe658831519893df603d87809ee3196432d807b04a608e2777c3150445311e22284e909a51c8602c8720988b01cc11141198232044c62247818cb2196c7774035806a1e046234f0180ee096414d4eef83360a1c11d4c4981be038c44a403581ba312401a82f9006a077432c87e3022e01ac6074c498c0a186417648eb8502074a402c8eb100a311c0b481111889201608b880511d6303c6058169021e3032402c8eb006a20140ee86630c0a186432c861700ca00f401f82ef08da2b044e98a950356038c62448eb8cb61e0438fc0790e3d201632c88048f0300d40ee878118ba04447cd8c0e8f03015c01a81dd00d6018c607476b82c60412345c68b0e2d1c86140876a8e3b3c0428447118f3e1ace3c887208d231e0c3c040358cb200d447542218d36029a105cc7f02d2319a0a2c71d0e721e9209ac7910e2100d60a2820b04423dc43598eef02d2319c0278cc50cb2196c0b08137026a3dbc0128027019e04e461d8c5100de02fc01a808b0d221e2c34a8f7d047602e4134828b07d6338466b8413014e3af40ae8cdc9efb198432c826312953dd611d8cb49ddf3bbc370c3590cb2196c3704f718442196432d8c7f1ee20d64370c6e114bd3dc61108c7f04163bbe1b287d48d7f1afc777829e8fab196432d87d49e8b196432d895f068625ba3eac6e115b91ace330865900f601dc13187d48443082c11086b318f9082e0a28f5d04151b8632c834314e5082e32c820b0562252a105c65904160acc4a5420b8cb229cc10583430c1a181432c86e1041a194466f878d95822b3c2b28acc8dc31964302861905d60bd44e94145828a082e32c865b14bd05161058221028a1b843ce878d06623d127adc63d09da19da7a2cbfb0cbd082e1058c7f1e8a082c63f816918ce033c0878c509e93335c2098ce0880701e432c865b08053d160b08f328f1f09fc1b24403847208dc01280b51e65082e1058341047a196432d8343080601e40b48a7306ca05841568137046e033c7c24403847a196432d8c7b080601ec0c38238828b0cc40a2820b063e0b2c162840300f2181430c86590cb6274c176871f82c2033c09b4403847a196432d8c7b00f608e411b8015005206540cd80b904d209fc14583eb18ea31dc63e8c8d190a092c02881cb00ea104c61886bb012a1cbc1f6870507aa0dac2018c8084170d0410583430e3e08f432c878f06ca29ca3c7c6050c1a19641068651191629cc56782b71f2a1594560471f847a181430c8c75048e30c4175865913a60b8c7a18c4684170d041988343041601e430286190c1a196432d8a7306ca08340b08651026e2b3c06782ed06a70bf44e9420b80f2198c30286190cb2196c30b82eb13a62abc539862b02c204dc09a80cf02f62ae4275865f0f1a1e3c3ce87910e3e1ccc26985090886124c2348a94828b0cc418e8353028a08846078fb51862091c1218c75041631f20a2c23d18fe30647a28c3b028a3f3a7a2c247048632541058cc486a7196c1a98c7f00f205a46338f3d82c23b5609b80cf021a31420b4c1691e910d4e32d8f2904423b540b283529dab0d8c11e8c7d048630c47a18117188d08860b582211e923b547ae8f809e530a4414180009dab05ac32d829500023b4e14883569d8b3ca4370479b8f3a1e6c7964c918d661a3404e8c911ee9340e63d858b190932467b686b31e7a07940f781f7191e3e7c6094c69807a3afa62fcec5181d))) (q (q (ReplayFast.packedGroup 6 0xdc432d90030a8615244138af1062a4046338900b197d150e34a878b0d821a940ab802f00e2196c6858c070f020c540c6812d025e088c578866f0196032419f85431d590fbe2108fd307de107480143ef9ffe055c038804d014e1a5c3bd86b7017202b401786590cb640442a48af1062a19c465f83ef03a140460ab8071009a029c34a878b0d821a9401786590cb6342c603878108363fb418a8fe5831a2bcc096812f0446163433780cb01923f92806c6f10f161c021f3c07d07cd402e13f90229fff32ac3388cae9ff730ec0458cb49fd3055c017807100120db40978315062d3f6e1dc8cde9f83196413485d8835f0dc427f81af06ce0db467a8f958cb23dc603e83ea835f105c1b8850308e213fc02683a1076e15240d74f39922e170c48d4d07922a16ec48b4ce7876e0ecc2888ce68d8719643614cff86e233e42818cf719fe11f40898d0499ff33dc2e08c72813f055c038809e99f310a42168cf699eb0edc2888cf899d30dc432c841f09fe0edc2ec85111a090f2e7be841f06e213fc1db83ca99530dc465285c108523184281847d022632a2651c5b9039d1ac6666811318c906be2888ca8806701ec34a878b0cfa1a4c3c486b100e2013432c865b046e08ec11e8015004a061c0ca8c8f006607c400681af018a0b641db83b3189632a479c8ca299cb10a405d4cbd809a15240f18f4a960f09f40388157009a029c34b877b0de60dc465d8c9d197a32e42e08429160e318a65ec371009a0db42a483a108e2107c281402f9d7a00ba583c503018e11c404d4815883e144427f47818d2e1dec35b8cc300f61e0465783411fa601347ca81e30312072a361c28f0bb119ee65e811318c513ce1378279193d0f2e2888cbc862f405c65d4255885a063e32c8f70813f031c04d402f862e00bc030c6591dea33cc1d98eb719d100be67283171a1601c41b886590cb633f401780c1017a333c6208f5d00ee33740458cbf0b160c5440a8061050202ec20e8cf3013e341c29c8b00813f0a0432c865b040e17c447982bb03e6096464c40618cb2196c0608ccf017a31040458cbf013e342c655818d04521b0c3bd86b700c216fc29d8b070be2341a030c09f009a01840a941239956342c32c865b19e602362a48b00811709fc12a402f99ca0c5c6858cfd082600bc66e808b197e162c0468f6d1955023667283171a16022c65f8071023e196432d8f5d199e00040f3867b09e623ca045c3710cb63de2017cce5062e342c2098071009a055c13e80a70d2a1e2c35286c1005e3df465f858b062a063c1148007025100be67283171a16104c0388157009a09f405386950f161b04655802f197e162c18a818d045100be18b8cab19ca342c209807102ae013413e80a7005e333c0f3808b0bb6023405c843907da104c05386950f161c042dd85bf07aa002c7a5408d999e079c03d8371009a196432d823b204a061c20e8f4b0a9233ca045c07b04fa029c34b877b0d6e196432d872b047a08e40c381ca805f01ec34a878b0cfa1a4c3c4868f062e01c402686590cb609fc12a82370476310411e8187005e023404583cb0246003218bcce519ea0c5c67f8fe91f8202f47b68fda9f830c5c6728cf519fe3fa4670827700fa3d040ac8071009a196405386930f121a3c7fd8f6d198a3f047ed4fad84863eb27fdccf519fe0dc47fbc2811fa13fa60ac80711ff60a047f48ffb050219c47a08275009a029c34987890d1e334403e8659201a3f06121841b1f5b3fdc0464cff99ea33948058fc119fe02f47ed82831fd133fe6728cf5062e402c7e08ce100fa196405c83eb06ea09a477a8f4102b201c47ff82831f5a33fc2a483b319453ffe7ff90009f8301f432c80b907d60dd477a8fc09f5b338466a8ca51f5a33227e8c07d0cb23f42805ccf51ff7196403e83711fa3106c7cbd02107d50c5e7cb8cf500fa196418b8fd101720a241f58ffb20013ffe1d98cd29fa30c5c67a865900fa196c11d80291ea7106c1f54ce1813a338218bcf97196a3d4c67a807d0cb202e41f58375062d3d4e1b88f529f2f3e5c05c8fd09fd33d6461c4fd199ca196467a8ef500fa0fac1ba8fc18ce206460c88cf69f2f33d47cb8fc11efa3ffc75b8fe89f2f01f41b886590cb602f4805823b00363e5a7e0cce506823f4c67a8f4102b201c402680a70d261e2434786711f810236017808c9f8301f403886590cb6330c11b823b047a00a40ca83e919360fb41fd8033011a310a67ac4cd19ca3d040ac80711a023f4467a8cbb2032335c146828320223f0280cc4cd19ca3fb267acfd119ca133467a5011818240627e8cce5099a0dc432d8fed06ae335a7e0cca719963eb60f3867a99eb3404144867119ad339632c8ce519ea01f477a84271fa133d66728071009a33f480f8269050a0a3c148828b199e32ac66e8cbf018206340f3815719ea33cc21086590ba213f42f3901099eb108432c840f1e9614f42e885e71a0d33ae7d680a699cb407c05c80ab099a19646728ef507ce0fdc81485e719d6338c1df8cf499d70ee41d98cea99ff013420a8fc119fd30e606080bd187133fe02686b70766328c663818d03ce073218bc4cd062d339605c90290bce33fc1dc8cef09fa0efc67250298cb21742813c18d03ce029c34b877b0d6e072a812c6590cb601ec11d801b204701ec05d5021803a02ea80fc42117d9) (ReplayFast.packedGroup 6 0x1e2c380802f0cb2064466a83cb00b63bd466b84fd19a60dac1e983bd07da0eac66d843708e211f428284f519b90646019829b032232bc6548cf4832300cc33d8071009a0a6c7e980a70d261e24366827d005e079c18b8191046e02c405c836f0d03196432d85c30b7e2bcc1a182a686df33dc27e8ced077a0eac67f8d04862f00cc14d802f19861a041e48b070f0108de03d80a70d261e2436686590cb63d2c0c38f67047208f414f419180f609f432c865b046d00ce33d8071009a0a6c7e980a70d2e1dec35b86950f161b04352827d073a00cc0c88315194233840f3854902a5064601780710cb2196c5798813025e04b45788007018a04e42e1822318b6064411e824300920c460488c4280670a6c7e9867b04fa00bc038804d0cb2196c0198ca1196a33840f3807b0a922f247a581870b7606be11c823d0e5500ce14d867b00e201347e980a70d2e1dec379827d062232bc64e8033035e33d2019c0b9083600cc1b68ca6862300bc14d867b00e201347e980a70d261e24366827d03ce0c44671802f0cb20c5c2a48cb90b890c5e017839d00e2013405386950f161c040c88eb71a020db43584311853619ec038804d1fa6029c34a878b0e0209f432c865b015a02e420f8317046f0c4411b431799860dbc030429b8cf6032432c8317084220547c7829b19aa174427e85e720250a6e038804d014e1a543c586c10d4a09f4017865b062a204c097812d000e04e4111823d048608fc14d8c07809a409a5ffc1e71e9920562108815202a32d240ac67b084209f40178071009a09bc05386930f121b3480a8c9d03ce338c2109028862f0c5c0648f8f04fa00bc038804d0cb6029c34a878b0d4a1b0440a8ca1062a204c097812d000e04e4111823d048608fc14dcc350536323a40ac6970ef61adc34987890d9a1084026865903ce054c29e85d10bb6179c1538f6719bd0c5e0178071009a108480b8fc1196a055c053869507720ecc3c58cc1196e1a9438085e71d6e3fa418b86b187a60fb421c4311847a33ca13ec0c9005e0dc432c827d062233447b68001193e1ac46648f3f083a2054658858b03d6242240ac28920491ac67b68c9f0002334433086590cb615245e48af1120e078c358821d0b16087c66589a31eb2098a358ccb10512324a188c68d04fb0324358827d199210746628ce919a109f60648cc502ae01c402686b119a209f405386970ef61bcc34a878b0e020dc45ff8f7d06220edc030881519992ffe6688c07083e06ba358c4210d8603242108cc502ae2ffc0178071009a196432d84f3193e029c34a878b0d4a1b046638cc91e7e40543588cb11efe3f946674cc7819233140ab802f00e2405c7bf812f025a0edc1d980c3018a04e46668cc7189e012423180f69e7f19647d34cff88e2120404f8c7299eb19c46554cf380e2013401781e71ece3d1a674cfe10d630dc4281848308fa1ac2671c5db1ece0a9a65cc5bb1791301e6628fe119a12f2e667847718c9171632c8bcf0b862f2a188ccc50ce23342064c02f06e2196418880591efa0a04064840d180e3ff45f68cb919c202ec2e2882c99733d0401783710cb633c418a8ce310263392603c40d05020e747e8818f1f8903260648f5d0cf73af441340c99eba032418882811efa0164017837101962fb465c867b180e33a265ccce11fa232e405d4c078cb6301a674c36f1985032e20f842101960f2c3c0c67119e10f2e20e8cd48197108420e8cf681933d7418882811efa00bc0388371009a03240c78f8b014e1a543c5870101961e0403084ff1fee0f2c67a8ce719d11e06038804d06223df414080c9031e3e2c0538059005e0dc432d8781180f0c5440980ba81930c447be8071009a03242108f8b014e1a543c5870108420c447be841f00c1032618882811efa00bc0388371009a10847c580a70d2a1e2c38080c9019732d46708fd119ce335a064c071009a029c34a878b0d821a9401786590cb61e0418a8af3076604bc09686710cde33b400380cb0192301c75b82231fda0cfc2c68eac8f0319c43c04cb99052335a33dc2811efa016401783710cb2196c678850319fe3fdc33d831515e6204c2c58ce519dd19ee65c848308fa19ea678c6590cb633cc65f8d0b1dea0c547e18cfc80c300bc0388d0b197e018467e8ce786da3fba413c15702b23372188cf5d0621194e32980a687df09cc7a64311805e0dc432c83ef062210340c78f49104e3f52188c3ef0622300675e8cdc86230fbc600802f00e20dc402686590cb60564673818f1fa6338405386950f161c044138cd500b63bd466b8829017609fc1888cb49053196403d8fbb1059209e6708ca10cb2196c2a4882710522f2457880bb0b7609fc5e58cb50556087c4d14ce787de32840178659083a108466a8ce10a922f242dd8bcb0be23f6a1f7c02f0cb20fbc2068f3f031e339c67f85c5155d338e206837109fe3f1475b851119c60ef46784ce7881a0dc427f839d1f8a3adc6734f3f8cb23cfc7a08d0b082e104c7ef90029e7f10340c743ef9d7a0fba2a1c2b5046d0fbe1f7818f1ffe055c038804d07de063c7e980a7005e196432d8543073a3bd479f8fe3062a3e345794fe380b60dc48084f3f82ae01c402680a70d2a1e2c38086c10d4a00bc32d87811e7e0c540c68fe307a6204c096822307da022409c823d012e310a2a1cfd3005e)) (q (ReplayFast.packedGroup 6 0xcc635842902310286045803101363f4c0d7865b00f20dc409b80cf02d204b40188fd30116026c0d7820b021a104420980a0821b100c32d807906e204dc067868102d20f2c086831700ea013405386970ef61adc34987890d9a08f4003880503ce328c151420b8cb601e41b88137019e05a414d83ca835f001c1b88c8d0d1e31f46428c8318ee01d420981af02b600cc2e08c5c835f079c060807b000e201402686590cb6029c34b877b0d6e194c0e585b9030e06ba04dc03101363df4379868e8243054c090858b06dd054e33d8c72817b332c658858b19a1026e1ce80310116001c7e9815302d2026c019841f0d61026e04580311fa6054c32d807906e204dc06780250c1a05a41ce861704161a540188fd30116054c03c81690cb60dc409b80cf062e00c40458fd302a605a4352865b00f20dc409b80c30d020e747e280bd01351a9630b860d073a124403a8d0118da33f42778477104102f60f3804d017a1524329409b999631945e580750135082e32c865b01721a920a9c39d1f8a001c6468c8518ee054c75e803282a7152403a800718fa079c060804d0ca500c621086c300610466281847d023231ba018c42106e2022c018820b00f205a432d81370032033c01383a702a50436632810d189d082e279800706e232146418c770416140c241847d18ba044c643420b800e405463d807518fa03040198c891f42301a018c4210d8610841ce820b02d21ac404586810cb601e41b88137019e2fb4145803102591ac600383710c1a185c01986958a061cac27f468186e23dbc61c403186da103c03a84f30cb601e41b88137019e05a402680a70d2a1a5c3c5877b0cfa1adc0958031062f31840868c4a8063196c03c8371026e033c061804d031a00340188bff189d082e21080070cb20ee464585e70ba106467c78fd91961022e00383710cb6022c63f820b00f23b52045c0c906e2022c18b8f7d0502064434043178116001c1b886590cb60c5c358807d1dea0fac6418027026d1ac618b80c901160dc4358819104fe1bce32d807906e204dc06781690de604b414dc65b00f20dc409b80cf02d2001c402858b05351bce32d807906e204dc067816907951ac6003837119063234347805b00f609fc67286b0862f022c00383710cb21bcc0458371062e140c23884ff073a03247e9860d0c2e1c040b4872b8a261232380c39d1f8a001c0268c8d18ee3214347854906da1bdc1d08c750dea06240f1872f0d76073218bc08b000e0dc432c83170de701f41f5802706ea3ccc640431781920e747e9808b000e20141b88fc50de6064413f8ff900e63e3405ec65b00f20dc409b80c302d2001c0198c73201e026c05e83168de7001c64686b18ce232220c8c65b03211a3e0038ff48117022c05c80b301923df4340865b015a0dc43474681800e20141b88c8d1fa2340a045c007083e02e405680c906e2196432d808b0d6205a409b8025019e08ec7e886808d631074641408b81720dc47e88007006603247e980b9015a0dc432c865b011605a409b8025019e1a9611d86808117103405c80ad000e201432c865b191a31dc6428d0300ea1bdc045823b18ea30c40c380bd19791a3e09b802503b5054e0a98c6a8d03001c402829b0796162c096467b8b16318a1e5cc7306df043462d412d825a31b218bcf6f18850a6e0908c6284fb09e464e4237841631fc32d80791e79064603c8137003202ea0b9cc8302d204dc63580cf02a7043462a412d821a315a095c16918c6196c03c8371026e033c090c10d18990326210818e8067056c0af8c7102d23222017cca119c2196466a85491791001e02f80068013196c52b4007805e0324003812b025a02747b68001001204840f38032825b04ac003840d203504ae003812b1fae3002095c02f019203161b280619ece29aa004cfa919a1001e064802f04fa001c004809d000207dc019c6591212170c4834009800e0dc462c400784fa0324017807106e2013432c867b00663df47ec80a70d2a1e2c35286c10e02054c0b98061000e338466a8ef519ae20a42c58fef07ae002400583ed0256089409c823d0486025c61d400781963f6433d80710cb2196c18a8af3102604bc0968007018a031c09c8223047a090c11f8bfd046e401c338858b19e21704677406182e6054c33d8071009a09f406480331efa3f6405386950f161c0434987890d1e00bc32c806119c2339c66b807d1eb2106c7d68c3a80c305cc0a9867b00e2013413e80c900663df47ec80a70d2e1dec37986950f161c0436086a5005e0dc432c865b062a2bcc409812f025a002400380c50272088c11e8243047e064411b86710b8601841d084710a0508de62d8c431936011c04841918cb600bc18a881300e2107c20d80611fe219c40488c5b008e326a0b9c1530cf601c4026827d019200cc7be8fd9014e1a4c3c486cd005e330c65a8fd90cb20d941af81f718662ce20a9c033051e407a019c67b04fa00bc038804d0cb20a6c7e980a70d261a5434b87890f161dec36686a50d821c0435b80330322054c66a8ce11dea335c7f7836b09fa334a0a9c02f043a032c7e9867b00e2196432d831515e604bc003822304862ff40a98173195d054e33d8071005e0c5409780c30cb620441b8804d03ce054c340810520110646019867b00e2013414d8fd3014e1a643b0872d0d2a) (ReplayFast.packedGroup 6 0x8041b2826106be3ed461b8545017e3d144b387cb079e3d1a046c0091efa02340048059051e04340038f7d1f223052093c009019201a4091c007184e00be75e802e80d30814140805900d2043600a81d48217058c05d40c580b23e7a040c65b15ae2bd417b89dc80d308147c840658326070a030c059005b01940ea40099d7a00b40048c89000e303c63e8c7f0c1a185c1b280c506be13c42758a6914da1474085848a805b0024003802d1832335c030816700d1018603080071832181430c8cdd099a02042478fa3192a0bac62882e313950186086836502ce001c0308c18821b33144138cdd021a405c65a410d9942001c60c810d017e3ed461d410d83ca1044136805100e233aa065c03f1d7102066708cc50cc217cc66f85dd0b8901a61b2806180aa3f2c0be402d9d7a00b2018c4cf1d5900b6018812b010200c400480cb00d200b4602835f00c100be003802e810300241b2406180c2133c32d80810fa902f632c865b017a3dfc37040818b12020452740cb805a342a018c6590cb600c403d828b0476006c45e865900620a2c61e40318012196c0188ccb19760c541b280a786be293a01bc55d1e0500c60048ebd006e032c0188fb51d7a00240038c5f018900c618a800909e6055c03886610cb2196c1318031048602fc4ac87c912be13341e78cab014e063434d40cb9d7a01a201bcebd006d027634c80a680d300b46674037805a32fa018cc41005b13340624009800e196432d8009015202d40168c0f1f0a04b411d80151d7100b600480b50152001c32c865b005a00c460c8037013a32d201bc031006e33840048cd7005a0e742c581670cb240045574065802a01a2018c02d001202d405480070cb2196c01b8031183e019465d809d847600a475d40659a02196432d831514be170c52e40318012059c01b802d073a002405a80a90cb2196c032823b00523aec01840659ff20c5432c865b14be295c2c59004806f3e14004402d80e2002405b8f89031e3f140168cd71942338466a8f7506da15240b18c67018e01942c58cb51ff61bdc64a8037001a19f43c586f11f063f9a032cca1016e063c6708c2f19a900b600480b7031e02d405486590cb601940048167005a002405b818f0062048404e40659a0213bc52e8ac7062a0d0c2dd8cbb14e2150c564402d82c60026004807b0cb6196413f823b003600b405d80c9191a31fc338841f191100b632d80090cb201ec13f823b0036027c004821d00ca3fec37b8c95006e328402880c91e92338466b80710cb6196403d827f0476061c66a836d0a9200b463380c7001a19f43c586f11f063002032c65b0012196403d827f0476006c032809f883a02ea032c65b0012196403d827f0476006c01980c90256196c004865900f609fc11d801b01920194090802d013b02746578ca5195632b426685391559027630b860d092202745568a9b0a7e403c67b409d8cb2196c26684cf1a16301429f8ac714ba1624040c313061a19b47564065806200ce20f80ba805b196c004865900f609fc016823a8063001c613802f8ce2308a016c02500360412004c6590cb60024016812d02ae05544138cd7194232d46708c670b82162c66a802f0a92049c580402d805a31fc12a8032805b0954413400980623e1c03280c9025a0274004802d19ae32846708c670b16031c028800718320e7402d86590cb6297c55781252002220421485031f9211c408186a10ec21ae4086402d8062196432d8315005a329c6368d0100a206340638a5f0ce2170c67e81d10852140c35d84710e5e1a8c081402d80620e7418a86590cb61f943f38a5714be0f3c26681530b160f440638caf1a1633e40c6850308e2027c08186a10d3e1d843bd86830d8a1a9c0068223025200b4040823d02720c42004c09d019219640048cd71942335467085490b162b1a004c0c9013a04b432d8315001234042778a5c80130274064812d00ca002420f860d0c2e1a52004c315001213340918d0a811b330c75e8fea80cb0274064812d011a032c0858057020a007c00980bb055a0192096cff30069032e064809d083a023475e81210196335c095cfed19f9032e0658cdd1a160c54091c58b0245032e26680cb025600bc2c58ce08257196c18a867115e232bc29e8d0c8243084408cc5f10afd023600386590cb6304c60c8c1f184e0c542c58af318be17040468c1c821b01940ee8f4c82173f3476c40a180ae042a04ec0c91d7a1a7204dc0bb0022019a018c03104ea09cc650403184fa32d2003c031021a00c41b886590cb6028403e8007026e009c1f580b91ea9001e018800706e2196c04d8f7918f5026e04d800718fa31dc0f380a1079200c44028119013a00042a088f11056232a050c03106e2196432d80a100f204dc0128faf01420dc404d8031000e201408c809d017a3dbc7b48c910256162c1218c3e82331a3401840a180620dc432d8f7900620dc432d80a0821b0dc432d828d06ad0286769868e81373d74018c007006208da045c42d0d8500c632c80311dea01f400383710cb605cc018865900fa0dc432d808b026e009c7a9408b800e106c7e78f94806300c40458f7d0d1e196c03c8371026e033c0b4812d0062022c7be868f0cb601e41b88137019e05a400388051efa0482045c09b0062022c00383710cb63f4c0d7807902d204dc06780a102b6)))) (q (q (q (ReplayFast.packedGroup 6 0x232e16782ee907b0b3c17645939e4e16942c9482b856e17ca414cea904a1209e29f88218c0a165240ac44708d120462b5864c900b18c433447e5845e0ca23eac5bb0b251f3e399850689ab13ac26a47cd88861f2e39187c98e2611523cec5a51e4d1e660bb80ba8f2f03c41774795845e11b23c8cf27058a300c18f478b845e0c8a3c4c2cf06451e0e162831e8f0303c4178477b8d221d523bcc2b106c91dde29185948eeb03c423447718886135a001c0510dea3ef43428fbf00060732349c07508261a4a3b6c04501251dae3e68dec8ec71d8c73383bd1cc51d8e1d983b71cc900e601c80928ec3035409b47578b66102a3a8c0a303860b4417646cb847e062c365474f857602e421c41738a5205ca3a6c4e11e611d2e0b283548e8f138c334437f86fe0df4310474180e609d47b1473f883a3baa39cc42b1dd51cde0b881048e5f16ac235472d8bb6172a393c0111d71042e02b810a8bdf17bc33445158a2a060238dc5f108751c5e27086688e1b05940be470b8b620992384c34b01751c1e07b80ff01a23bca380c5cd017506be238810682df05bc02b81ae8dff041c01380c486333b1418c46fd84da14ec2ee85ca8a8b151435c46fb858a0c6237bc4e108d11bce24180c48de3107421b46ef8bd619a2376c029072d1ba631686688dcf09b429d85dd1de20732370c2910bad1b7e01281c68dbb05bc0c346db852210ac05d46cb84d62f9c11246c99dbe14d2362c02501ae0bb40e344098b5a098a0c8c073047e062c0c8437986f20ddc310425d8086097420480948d87097433446c18a8e0fba0c8c26b03211afe0288f4a8ca7014432946bb80e63bba33fc0530cfd1ade2088f828d63139477d46af89c63be2356c65b1df91a9e02d809e8d4b09cc41e45338c4e14ca29ac6270a69072e02881ca844b01cc112412f80e204ba1eac07507a90e8602983a0839b01440e641cf80a2073a081c04f02050f4e03a83d287af01d41eb42e78c560b9a22bc62908ad116e314845a88b318a422c44558c521152114c07304510f6603a83d888a718a422946a3866e3a5a29bc6270a6d14be313852e8a63189c29846a18f061dd234fc7830e951a763c1871a8d371e0c37d46998f061cfa34bc7910e111a563bd86dc8d271e247ee468f8dde1b9a346c6ef0db51a0e37786ca8d031bbc357467d8e721cda33dc7390e4d19b639c87168cbf1ce438646558e721bfa328c7390d5918163b687568c031db43a645c58eda1c2a2e0c76d0df9169e3b68740899f1e7426745a58f3a1d422d1c79d0e8d168637687628b3f1bb43a7458d8ec21cb22a2c7610dbd00363c5800c8a871e6432f45418f2e197a29fc7950cbd13ce3bc860089df1ddc30044cf8ee21802006c67d00190fbe02883ee8997016447544a189c63c7a0cfc641033d11be03d8f0487c701f41f1409980ee026204ac07701290bbe31882ee87cb01f41f243e980fa0fa2236c6590b41076e02c81da83af01640eb423b80f608ea119c07b046508d603d8234847301ec11c43258cb60c92234c62f08d111ae32c85a4820b015c082406b80aa01aa049c0770125024603b8090812f01dc04b410980ae0422083c057020d119e317846e880718bc23543eb8c5e119a1e5c62f08d90eb632c85a2875719642d343a98cb2167a176c63105d90bc631882f0874f18b432843a58c5a1952195c65b06550c9e32d83268647196c191413380f204ca1b8c05b07510dbe02d83aa811b0f240464347800e128218bc6311dcd0c4e1bd83a48623016474e42eb800e309a151c00718450a6e0038c2084fb001c60f4255800e307211bc0071835088e0038c168417001c60a4205800e304a0ecc007182107560038c0883a7001c60741d1800e30620e4c007184906be14888bc83231afc112418f82c6061e02b81c882e7149c01541698b5619a20a9c76d0d9104de02b876a825b16cc130412b9f3a1b02093c019004e0e9a086c51d087503260b3851302fd031602d83ac817b059c28140a784f201440ab83471e9a1adc3bd86e8811b3d74004408b89da264a040c6ed0e0d00d649d834312710026004816902c201e432d81370f9e050c01a8067802600640334035800e30340878c0a805b00f47644009800e181430c860d0cc2196c0048f7d005a00d45fd8c7f190a303c63d812d0b1a0a3c0408c7d011608241008ebd0ca20d9463a826105d632241af823f011a248c33784cb12a20b141978eac811731f463f805906ca0d7c0e988db032607bc63a4081805a00247be80c9025900b60048f7d000e181430c860d0cc2020460c8cd7196a022c662802d041208043288365192a0984175823f011a1334600408d925626a417b8966805b0204004808b198a3df465a8cd70cc219640168ce10b16023464a8261047e07bc466408d800e031460c402d800e306402c828f0059022e0038069183102060048f7d0c0a18343308127011a0c54053808b04120804328836504c202f475e8080817b196c665810d192d020630c860505d60c5405e80810cb63264086c35f047e254205ecccf0103133404040a7811a0c5409380091efa043409480bd0cb6029a094c28f024701640ec410d824e0d92045c08d062a049c00480070cb6305c091836501160d7c56b408b800e022c62f408d80123df4093819102ae3e1c0038661182a32c465d808d03ba) (ReplayFast.packedGroup 6 0x16ac29383df0751174e0c981da8ba3174405c85d299c708bc1304cdf9a4a04446e74c8d8a92323266ec4e10795335e221845299a31ccc28645178a2e19a240ac4e31029333e26484c709c2111c1e54ccd8bd61612665c5bf0a95332630f86130921331e1d98dfc998b0ed41dd8d729987330c73e83c11cfd330e1de83bf1d1533061d983b9076e3a0265fc18d0d7d1d76139875c995f02cc2008caf087132f66c183af1af132ee1d78d66997340741054ca788c6329a65bc08d04f932d63188eb2996318d43394caf803a003c2d78396995b06b429b4cab85fe1ec2654c5210a5d329e00e800f0731329602d805700aa36040888e02994719041d34ca181c6116a64dc44108a53266320805b00ae111c246471b80b6015c02a8d8b1a7211d46c044ff89fe016c02b80551936122438d8d8b1a72360423a87f28e3713fc64d86570e361ec42bd8c988e3702cc02c81eb03ee1c6c71d4c9b816602bc483850089ff326c05980af09fd326e64d8055054618b405984370e2e327e059843b193b16bc21b4c9b80aa0a8c31684c30c820e9c059843b086e17c435886ee993302cc21d4c9797f619da64ac7b105f21f5a649c7c70f9d323e0c48c8d84f60732645c03f1d7d32267718eea833b0dd41f14155833a3e4a097c4cd025d040e0aa80c702050e0e1c186209907034400a82d101e931763188ece988714fc302858e981b303406f80e31125303643380e11425210632d86688fff18dc32647fb871a1fde291852e8feb0e2c2b5852e8fe3059460d47ed89d61fb42fd85f90b1e3d3c33947ed89d630343b547d98c6a19323e3c4a70ace1f061c688cc88a317ec22885348f7b155c290852f07e21eae32f87428f4f0b4c07582ee8ed713ac2684681823a14321e7c5b3011e098a18ec00d063a200c3ff83cf0a4201dc03d8c010a5e069413285b307161fb21e7c00d063a1a0440183cf0e7a1d9c05580a906ae1d6e1b282950bc11a0663b880a8b7b15fc1d343d18d321da21e7c07d00f616dc2dc88070b5a0eb218ec00d18ee0c743e0856310810c762ba855d0f790b3603b807b05620b2e0db825e801b00343f34141815a02ac03e807b0c1e31ea09fc0e118c5021e0d48536810718a4791400d801a203c04187f70ff61f1c198807700f2021c3d5813f09c6067c0a887f501e213a43ec849f0c563c8a09fc0870f561f1c3f887fb015a04fc2728436827f18a4198807700f2054406e895118cd021e054813902fd020e006880f188202b4054802300f205ec3d587f7024a01b43fa80830982031428184f10ed6385423a8e1281071fc40bd87ab024a007c008807901ee3ae40708d190222372a036c4bf120d00366358c410f8e310c64187ab0ff605043fb87f10662189409284430a863c9c3408f0f0b4a1dc4269800d0fda022409f400d882204943d3833100ee01b403d8079086a13744058c79100e087c1e88db31bce3174041808702ba17f416682cb0b2200342de8f8082831fdc09284db0c5e1e9c198862500fa01dc036807b00f2150c34086830d1e0bf43ec866902821d6c403821f1b660c7c7078de7063a093c0418087059a0b2c1e783d104de056c7b0475b866216a42d587ff10161fb42b2875a8283049419881a51de60bc416180dd18ba091c0a04c879d3e19d263cc07d00ee008c00885ab18f132161c7852e990705ec3fd44f389e631fe336845298fb19b42794c438f8e31f428283310c4a1eac63f8c431903150433e850c98ff01dc03c84e302a203c417e87d898fb04e428280a902fd31ee23583ab0b52175a63cc39908151b662d386d898ef01dc03d82b518b531d606e815098e7136c25d8814906b20d43dd85550f7920d62b0856d106931c6123823f1b8531be6db82431c4531b6291853098d702ac054807d06ae0022633c4ab18cb110c22a4c638882126c22a4c61879a165262fc53f0d12177a62ec07b00f20c7c63c8ec498b716c41314c59843e0c7c2c886050dc5315e29f85a70a5d31567b9867483470cc40d14c518a7e178e34485e2989f15b42b287c0989b15ac7954c4b89d6134a621c7f109521fea620c01f01520412345c68b08a930fe056843a987b110c61dc7c90f2523fe4a8845291f323fc1c588f88347087c18c41a18342068c3104c398c42068c1944c37881e0db41d0900d07b130d628985009867104c1b68549074130c631d8674985f059c05d4c2788560dba612c27f04a606541194c23984635ac0f58e3c984707e40f281f71ab91e6e3cd877c8eeb137c25d84470ee930862918534983f17843448784822736a40898d948e231c4426943d3899a0f4a60ec04701f5306e03d8289017530662d5846c81b7036c1a84c17809600aa60ac26b031608fc1124c138172018252fc42314bd30462c88c0f868208741914c0d8cf61e9439286050b76163c2fb86729817087c2dd8e5a981305343344c079d3e19ca602c4951e413006290853097ff14842df85310a9a2ff62d1873a97f714245f6c67d0f492f9e26d866881ff136c1f540f981fe004c07c4bcb8b7619d25e4c3411eb52c1e35987ce95eb18143ea4af185120d5256bc5a90cd1297e1bd8eea94af184478a49598d321d521cdc1a51de50e561ca8017073525463368540920f190478a48f189d61422408c635102123ae1678328919b04d439e852f0bf6114a26cc4f109b1)) (q (ReplayFast.packedGroup 6 0x19b43a146d39b66087457988a516f22f0c07286d310db0bf45e846d3858a21b43698c030df60d041a18db7167121b617381a503562424159857b0429219e213828b10450c7e16d821d0792276c3148f271e1e21b46b3831f13c228a4092886690db2794516886b024a1dc2411c23b00523dc23e6ca0f1122285a3e4c44309523c1467187228c47156c3ff45938c76170c68685930c0a0d0471e45938886149431d8d0d0eaa1d64350867b05863d343b842db9e823b9c1158ef50792228410e82db09ba196c75386690c46182c30185930f9a208c3e48e7f067a226444987d50a4615943aa86991a051f263018623112e1f243a084ad187a110c78687d48f930cf4072886d104e1f243c948978c06188c745833d115222e422187d50b761d54684871309e2227c243849308aa30346fe4823843a208c4538e7f067a225a453c21d11060cf40728d6710da2f1422184550e2a18146868be89143109c2ea486d892612642438e7c9047230c19e8e8a8f9b2a547538acd0f9a208c45a856510da227677887d890db124c24c84871139208e753833d01ca21b422187931e4e1c4c78784550ee2124c24c811f090e208c192842f0fe121b674084930932121c5cd47cd97a22304221833d01ca1e4c79387131e1e1154268849309e2121c5da459385b63a9c3e6859310da286450d8a13111f22843ea486d9d4e21b4447886f10ce332c450c5650b761d4c7a2488f9d4e223c45087d50b7618d43ac86050cf61e8c3b88f530ce922865148f67092612642438a1c911f28c422187d50eaa1d64389867b0ee2134409d84f108aa223c512486d945e21b452084430a4616543aa87590e2619ec3b884d1027613c422a8a23111f124c24347cd949628fc5248a2d10d6285c31a856508861f3474e864d0efe04d43598f628f9b124c24c848714410b6e76e862b117e223c31587cd15ea0cf445888ab115e22843ea86350a46110c3aa82db0d411f363e688a717c212a43f68c3c9e1b1d54671c71305c2115261ecf6711452f863f688a8914f18ac19e80e51d16209c3c984a90f9317ec3e447cd8f9a229c45b47cd8c560cf40728e8b1ace12a43e68bc4917f2a5431588bf17c62f5c4568be10aca0cf42588e12917f22fc61e88a51182338c45a4c3d8c560cf40728bcf095230f4740ce8117852f3e7578bd0917f2f3c45f8bf90f973c1422184a90f953b7676e8f0d1eba28cc51d8a3909623d9a7aecf5d1ec212a47b387ed14513d9e29185650b2a1d5434887d89ec71dc409d84549ec31fb45184f5d945e2904410c8211e093b765258a3f149228b451b8a1719c718d425485651db92236671888c9ea70d047a6c11f06493d2e25387cd8f9a3c124a8c38d01ca110c4a884589d5f3abc7824f4985860c927a3c7550e261a7c22c8455075e152a7a2c7670bbd3cf631d85bf0ce53c36507889194321fb4508488f9cfe0cf44478890914f18ac2918d670b2a0cf43ac8f0d114d2e4679e8b909e8318b432d83f90cd12d2e5a785bf16953cfe19a8e7e9e7b16fc5c548bf917e03945c84c0d8c5630341728d669e630e9c32b86410985223e44787ed112d3c8619e8f22971b16ec2e18b8c9e3f13ac2768b68948b16ec5224f1185e6244a76ec64d08863b72786c67b1e0b110c3b54eff88861dac2548f0d0fb13bee2218efb0ee13bf65168a371496110c254876b1df73c442294ef985ee2f42778c38d119a1dfa777c04b07313b9e76a843503093b76786876a9db32c946b38b2091af0c0446b48218a4620843924ed5845601f42188f71003a009c76483f91da7196c05d86690696182c1924ec982c204ca762c32f0f0538ee71d8d0c9ccf399c5c44e63873e152a2c9cd671cc6164a75dc38d1dfd3aa62498f148633222c16283189d3b292451f86870aca373a74bc5bb1d413a2e6b3874117e13a062b28e129cff359c3a08b869cfb359c3a08baa9ccf0bdc5904e6585ee29ca731c5bb148138f63d186748f2318ac3c88ae89c771a843aa4bd98b7e30c257acd670a7e2bd45ec4e2397c60bdc5a04887865e0cf44434e15865e0cf44454e138d0e383e3bf87d893cf21b419989e6863f150c29f868f0c0a0c7a701c77b0ffd25664ac85309bfb148c2ca87551bdb1a641c68c209bcf0cd46b34dcf8efe19326e5c6271acd370e24e8b6e9b6f0ad41b24db383360a1c11d4d6b93be28cc4328d6b146d276e509886113b6285c6b5c6270a460ccc4134a458b8629126b3c523104d338e17b88c099971f54436431f8b2a17f4291831f13c1330e4f0833310cd27a64f2833310d51e76437833313d11d063ce87d482af055c3a046c5819a1b125ffc55317fd31c631d8cca98df31c463747bd87161ef262cc33118b11b9e0f486e6998316b46714c359982330a3f6c5bb0fd904be0ac812e8d77059c61a44d9888a136213ac2750d7519fe13b867e8d6f014c35b4c7989ba31e2692c553180114560b38514800f001c76e4d198cb202c400e80b31ee23d540044c99897a3262635c65b18d5343629285949a1710941f34d0581c6318a681c2df0a6134062608f1499ff15441d34cfd871614ba67cc281024533de0c981d68e430b3c19241ff83fe1c8267ac38f184133ce26d84688237046c68b4cf18ace15742b88bea99df062413c81ca99db06540e14ceb89523caa674c32906ad339e13c865299cb) (ReplayFast.packedGroup 6 0x5ac521833f125d290e57486290792290a574c41b07cd292e4958f051259290e7938f0f14523c1421a8a32944b11dc6d54a13843a1dda1c1c33d070522a607288a91841229e453874293d314942e18e6293cf0adc1b249e58c820e9215cc2b913c302d40be48ff8c5223fa411c629095a208a461c8c30b86291a4eec6290f261a644edc56b0ff51eae1f987ab0a690e0e044838292a31a6467f853091eb184c1d348b3871e18a42a087931ace197c34c83f3048e33d221fc0e5067a18a41aa83c9087e2a1404485410cbe23d21c1c629071e22ca1c0c381070510fe314897f136226f41c785410cda116c22c8493087e11043c18998921b15ec1d349098c5206b444982e70bfe2416325845491ef14942e1858e91eb0e241f948f38aa21fea461c62d1081230634c8cf4917f06b467a48b992660cfc45c4829811220a245cc629126628fc504838f116f0224459c5410cbe0fca457c043012519be33789c691571b6417348a98e861d14346866d11520b9a17dc2fb11ed22a62ff8458914f19b422d48a3919a383a450c34106c9227e2208c3a912f0e3c64d48238ad6384a1fec4ed1e450d561bd842307c90606179890c82d703f4361818107fa098c13282ab0566208c1aa80b702d63dc40cb879c90470c8c19382d5104607120c0c43501fa0604194860b1081060607e86c3030122562758f768d87196c15a826104c610c41fe86c31ee2182c013832902670c8c0b581329127148c581488f8a46310a444c4e107ee106c1f584491ee115de2bb855f121d21c627884d090db18f42788f7690cf106c7b8418182c20602424c4ed172d208e0098017026602dc7b8431f816e041207ec0fd09ca023c18f882310920d440a88c1d01f6099c00a827f047521260128027047602e47b84823816a02dc4114831979e2f8a417c2f705f623d2410c2db13e5207617b82db16811e7600b81c4863f03f42c9831e8cdf0bdc533431f8cde0bf418f466f8f3a0c7c315865b09ca08741e4866f103a3cfc3748b28903b196c27283c90dd205ec5ca8b7b0fda2e02337c79d043a196c27286e90792207433785950a461f545f8481d8cb6139437483c9178e2f4c3ea87530ece159c37d479d863e0bf43ce44ef803a13ba3f1c2b104cd1e7632d84e50dd22b3a372c45b08a60b8c228459381fa0c7c115821d0dca1e7417e813109ca196c374862b0792164c5c48de71651164e315865b079219bc2c9877709ca1ba45f5474188861d023cec22b043a0bf43ce4131826210c400e8f708f3b139432d86e90c560f245e3882f1ace04c419a8b3c8dcb03f411584e50cb61ba418f821d07921b943ce8b93103a04c43f1833516491f8e31582f71db11e7621a879c8fbf047c3b8479d89ca196c37483c90f220b6c41881311c451e4622184e50cb61ba41e48be30e8313ac3b586b30e6612ac28446e589ca196c374886d063f196c10e83c9063e1b943a087910f3a1d4c33787671426286450d85650df51e762ca85230faa29023c8ca291462223c517474189ca1ba2337c08f09ca0f243ac867b0ee2047c20d866e8df716ec2ef46e58cb613941e486e914960c3c18cc17b06310c7e115821d063e271c21a84e50cb61ba41e486e50df60b6c3ef8131060627ca37dca43104228ea372c4e50cb61ba41e48a291462289c29184a90b2a1d5434887d90dc71554515431f8fc60c7a337cf7102a21976013801701f513be0598f70861f28b41878a16863f196c27286e9149604c418cc30313f10c3e5258a3705b712a478286b319a104c6272807d08623b4c09880ba82770e3477e40fd85b603f409d830d865e0cf4438413b8cde279c18f83190cba219c10e83c913b6330c22185230b2a1d64302867b0ee204ec42e830d061e13bc2dd87ed0c6a33846b5879d09ba1ba209dc3c9063e087418c8cc30a4616543ac867b0ee21d54389844302761bea337c31f063208741e489db1986148c2ca87590cf63c1421a8d6a863f27741998862863338544f440fd85b608741e4831f01fa0c64337862b1ace1d045c388b711422bf2337c62b043a0f246b3874117890c6616d831f043a0f2437186e5112a110c44582c50c5622d418c8f271e1e13443378ead0a4222ea372c21d07921b923c1c641090d1b96372862b15d2254457d46fb871a1162372c1250f061b9433d87710f211b8e16d831f043a2bcc4528b7901ca2f0c162862b0f263c9c36b8c0305ce1bec0d58341068624243bc8b3881fb18ac10e83c901fa359c424888915ce224c09287830dc618146868b82911303f41e4821d0c56359c4248443112e222416288b30a4a18ec71d4897879208743158d6701ca2284221821d0792227c2a88af90a4a18ec2e18f471a1921265bb88a301ca212417e8bc690932bbc162821d0792227c2a8857b120a2f04292863b0b8634343aa86d70d3e0b9c369c1e10a9903f610e86d301fa2ba444a81250f061b943288c49027903f6369821d0792212407e88b51182225c2aa88ba912f10d477f88ac81fb0f2407288a115f610c421a83f71ee22bdc013801709d60e3407e8dd89093110c315821d0792227c2a8857b112e212445a888b117606ac1c682c50a4218ec5b28532912f110c0728897114304943b88f130f05225e44b8afa913f219c2f9827f0836208a44bc5510af623cc58081ab0a420e3429984591123))) (q (q (ReplayFast.packedGroup 6 0x13ac5164a43866e268a51bc925066e27aa4f7c92b066e27c2494c929066e27ba519c5250b72164250ac2cf13ef03c417649f389da13ac50e49ad92660cdc4fc49a3879a13524b9c935066e27ea193c07900f60c9a4b4c0a903050b5e16a82d70055242e03c807702a1241617c88da91ef18e453448d785ea235a18fcef507ce0c7c24848d785fa29da26bcf271e1e311c26b8b0f079a2cc2433c8670815230e17a8a6c917309fc11a4823866a208a458caa914fe3c9c7878ea287cb0dd41f247ed879a1fb2456c4e911532c1c74d4871896a32023eac5250b86304461846758bf20d042c884d3043a22a22c7c447097a0faa277c5bf0ab6177a062c42b018913567938f0f0a7e181427584d50ed6047c2fd85f90b2a3ddc10e84ee89b31f542c7821d068222a426c45f7888a21c226ccaa909b22a722c7c5bb0b1e17dc33a41538c561e4c29f86d702a60b9c128807f18e92296276850891470e7c638488d9e4e18ec2df84ed180d1e0e223878290d70cd419d896e909316bc374483186762162417c5b11081208e19d896886330cec0d68318903b13ac4244783897a1e0a3e5c181148d1f2627188408eb31b5c3a0c5fd05cd1b9619a833b12e503f607e8ae88d8727dc19b89308cd724b419b89f28bff0ca419282890469164e755864c861f17fc187452b823e13be1a0832689a302dc0be40fd81fa0fe631785af09c2210218cc793061f1b5c34c82e70a6a0e1c06e83ca82633d4c79640fd81fa2a5457481310cb616bc3e442db8c560b6c47b87550c0a1a6429f833b061d0b6e3158b83079e262a098c2db15d216bc09884ef00fa106c1fc8f71108200a4305831906920abc1b24319817608d41a58322861f262426888c8826316bc0988ed50d8504c615a85af02610b6e07e82db061e0bf4594430f861e03f416d8335063218ac1e4888f0707170c5c7431985ee0b6a187c0fd1cce0b6a16ec8f70aaa380a16dc75901fa284450784eb079228540c0c8f71e9e0bea0b5c38d02771fec63f874281fb03f42d78ae881fb1d640c080fd0c5a0e0c1e4813b02d61ddc574416b8c5222b4452886b0b26216209dc16b01fb0e0c0c080fd159e0bf418c886a81fb060407e83c905ba04ec16d830f17c50b6e16d8bd70e8226b209dc13b147d0b7631489a5145a2f0c5e88bbb067606b431a84a90f96150429f866b0cda169c16e86e508a214ac7564791871a23fa335c9a5145a2f445dd833b0c6a33aa187c6290cd626f419d8bce81fb2ba407e82b5079206041c18823061e20bc40e8790905f3be459c4823911a21aa410c38f11fd1f7e253838d08a506060c0865b15d21f261fc86e88eef196c759416b8c5a210457484e502d506060c0875988362bca268c523035614c224cc5411d5a19b416e845485f7170c31d86728457110c47f4181870618a41e4818104561264268875905f61ddc7828abc8eef19ec2a087718676253a17dc62913520cec17d475993660cec52144d18c520f2426887710eb2251419d83cf111e15442b685b7105623923b8c9430e830cec41146e3871e2332268c4d10cd62ad2268c62913420cec79385a511ee2f0224cc9d71dea0f2457484d113ba1d043ac8865125a3ad427288410c0615ac37184930932121c50f47598886148c31a86291e0a13ac39187250cf61a8430287a505861ddc6078f2c8e83289c49584a90ad61b8e29187d90efe1cf43a98531048a1dda268c3c914520b6c519443f9bda1e4a1e7c33b118508ae0c08629079208ac1e784d1087e25cc5a2859386763aba21fc5930cd610fc4b4466b8c521d622c9c6290eb22cfa268c4430c520cd417b8a430a46223c6e58f27043a3c3c26887710cd62bba1e7c3cf12ce2cf459b843f867627721e7c3c9066a18a417b8a4305f7223c2e18bcc84570bec115882113f908ae314822b126e28ec19b8eae8457110c3148635045628cc4968523066e209c7938ead043a3c3c16187de85f718a45148a27146227c449584a9066e1b8c70942f3866e1502115c6291e0a13ac33d87a5087e15020c0c181056a106c07e83e682630f3c115813081fb05ac07e83ce83030e0c3a08ae905f60bcc4588b450b260f3c159818085e70f240b580fd011e0f3c13282b3034a228c1798f051bda1c8a179cb3d05e6242a17dc7c902d603f41e782b305ee0bea3e4c3c902d603f41e782db056620ba3acc7c91d5d1d061e48ae90eb228c43a08a3a8eb30f240b580fd079e0acc3ac82db11ae20823acc9f10602235221fc35b1e590e0e52587590c520f2445c833d0706191421f84351e4e3c3c55c8f05155d0e0e45c833d01ca0f24418843512962a141c18ac0906318a44d188310f9718a43e581ad0f261b5c34c871305ce17f42ff89050a61268e4d18bee917318a41e48a2d126622e419f84351e4e28dc7878f0495e710d41f347cb934a1f2c4d64a4b827205ac57449a397861f2c5eb48a9823e0c9a3acc13915d205ac3ac8435067a039431483c91496223c2e188a9079226ac7a589a2949718a41e48f270b4a23dc5e08f4b17a9290e3148bdb1d5e2f1a454c1ad071a22a2461c1ad1125228e7888b488eb304e41e488a315d205ac52188c3067e1d6447b8930918718a41e4888f07f2230a451ca43071a15ac25688a28eb30cfc3ac867b086a292a3efc7df06512bbe756811f05860ca2521c13915d2) (ReplayFast.packedGroup 6 0x65e4e9833b129503be04584a109f6196c27288490f7a196c27288490dbe1e4419d85d1129a13ac2dd8e3305c2378c07781c70286065a36fc6df0f7b0b7c3d2ca451d4613ac339879f0ea61644122891e8dbf13ac3c8833b129a16ec2e88e3305c2378c60e80470dbd1e462758ea3148a19cc3cf87a50e7a19f463685511e2e195a392c5bb0ad219cc7af8c6c8a173d6c551408b8942022c2fa850b0d870cec4a1450b94560bec3d2867d0a151a8e27288488beb28b419d89a489af28bc19d89a68117022c19d89f289430b3c0c0cc0d02860bb2041ce8b09ae1a8c39286c30f22020c5038ac109d60f344d181810c5628f2041c7250f22128404188710c5217d45c283cd0ed61acc3998ed681072d5425a84eb01051e463c88a290c5621c23c8c4a117ae2dda361cb47162a2cdc4d1862b0d851c9673e89a10d860cdc497897d136212845cb89888d8727d42508d0d16411a8e74584d709f61a8c55586c3103a2a04392862b147e0f343f68cfb01fa2902392c9a315811b0e74584d70d462aac167881d0d861c94314879113ee2e123c8c3cd03022afa392ce8b09ae1a8c555881d1df21b0e1678b5b093e3c8c31489f716a91a8e26b89a11d161a8c19b897d115226c2351cb47165e2c541e6849f1159135e74586270d4625d426b86c30e4a14fc2d387911346372c4a584eb0c822f1454a84e3097a163c1d283870aa232b23c8ca850f220bd449247918c4e13ac320898b0f220f3c2a88d6707491e463138a4308861e42392c929146d1b0e4ba862709d63c6474586a312ea1b0c3de886a8d871c9427589f9079a0604361472592c60cec4f544d78c4e135c392892913462a8c3138f271e1e3a6c0188521158d24a62758335066e26b41e6818112611c9626b8627146e2a1429184d5006229ea2caccff079d00c67938f0f0d0e1e7c31e8f5b188e265c01844d789d6135c2ca896f079a06044b645958c4e16544d18a728b2b189c19d89ad1252148c1e6863d088a3a6c39187250cf61a8430287a5058616546078f5a89af13ac3138b1712c62c3c4f585230c7a111419d8f7709ae3ab44cbc341023e3d224bac6a30c4e3a2c4ba899712560cd443849979d161a8c4cb89749317190431384e3097a163c1d283871315265e3138ce292eb189c4ba498b8aa238f24bac9f116222ce44b3833b0a7e169c6b546a39d1630f476e8997094213ac4ba84eb059e189c43883370d462f144c646a389d60f340c086a3131525d631384b51e46142419b873312ea04d471d48b3879a22ca4cbc6271dce3be419b894b115313ac1e68181132e127c4544ef989d63c8c24f89a315453b9e275893d066e3c8c24f8a7a9dbb189c61e8ce312853b6606e81a505dd30f65398a6b1d1613ac1678a65079a060435182ed01e22c8a295cc470a563d6a5fdc49d0a0d256631e8bfa8d4712ac509435d8ece1e7c2f0835d0cf119d631386871e4e1e7c78785a509d6148c2dd86790cea19ca124c4ab1925090629185e1048209244ac85908a870cdc31385430d061a8c2c58c3c9dab16ec5604ed3953618f433985bb155d3ad627584ed17392fee5fd86729d5f18f454f4ea78c4e38f2045c4eb01153a8e31e89c882a706b40a94e9d83b6084a745c65b09ca21240c18e81816e10ea73fc183016a0594784490585ea24122c8c5230b2139f619a833b12d5399e2e18fc69873196c61c85fe9c7b3b7c3fb4251867606b465682510d061d1271dc38d19ad388e1e885e49c2b0e341154e0f8ace1f1c7a24e03871a159c221813a93432cdc19b89a097b72f6c3914dfd945a28245e28a169bdb189c4ba8de7867606b44a88792849b0e3425386271256280c28387330e7a1a5c3438cf5049a0fd26ecc5571801372e4d688709ad70e2c61081ad12cd359e2498f228f7b0cec4b183cd0f7a25b2503c2f5140d343658a8b97168d230646087928f2312ac3c84d09919a1be41e34d038e8619541e34ce3866e21c2464c56f1191284e1e6838f19ae3bec38a811f0c0a284c1944ce1888605ae253816a93df28a450e8a0313de332e1c78aee99872c844f689650c4e0f3a51bc335146d113e32d85ff065200942274c7f9e1e1cea227c029089e068263ac8910a6d3146314838f19ea1d0c2d3866d0a7e114c2208be0979f00540128bce989702dc21b4c49945e2e5c505430186022372621c76f0a0d30f614c833718a1229639988a497b71c4c5ed8c66986312ac7914c1189d6110c16784a908aa1c8c3d08b451e5a047c1a0872088ab1c4c5ed84548f9b27fc5078a17079a1f32606c2cf0d5a0c5a603c4f11e1e134a5f0cb2b066e264a5edc0dd05d92f5e31488708f9f129c3e74bcf81f62e025e2c389094e3c7466b476f8cfa1dba022cb81008a05425dfc16515e30ca4578832487e7091c1f948b1951e22c42218aa89777168c3b24a4393fe249c52189ec970f038c63348b9832a22e23e7c44307122e1c66b83cd026a291c3e74b9788860f342538b878712114c1f885c50e292e0e5b08af7177e3a8c5f14b81812a05425a2c44318952d0619b879293fb15c479546e58dca27f419b8936967f28b44d6822a960f3bd42434afd85aa0c8a57dc4a715792be60c78ec295ef2efc2218b80942312cc2568a1095eb12b45474af39eb62a9a577c44111fd0b5e16b832295d301e401085fe9497015402c8218948f)) (q (ReplayFast.packedGroup 6 0x3bcc0d286df8ad61352187c18100620c3c51d46c380960e5c34ec02903850c3e4fb813883030c3c25b81808b1316ec2c4413188861dfc3be86b31d3e04c4269418183021a7418746ab843a1d4c2c8469d89d619ae38e88108bef0c0c4e1418183020bf418741818302272a27ac56b0fb21dfc39e89da861f060401881390bee13d4317844709c6189c27589d70cd6047c4a781ad06761e4c2a0867b061e134a335c627064a0ca461c8341043a18cc33b8f770f3e0cec3a989bd1372170c2c845fd91ae275a27ac031030217f408f89d709ea2a9a2fec627064a0d04579879f0d0e1dc44eb430f8bf60c3a2fbc031156517d659983371339178e59e83371351171e0d981bb005504e60188ac5027200c44a741398b8e178c0188acf027200c44eb45e3859e18c42e380310bc62f8c57b8317034a1ab408f85f517ca11ec5b08b8318fe33d22fac03101d22f8a2f1c031129e00c456785c7059e178c18b86ad023e2f6c5a245e38062171c16782ed09560c5c0d2863101ba178c5af847b17a616ec12285531799178e1c788a719e9171e0188a988b1f0bd450d458d866e27722c4c5650489150e19b8e148a5729ac17b89ca8a170e3c26b8ed908b5091631382410d0e3c9c44987670b4a178411f8590848309043b3873d0ea631b4122859089eb189c3b885410cf6311c55944d9835a0cec5328e6509af189c46044d58c9a3aac636447b8b5e1dda22cc69d08f5022e1818a66806300c40458ab4887f321c3b2408b8062022c55c42db888a13c4269408b8062022c25082db12890b8663e845885b7190429186271bce2732164c09d0b1a13d209cc33b0271093625e83a482a7189c2a1888e827306b4313843e81d3159c1c684af0275022e018808b094203a4554830902720d642918627153a3c9c7878e9f0c7a1114278886d1d5a273433984d30592171c35540e9939a0cec4a2408b8062189c045815301d22aa47938f0f14fe2a741e685f681d300c404584e501d1054e411866a81d3196c42480e881df178c3d140e994da2514313833715760bcc793867b1d3e169426c8543035a2732045c2cf13ee03bc16780310116267c4bd80e9130d022e01882cf01de022c31383371162047c07ecbbf0e41022e0458b1e81df0b3c4fb8031128a00c41678ae909ca196c42480ef066e0b3c31382f30a7e3c9c33d86051d3e2aec77981a50a861362077cb35165a2c7c5a184430c7a13c42dd86730f3e1acc269811f1cfd03a64ca849b1425022e596849b166a284c589408380fa3e5a018c08300621284045819f139e18ac3c9871315562e1c54840838062022c04180e90c4e1e4c3898aaf170e067c54a40e98c4e190432d898b0f261c4c074867513462e1c2918ded09ca212454b40e981d206b44a140e98a462542041c627006212840458083148e30c40cf8a168107189c01884a10116196c4c5853f0b4e020c33a89a31946154471e838d14321a8c4ff40838c82283c47983a68063022c04180e90942273c3158031178603f45d44031811603a425089cf0c563abc40e8aab0cb6135434389a30f3e19cc2dd858900622d6c3518baa81d3022c04180e901de138c1268aaf1546189c7938f0f0d0e1e7c6238e9b0a56047c018821d0bfa054c4a5424d8c4e196c291824d0cea268c26a8031154a1a8c53d424d9536189c124c687032f1ccc0b5c4ed17f503be07786270f261c4c55780fd170e2dba07ec6870f3e142c1a08f271e1e311c295811f00f61e3c78440ef8c4e196c29186870f3e03bc35180fd09d6268c26a82fb00622d7207ec6270a7e169c07e899316d222fc5ac40fd94fa2a341c7849515dd03be313853f0b4e1a1c3cf852301de19d426a8031154903be0778993173a06b46928b9881df13b47698ab081d3022c32d84a113e603a435189d30c4e1a1c3cf80ef05f628aa077c6270a46268c26a8031140103a675186270d0e3c9c3cf8f0f0ce6274c31385230b7628bc511844500621daa045c4a101de022c32080fd0492065c074890d06761b0c275816b131a2f144bf416b8676093419d80e302d6319c38a85a719ea31b42b788c6849b148c6f688c9079a0b6a0cbc33b0942190431685b51082138c0cb83a6849303f419d808b0942190432d84e510920e9c0cf81978aa2065c275824d131a09244dd424d8676338449f41978bea135c4c28e671c1d05ae19d81ab118903f604584a10c820b8407e819701d224346fe816b0dbe249a074c64109c6111c25e858f08d201241cb80e906e61e0c39b848c82d7093422187cf02d615bc46846df91a627fc1c584b5010d065e04584a105c203f431685b51082138c3e68dfd189229140cb40fd8c8213ac07e892b14060e2c25a8087121a2352043c56f00c6340c04346558caa1d0a170c08b0942196c272884901fa0b845248907033e124c6498a1685c3128432d84e5109219041d3819f148a15440cb84d719c228620cbce0f138d03f62758a4709ae16ec0cf8e0f141d022e04584a101df273c19d89468117020c27d808b094203bc0cb82e106761b7c07e87a503562504275863d0f7a23123d2c94109d618f43de80a31c5e0f3449e46df8c5a16d43e486de85c313ac75182e10f4a1ef446787918352247a170cea309d61e4407e87bd01460b823dec2b70af60d9432b83410926325a170ce2f079a2712077c4a101de) (ReplayFast.packedGroup 6 0xdcc1b84083884e020a16ec2191f56085214cca1501dd04ee2ab8bf681df00c40bd80ef02760b3c172829902760b3c30580ef05ba11ec17982f705e6271448f8337116614aa179c9c309b224ea16ec29902760b3c07782dd05ee163448f42dd82760b3c077893b0c4e270c1e7856514e90a66077813b059e19ba09dc13b01de0b7414c82e50c6211ec1818b17071e2ce466b866d0f0e204216ec0ef09ea04ec07782dd060603ba16ec2dd13da259431a81ad0dbd0b76181863108f62c3458e83cd05ba2c8a172c2e505ee274a172ce6513f104ee077813b05ca0bcc2278337061f18d462642f38c4e27ec593830f169e25c419d84430c6a148c24c42e581de04ec17282f307e6159431383371c250bce2b28e9706be0912172c5650c4e0c3c179844306ba15943138589124618d470987d909aa0b94345444f85ee24d21f9c2f712650d764fc886b1c250bce5938b250aca330a09dc0ef05e604ea191c5c71de50c3e59c8b3b0b76159475087d906821dfc355832285e70c0c1798b4f1676110c22a87550f421f545a642f38aca227209dc13b05330c0c59242458b76307c3ec413b8c4e04ec4c789650aca384c1ad8e9682770c0c2c48b2681df03bc09d8753059e1b941878a98827700c4036803102f604ec01884df0cb61ba42da82450c260e9c2bd8904848b00c40bd82cf027609145048a21142e26b4665424582760b3c16186270a46091414c84431d460e3427942458c260b3c179422b802203ec485415380c6352a09dc03102f604ec1678a95155e110c0a9413b806205ec305847b059e0b0c09d835d0456113c1f98244889f184c313859486bb272c1ae894287e70cd470a422b88860e343b8897304550d761c680e30cd504ee167813a85e724fc3138595138d0b6e2dc8e628277271c17a8a6681df00c407782db02760bcc1ae89bd17a2110c0bd867486bb0bcc16d80ef027600c40bd835d142626042a18b1886bb189c2f189a916be1e4c26b8713035a142c51842f381de0b6c09d803113222d5c5c9817b16f60f34291862716520cdc1c5853f104e169c2e283f318410b6e077813b0ea60b6c17989bd16a2150c5e842f385b60bcc2d7865b196a0d743728e1486bb26a451881ad071a308439d8e9f0b4a1f545e642f385b60bcc4d48e03137d0bce1798337061f385455942f3967a380c5a942db96522e4c4c8865b0cf62e542d78cb50b1d09164b38e0312e1054e1c68b3f10d623fa09dc06d006103be077803102f6054c09d811f048a2a541c68cd70e1e3c3c16d87a51331091659c8b9b134a1c745bc415382a60a641228a8b14262c3c51b8e14848b04ec08f824485330a645b4899316b228740d68c5085332a342208a6b08a229f419a882082a704ec08f8153048a2a2c5098b0f0a8625da122c62709e21114269844509e2191c49f41538c4e054c5b4899316562f845ac82f30cda142a0a9ca8d088209140a98978848b133c58881538736314209dc03109be1ab42ff8ef3179d03be018813b02f6189c07789bd176a2d4419b829917a103be01884350c4e03bc559830f02a62d4c4df878f176d054e2dd81530c7a19ca0a9c99d166617d40a988ff0a5a0912077cb7313222ca45ca863d16f613c4077413b8ea604ea18cc76516e104ee36b813b0c4e196c01884df10921e0c18c8633089e26ec4b78999136a159c1c684f1053216fc466835c889f110c3d2838d023e08ac2298325066e1c3c1a08b4b190d0c663138783088618b4227811f0f4a0c644cc47a588860e341158453066e1c3c6038b308f072c944c6878f16dd0c6627884d28277196c01884df10921b5c18c87830f4a18cc09d899b1cce19ca09dc443071a08ac09d83370aae2d323d2c6d70632110c1c68cff02751e3e19b82988f07380c18c4771871a159c09d43198cb600c426f88490c4e0c6473c829916e10c6618c86330b7619cc4c1876583022db2339c4f10e2219cc08f879f0d560ca218cc62d089e047c2dd87110632260a388c63d09e2111438886728ea705ec01840e9888203a238ec441099d1b5e55780310cb6137c424894315620604556467b8b760c62269c4d30e461c4c71d467597262d445b383371041191e269867b05e6299a267c38d066e23fa228c9ef141d0c3e221844516e506062a985b9048904e62718468806304e455a8139030200c41678240830306040188139048106064fb803102720604120c2fd139d060609c8031152230445554031827200c4562413984822ae433a82fd006209040c082cf1476187c09c84e3135e0b0c1874139827209040c082c30cea25142918627035a0cec1e785410a7e3c9c3c98a8f0c8e19b42d384cf0dae114448446758482060416789cc848319d417e824100622b3a33ac24103020b3c4e9466b835a0cec4558c20848319d412084b704820604167871d0cd50c7e685831e8e3b13ac4e5467585fa0906120813903020b0c30f8031129e138c187424183020b3c0188a31126e04e42758241141a0f343e5424187f2293433a85bb0ace090218cc56704890c3e291862706310a66278871c83030c3c0c08031157903be2dd829901de19ca38ec4450a8221b433d83411e9a134a187c2fd030227344fb818115720c3c0c089cc861f1c7418781811de606943b28c6d0e763a7c2d287d50ea51d962aa875389622df238ec30f0c6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86410b871b0a5915861a187e68a73384429e8e0c8a5b200c2ae880a8657014c0fe87b282af204c10f882c818f031c29d85391c69031e72e853d1c6d014e3938052810b36642968da280a726842a8856100a614f41d3884480a702ac01081db015a02a403d80791a9e34f402985d9135218746748d5306560c543f34053815600840ed807d1ab2103c03b8d1300f234f403d8d4f00a602a44d38d5f0a7220fc1d683ab0b5a16ac30e87d3103233a40638089010a055c6a940c780f234f4054801f018e041469645618c1e158440389a9815a02ac03e807b18f51586055802103b602b403d85870bb215844d3853d1005269e6a7858b1abd1586055802103b601f42b08802934b111c25d848c93470c9c3bc800c91d701ec03c88ea9343200c4d0883b8aae20ea4d0c551074e02b40558021028217640ed8d850a76355a4cfc5b10dd126762c987f692fb15ac4be499b845e024c1324999836e098246ac56711a9265e19f8686932b10ac08549938be216124c7c3fb083610e24c6cb650a5d22662908c5690df2264071886e8c13180c304805700b61232118c22f0462070a4c5c4e111e5164614a85908e8f18bc3a3498788fa0c4a0aac28d02a91cde1988736919b23346e746ed802a1bb24c2c2d11de5260e711853685b7157416d404f809a013a0e0c66104c20702027c04f00a634ca4c0c4eb196125fe333826292fb276c256859292f731cc26d84bb12f301241f5497799361104785497589c60f2a48ec07b051622f248bcbb309362e3a488c28b0475243e20e836e8f2315ec32b417182e2140a2bac5611c963a142a48e908ac3158472385391c99158629e853b1d0d156e2ba8561122e24442ad890e834f1e444e781a7128d1e460d58790922f15542b289168ac315842b6857317d115d62ba89130ace24722bac5750ade2fc24b9c62f17cd259e01280f492a337d469783b71be5252e0118396926f068411949359a5637ac1db8de8926702dc21c43e588360f9235fc0130d7d24be6cf8d990322367235fc027072d066e0cd82871f250016002800b0d7d24a67da8212924716c413048f591ea3bca484c61f0c26122a479c6590b561ba246bc5bf1802181439e875b86821d9c3ad48d587160f462ef83d10a5d15166778545060d234e0b2817e91a3223c5e548c98b6e3a82463c41b0b9a0ea23d1c6010f45223e1a0888e91830ac4660460597b23d7c6924215862208522c8c5230b4e18142c885308637300c18d48ab9db62c1a412c04b0dbd1f7603d82870175150e28885428037016402a800f00360adc0e382128e370acc0e347178b5e1c5a280c8ab0a0213fc2634501915613fc3ee88ab016602bc28087f900ae1c6c24f81111c111f763ee82fd104922fe236821d1d8922ce1e483a89087049462347d78fae0bf442148ad888211e2455c8ad0ff1210e45580b3015e14043fc88b1104a22cc1cf8842916713b465248b18ff213fc456c4ed0fe522ae32088a9901a0bf43eb413189d604c22c8c591034a0874130489d8b620ad42f948938126099a447c29506c91e562d6879490d718ec5ff43a58c820e9222ac08f08a9209e0668108904715246198fa5039d20863138686903b038461d43a5897e0e92408c1b71de51fd616982ec8fab069429b47cf860629ca3e6c3330d0d1f2e0db83168f371e6c3ec45d5816a02dc2ea47c980ee01f420545ff986a35dc2ff8d8c8f7b3ae410d47a58852122a2fece931d120ee46c545f78bfa235c2fb435182c20d423d0c0b3086d1e3e1328267055608ea3c1c30511b51dc60a180fc8e6f087c12741bf808e06fa0eac2230e6e07523b2cc6f1ca236f41258e1c8dbf01f436f47578eae394c6e282471c491d5e3ab823f049636fa3abcdb90486387a0e0c223001207040ec475584fe08ca3a9c5250b86316239bcf571922090c105471d832a08e2384c2f913ad1b9666f8117021e34da36fc37500551b5e05c82328d570ad4133468b851208ea0e0c659038232e233dcf95001119d61e586738c3e0bb2337c4b315e9135626a86768cd70a347c9442988523baa323ca6b09d629b22ffc3b11afd121e2438a768beb0dcc2c645e39f72236a2e2ce611c5608fc72c459588d6173c119458f81ce00aa2c6c2d105a600aa26bc4b909ad150e20f84368a5734ec23b8d8289a73c7c269450b9612170c58244f5888a13c479244f391c613ac47244d98686295226bcafb1531135631d8aca89a72dac2788b74899f190c310449994ee0bfc47744878686298a0fccc2303fa07e40f68d5088f7241446740d389be1ba2068c0d101a6188222ac4e50ead114e1a18bd888a313ac5e2444f86921c22077c03102f603ba1e7c4af08a10c66257844e85ef2e5424d8bb681df00c421a82f7097203ba115c01f04550bde17b85fd01de124c01883191d52137c308861302ee11a218cc31901de12bc49f43198062137c32d86e901de124c18c8453079e00c2229c61f08020faa1e7c177079d0c66018806d01de12bc54a84a3063111462518b6e889f128c5b942f780620b3c0bb82ec81df00c40bd80ee8533123439b848681df0bdc07782990bed0fce29187f486bb0bf42fb42f785fa03ba0bbc17702862bc2077c2990bfa0bdc179803101de0bdc1ae8143079f295c679435d806205dc57842f7853200c407784c10bf90bce3098f1485cb) (ReplayFast.packedGroup 6 0x9fc6ce81270cfe3692016c0d51b2e007c0058d9f0506368413f8d9d062a0a046cd818d017208d4013875f0452161c2c5809c8017007c0058d9b051a36843388ebd1b55002e009800b03ba079c030400b825600b46d584190182014406a8d9700e208d47df8fbd04421a1404281271b4a1524646800b074211c40504127803e02e4093402d804e05bc20b802d1b4905be028812b0182007c06a8d9700e208d401382210d0a05bc6d080c101aa365c038801f0172009c3798da50a92339a0b7c0b9051236740c68c8d0de63692060c01f017203546cb802702b236ac01e8d0f0de636941db8da908fe05c2016c48306e1007e00f8019010a00b405d409d9ee2369a016c26b1b3600b4060809d1b3a10341398da104d6366c06a8d97046a007c20e816f083e36946d78dab0a92056431040c184e63684042803d1a1e03046cf836304ae08246d4402d83d2367c0f5802d1a1d027606a8d97013a0564152409d883603546cb8071046a10341358d9b00a2027435480c3004a369c108823b061204bc15242119b4e1034038823500a2089c0408587042213341524211881a009c00983d907ae0dac1f683971b4503160628211081109d624180c484e709cc00c801f010a22f2139c019003e0214137cdaf0176107c2b64235804a09a40ed823484d700940ed42359b36006413d8daf010a10841a24211884e16747b84209807a080608e8d0e832b0654129823483eb10642088daf1b4e0dec39c41cd8bd210ea0c4c1a10475021601e808482570304085c03d1a1d027e6d184fd1b4902160428d0e8137365401e810a810b058c2ec407b882e10642098da51b56261c6d3406980b6014c05d8c1b04d20a341418d9d1b36367c0c68651039a030435e85a10dfa162c1aa8da680c33afc687403d8196368c01e807b1b4900f603081dd007a36b40fa8c691b310186030808500d2367a042c03d1b5a014c0308085013636bc04f8da10bba1074035835f00c208046cc809f1b4209bc0b180550fba36743b0823f0316365c150812b04e9026e1478994810b3654030809f01363682030c061010a06246d240858196368c03dc03d076236b2030c0cb007a36b46d18061077636a2030cdaf00c2368c01e8dad1b3614ec03581dd1f5636640428c8f07621af46d2859f083a14742bc84370c8a333a030cda3007a36b42ed83bb1b5214747608210807b01ec6d2803d00c2368203dc07b1b36082428880171d7d01ee03d8daf03131ce4081c0171d7101ee0c48da100f6365404dc103022a36a203dc1891b4210740b185730dfd01860308d9b00f601aa01ec03d1b5e027c6cd84210135027e1398ebf041236b404f826b1b4909ce01f8279041209cc6d64279802a19aa139cda3013e08461d88da4813f01540b28053051a027a0c4c41d0135059e1df8eeb06e6368a081c10302170444687410382ce3ae46d580170ce21ce46d7407b891e36640ee8cef0a8e1b4435c8ee90d6a1d7c1088d9f06be09e40c4803d1b5e09cc6ce807b05160c2c05b816102c6042c0818d968617015448e4273807a123c6cc8551185208fc62282a10616317a04dc05502ca09cc6d2803d1b5e0a4404d427380aa1fc46ce848f1b3201ac1088d9f04e606240ee816503961ad43af8c150b0e10ac2118dae88570a4439c842b004602ea328c0530a7a14ec6d286db1b5d15d60828d948a8711c423b80668207040c6ca451198263baa23ac3b70a2236a21a2c26d04e6367c8058d9c83bf0de460b41678196144c61680c90a863b2c3518cce80cf041c6ca4061807a36bc147820900c100f60908d9f1d72032c6d18067007a36640b38d9b041201aa0b3c1df0aea152437a8685191d019e238816700ce36520b3c47702ce0a9620f8daa80cf058c033810682cf11c423a84771b521aec6d5410b80aa042c05d8d9502ce2892135c0cb0ca101ce2c5826b00e6305411f875f0d9e3e041a282a48ca30ec46d1462180e632fa0f4c1e903be079c6d68d99091e343a1f2c3f707c9172e1fb8da28847162c77a8da686ab108c02d85dd0a7607a41368c1b1b3a06343ae86e70d7a08fc2d08d990b96161c1aa83f71b460efc7d58d0e8bb304446ca402d805a07846cc45758a920da420b83a08ae7120c2b6c6711b55158639584908a73011c07b452d8b620acc4cc450f94de0d0c52d450394e20d0c52e44858246174c10d4409890a18821a6c0171dd507f61a68e1b03fa350a1a6c1f303ea3572195c9cd128a06b455a42cd8cae16a432c82cd194613ea166c50f0dd1071e1c689ce80ef03c4271890a804301dc01087b2827b1504328813c80a714b41668053038e0caa03bc07700f61c2a010c01100421c6c0e241c7869a004401082cd18ee071c0298551106a00443de434d859a014c15b834d0ada0bf43f0434d85fa1eba195c30305fa1f6a166c2cd00a60cac2b5881686570c0c02942cd91d6014c00680c718ee0b343dd8573106d0b36627805282af02ac0548357134501e603b807b081101762d98eb280a7014c01180110042007c644405386561c9c063805300ba01e2063c8eb059a003203cc803107602ac05488eb069a00840ed80ad00fa01ec03c8551042e15840db8539074e19040a085030bb215d40638e43099a055c3e845618ac21faa393c0530e4e0caa3d9c07700f6316a393c55101560174008802103b6)) (q (ReplayFast.packedGroup 6 0x9e62768c96849b190412642758b621d1a139c0310b661dda138c6370aaa3caa137ccfd0716340a135c5bf039d09a63148c3a84971304234424383f63aea11fc629103908d60428396844316cc42042118842007a104caf901fd080631385570a423b7c67e41fd8c4a384a0fdc8910a5d07d629085570a9507c629886d9032107b60f68bf70b862fe20f6c5bb0b7e2fd20e6c421039907a62908f3d0f4631c20f3c46b07520a2c2eb41cf887e177a033c5bf00cd06be25a84af09462daa0c9c4e107d5033624680cd05310646162832f05cd06361098171851a076a0b7c2f31de5059e260865682bf16ac3bb410d835a1cf436a87410a61041e086810682bb12742748f2282b7016c2fa413b8276056c47d4025802a009407b415b871223e209dc38d11f104be26c8b1a825710441e941278b5a1ba2090c0cf1d91046e020809282330b4c084411389b229a2086c1ed03f9042e67880d90ad6157c5f440d999e203645f8410783fa07ac0f08d4c8203180c3068ece81b333c409d403d807a15ac2c940d7805208cc11c828b19c9031620286ee8187009400981c28183138442440ab8b5e3a92052c65915ad027e2e78700813b0e4c66e409b8b66099a042c027002e03d203dc41b07f60f9a005c00b1b8e36ec11f8dc080e73ad45de40699b16363c3388d6e80cf154c29083d080c30cfc45b4053867e20a2028c3870fa901362638468807b15ac29b40338b5a08bc235402d8dca045408e811a803f0a447bd400b801639541238e268017092c1218e20800b17442eb842708d5000e0018da5007a343c0028061077e0272002c0031b4a107402d803d1a1e00b400f8d9b03ce021402680331836367400286c10e0500160018da5083a3bac1b3800b1b4e36bc042805b009a00cc60d8d9d0b1601446d68005185a30ac1ea83ed08721bc42f58ec6809b002c6d3807500a600b400f8d9b04da04ac0058da700ea00f4687804d000a089c0408daf0d261b340018da5083a079c0428eeb013e0d9c06b8da880a70014016801f1b3609b401e8d0f03ce04ac32940518016369c03a8daf0006369420e8005005a007c6cd826d007a343c0f3812b010a14ec03486530067368420e808502b6057c6ca8fb11b55002e0018a5f1b49001601e8d0f000a044c0018da5001607d46d5400b80f636bc0018da508fa309a002c0031b4a00f4687800b010a041c24084831b5236ac20c8daf07820182001c00b010a00140528002800b00cc01e8d0f005a007c6cd826d03ce00141dc80611b5e0ecc6d181cf0d7a168402988231b4e106c1f280510b0e1cb2029c00b010a11c408080668067002c0428003813606bc00140058a92014a001c003081e10546d380331b55000e016801f1b3609b401e8d0f03ce04ac001800500a714f406c4033883e00f468783b308ea172c21b401f80a60a1c6ce828f1b5e00b4095803d1a1e00cc6d681fb0bba007c6cc86cb0b0e162c6d383e500e5007e019801f1b5901ce1df8da2803f064c01e8d0f00a602ac02c800b077e368c025802b06e6007a019c053050e36741468da1051e36bc01680331b4a297c6d3858b00e6080c67b40739b3a04ac01e8d0f1b3207c41af8190806703040198eb71b4d00ce029828d1b420a1c6ce828f1b5e00b409582950b1600cc0ee820306be24ba019c053050e36741478daf082e0a346d080b9005a04ac01e8d0f009a33dc6cc80730bb600ca060c03d0186343a029c059005a00f468780851f32369c0608da503ee014a060c059010a1074062405380b200b404283c9018236ac20f87dd0176367402980611b5e162c085841f007a343c23a843a8217014c0308dad1b3a04ac2ed85eb0d960eb46cc82030f7d0306016803d1a1e002c04283b9076e01846d48daf018209c41b6840f00ea04ac01e8d0f009a002c0428fbf1f7a042c2a183a0821709c40958075007a343c026822701021a4c366808501af09c428e825706b20a9c2ed85b9087a0fb41ea40c182ba15d2016cd9f01ae03046d68da5005a17c401940c38766368a028c3f7087100ce01e8d0f076e014421d402d9b4a030c0608dad017200b47db80c1017202cc056808506c63684030826e805b02e405980ad1b5a02140ee820d040e36646cd80611b5e323c35e86eb0066106c6d58da70d6e30cc0168d94818703040618d9b01ae36942a480d980c236ba06bc0c11b5a17c420e890f087601b42be40d580b6031605d80231dd5030e0608dad040e0462060c03d1a1e030400f803d02ce343a060c053007a343c04280b907721a9c6d2409f876e0ef404f409d89fa368a030c0611b5a367c2f38421013a36a42eb812b04d20a44145828f1b4236746cd835f03ca0fbc2a386d1053e08fc6cc848f040102762f38421021901866d685e708420484687843b023a014628e8da8805b002c04281ae803f0ee46d240058a9207a4001c003000a0e82005c10b0bb208d40618027185a30ac06a80d701b2365c038801f0182002c6d7828505220a2c1478d9f1b4236746cd812b062a01440168da504ea36ac0628da7025e10447b2402d803e002c6d782851b3e0a3c6cd81e5051636741f7801f001636bc1478d9b00a203546cb82911b420a2c6ce8315031a0a146cf812b018202e40388235004e1ad42a3875f1f7e08a420785870139002e01686b5003e002c6cf82811b36) (ReplayFast.packedGroup 6 0x25ac1988ad88c9f25b41988ada8a6b224429a41c38052005c0e14621996e0752015c0f30055010e130804304c50f5e21980ba86db0db41eb460992f211a2302c6670be50f5e1cb83d6805703ac015423f888208fa301c341192d17e61678ef303761ab441e85d9819e03da223c44f05ad082622382088b9712ec1eb420998e612ec10445c7867e20822d0c5af196902be2dd80ae8aef137462e41c588c20bb2021c043038906860d0823884eb09d42bb459f8096057a2bbc62f09c615da2cac2ad0175164633382668143058c050458f81020eaa0a8c35102a116366c681111c150f6e1ed843a8af33ae410b456d81e219ca1fdc02505dd003e00783fa8423003c108409f801e027a294c00f1f31077e00781de8a03003c412401f801e007a16bc00f05ad13fe00786de889f003c2274471801e16321ecc00f0b8d0c8e00787f085b7003c6174265801e1e6212ec00f1e0d02ee00780ba8057003c015415f801e39c2077c22102be03ba0b9c631014905860fb8d5481f716cc37440f58dc6373a06dc4e511e501d603a8c6c81670d043bc408f8b66023c13240af8d1216442f0407580ea1d12040c00f02e50166007832280af3214448889680ab1dbc2ef401d81020f6200dc161028605f200cc00f01da163a007c01b00ae02bc00782f102de13042cf400f815e02cc0078019003a01540bd80f50bf1015600d805700b201543278217192902ce00d8f150a3a02be00d80b300ae3bcc27f84e70af205bc17880af194e172c26140b381b6006a02bc01b00ae02cc03687f2816703ec00d801900ae097400784ff09ce0b6c2bc82ed01ee006c68c80b308761a8c3d0425d803632643f940fb80ae1fcc00d806d01b702cc2b6843a8193154c46b40579a3211c400d80fb015e015c02a80db005a03c40bf84db100a032478a40db88e203ec00d80af0982036c2d0883c81b703ec00d84c108e23464057850101e2138c29582ed100a097406d81508a0302bc0bf447181f611c400e801b0032003c28085291e2a18440bd80f519e503ee07d847105b503ee07d801b0ae7147478a40fb81f6184c2cf82ec81f711c402b80550032003c28080fb0a3a00b216dc8b1003503263088caf01fd016e29282da803703242ca801b0166007402d82b70875123e0bd84c68193123c00c800f1152032407b8d19015e05fc25d84db07ae32bc40240c980ae0154176802d019215e2247c80d091e016c00e801b05620adc3d487c50fe62024252833f13f9016e2b987b08037007400d805b02f6180c264405b803602bc28e817e8037016c2b9801b0bb21f0a00dc60500b6007468c80b302f6140421d87a10c12017400d460580b6015c02a8019001e03d401645f980ae0154016405b8bf2016c68c86311496146c377857c8bf317e4301cd19193e1d343d045f98ff2016c52585510bf220e440f84a70f8233422fcca4b0ff21544259850d0e6a1a4439981350ffe1934419881b0bf21f7a02dc5731a321f0c02d87f9193e1e84259874d0f6a1edc221850d0e6604d43ef87b880b715cc3e1805b0c6234646668ec680b718c468c805b00aa3b1c28e8caf097217fa2fac5ab09ba20122ecc2fd0f59172e295817e8b4303c40bf459f803a0064007817b01ed1676264802c8b2b05ec00e459381e21e5c30f84688af3016c02b8cc88aef029401845758b5e20122b9c305101915b63eb890d1929090e1c685210485150e30f8cf28a7b03c44ba446781e2119a04dc08f013514ae078867312e9007600e852b0fd114ee314889e8a570c0c40645118a42110431f838d131902c6290839f0a5e2ff4638401d8a221fa405980b100b632ac2bd85d7101214ac400806d0b7e1fcc251839f003a1304746452b815e060a00ec7fd00b6015c02a801d001e0e643f7838d1ae604446fd45298982326428045118ffa0e9c320880100b6015c02a85570fe60e7c70281111b0513f66b28cbb1ad113a60f28d4489b316c440244d58a42154c297448f8c721fca246c48d0ac615bc5f5448d9226155c48c448380961d42240c1ed1cf511fe1d4846b051624da0c4c289031111f605c835683c714842b781e288cf138c23344798b72177a20ac9f3082a289a03ac6830e6d01be03780751b6911d63138629171110fe2548876885719847be826283c7169c2e086010a660f140f1854e884f101c3b644238066109c3ca441f8a563642116c5ad0a5208b4236441d8222043c69044199b9a045c6984417836e0bc220ac4f1143d1046311877b1465103e197884e881326cc4df860513710fee30f84490896171c3cb43f7871e229c64243ef804e3e521f3c5570a4233f21f2c63b09d619da008c01112950b2603884cd08220b221e9cebd07a50f5e22380fe87a7111c76180fe87a321bc07080df1435081e1038db304bd0626309860b0c32187c0c443cb910e2194443833313bd0f0622284f108f10efe1978686877b18bc38b43bb8c6a2672139c15f04e507a62a981e88383196c0e043b78b52231a125c4db0495040626e8100824f196409341d59ed207521d0c2b512450e4e2d886aa86fb052c08d4121828604821b6c44712f50d5666a80090cb23bd21a2cf2d09a90c662d48594861716c43c7427b84f6208a184c0130d890bce25c8318854b15ac2bb42a186e60df41e5429f851a048a143c38f0952233213fc6551d31))) (q (q (ReplayFast.packedGroup 6 0x1c7430985d106ca0bb438f85fb01ee0dbc01383991d9a10e47b883ed02560474183c111198e3802095c69502560c1c381412b86d60ebc1b48d411b0e04ac6c5436b9afa360469f836b02551dde28e86928d2b35846bd858b1ae90c1e34a8306831b06341b2477383aa0d923b7c04900960bc2349c4c31e621a4c0b7476d8aba159c55f475d9b12358c2c58d928ea330d465e47478946240a3a0c7410ace2eb42788bc68e832edc2788bd28e6f3eac75c80f305e11c9e2dd81ce8e2f118c062c39101891b6625a84a317490166270844b032611a41c880eb005700ac02c46cf9f3631a41784693841a3bda348c1ff09963bcc64182f080e73ad403946858c3a0e1231ccfb3136d087e573821f131118de1c688a70ff5188e31e89e88c03087c4c84073974613c403945fb8172255a2facc430bc914f677982ed008e3b42297c0c9175114965c580c91709120e5d78b01066608fa23ec47d094e125c5d0447d9b862dfa23cc47d087510461c68c751d750f96776843a87771a4c178439b8c5214fc2d3838d0a5e17ec47f40418562105c3e581b700821c1a19cc38d0c5217e4154853f11fe169c2fd852e866b22d406488ba856703842a9852107ed0a1e1af85e084e30cd439b89c2840f0ce4393414785860e6a062c02b05d9013625c804c80a301443c0404d860601343c1409b89920a62047c61309921b6202dc78101e2120c295404d8f9e016c026808e80b7016c2af830314e229d431187850d1211e2047c30314de1c9c1388a7080b701341ae83030b6206dc15982670c62157c5388a6f0c6e1ffc3bf8f2b0e7a1c5c10a805b0cb61fec062404d809a0d7404783030eea299c538863712fa29ba047c55f0776023c01886cf060629b45338a710c6e33aa047c09b07760d742af81b7060629d453886370822149410e808e8137026c01886cf060629c41388a6e81370eec1ae855f036e0acc2d88267013618d40a38685040e3caa0a3c7d90efa3a7c3bf81350c6a0b3c46580dd028e0c941a083e518ca2aa4555828714f90f965478a9307ca2a32292ca6d14ce29bc1438a648777157c1ae853d070e0eec3424335866a0cdc48f411b865a0cdc4a9408b92c60cc4569405b836e232c32d855f0efe1cf43fb83870a7a0acc2d88267077a046a026c7cf0a4a157c1ae86390c9a1e14300877f0e7a1a44026862500b60c4404589db1682251a02dc63900b625f40454311836e16c41598310818b2a441f980c514f10a0614081da8a4b23dc026855f0c9a1dfc39e88f70abe18941ae8a6714d229c422085250ee60b0c77981a5180229ba19cc339066e213229ec00f0a7901361ae874109c618e42af864d0f0a18043bf873d0c5e1914312800f01e225d4234838705ca131c06587470bea1fdc537805b009a251c19b86868beb1e14300877f0e7a2a8c560839f0bea0f9c12a80ab15091d1e55f87f7158d0c461308267062224a2026c4e3001e03c4355804c8e8318e42af864d0efe18943a083030e4e1a1a3a0c35d0c4a204416783030e2e1a1a355c5b1036e0acc133862f09b625cc417834f1eb2002202dcac3157e2b0402d8a9e8beb2b1c5668aa3091b1484451402b8c3e00aa13ac65b04e903be27280ee854b0a9424643c18c7a0f02086c33b0219164e19886aa88eb19642fa407189c6164a007c077001d01be038806e8643189423a41898642062239cc6270f25194e2d6899a8a8b194c48b432783c2151216bc32705ad016e31f805a8e6f0cec49d469380921c1a165c8270fea0422154c2a9067e0cc444542a992be0ccc42c412d882e03cc3e582b1025a1a4c1548db305951cb607888148e571cac4b2833115a91cae19b832d12a915b6078856d02711c9e439833f12751c5e527833310e5084e109896f06622b72109c337065a257a103c64d0efe1cf44ce87c107e61c5c1968b0c8083010401d820704250aa61588417036e1e0407986930126081a11dc08f01360aa411d412d836e04b46d98693836e3ae410942cb836e1a4c165471b871a29e238bc38d07162b8a028c0510a5500ae168802b013a11c2385c5bb0ece1e7c46885e08897187c22587018892016237fc2b104351bf601886b88deb0bf44e6425984b20252379c109104e112c67946cb8d96212c198885c89532aec2548a968a5b14b448f45658aca0902375c33d110515562aa8502836300540d88892890b121410c464f8c9e0cdc196895c8d5305d412e46518d52194231cc6370c711b9e3428555060629c2372c2b70dbf086c10c85d3051a0d9236dc6db06620cbc48f46db92720cec4e040198daa06ec0d98018889b009c22682988db3187c16982988dab3bcc17880ed08e10066238801905d91b3e3678337065a24e2367ca4f066224ea366cef305da14e6061853887f70b441fd46cb867e0ccc490452d86760cfc42d42158a5a06dc15982148c7318e4550455f8abe15ac55f46718ce2098233bc6730ced1b162d9874c89f30bf44ea420989f20822360c30311b51af6238802b05d91aee17e88ce8d731ae4196833712c11ae64b8833115bd1ade2ea83568d5b03e400146ab867e0cec42e46a9865a0cdc4ad46939f6a086a342c30314dd19fe142821881a3034407b467792620cc419f89e3006221a2339c33b065e0cf44ae803110ad19c64578262842322741088db68ca712c42528b6c8ca3) (ReplayFast.packedGroup 6 0x33b42d580811d6e11aa0aac03b0182012c02c86590c6216b40da8be706d504b61d386570c26118c17640c18afe00ec16580590182156c09681bd08ea1ea428e87a107661d3c0fc412d8cb218c42d68be7038a01042c640c18afe024602c803b02ce262c21e4059807604b406084db00b23bcc17883350c320b4407988050d7a02441c885b50a720164178803b1de60244231816f0c32184c30f82cb017a160408383b3054a163205ec6310d2205541b240918076030402c8ef30c3e0c7202cc059017a279c15b81bb025a030404881d50076136c31881710dde08620b8c9e7036605c218ec51d01fd02f60968059018202f421a86c2817b03043d480590076136c31883fb01fe184430b8f150b021e841d985ef03f1016609683350076030405e804b063a136c1ff81b300b21af404985b506ea2014004836303a90ffe26d86c30afe059c2ad81c90802201218ec4db08c60bb419a86190e2e0c7205ec03b018204b41fd80ff066a112c05e433591d6003205ec0ff0892184478a84db0c2e20141ff8371059619d4079855b19da16d4444842f0ba202f461a833487ff16142da80c700b10fee28e80c0863b16d44024193832610f2060c03b07ca0304263804105360ef412f41bd898e08fa0bfc5eb189605fa060c3e5007606f41d3860d0182097e7768436837b0f9401d85f106ca1dec77684371eaa0302096c03b025a06f477983ff05960b440eb825f0afe23d408382a5076614742c6425f9de60b4417880f3062e0c7435e825f02de160c11f83910879097e2de84c683130d941be818904bd06f601d812d037a0fec2d8897304221834680858087f700ec0de812d0c6215fc0b382a503922f9c12d83651e6e07e41d9851d0de616321d9c4b90e8d06f60de81b5007604b41fd857f076601f435e8375047e07142d9843c87f7234c6db43b387663bda11fc657047d07162638f3b03890ece01d812d0afe06f40da825b196e071432b823f06d710f41c88c3f0d7908fe02087a0838b131c1d386e9019f184c0e2404189721b6201dc63100821964067823f1de600ec178423f9f56033a119c44f08de007c1d540cf819e0ecc1b58040819f0ecc067823307f60632119c0cf008206ec0d981b7046608fa20fcd5b022a34b2145c11d022237c2119c39507320dd42d58ce5004e149c235828b04650f3e41e8356847f243c1f2851d047e0bcc2be85fe847f033c1f28041076611d421c841b08420d941a0851d1d9a243c16586571e2a1544319823f094612bc5b8826b16d90eee2d687e2846708cc07b883c847f07742ff8203047e0c1c13dcd7f1a6e361c6c78d8b08ee09ea1d9c0cf056e0ab41d983fb03b6085c2be87ad02dd0ece06782b7041a0ecc26282f302161e5a1d9c0cf041a1ada056c439084214a4056858e8673309c1d541cd887a073467240cf8d9e0ce41dd8339008218c41d980a5019e0f3c30283650b9e3daa1e7c339019e0ecc10880410b5230942f4846d0c3a1b321b5c5a90cb218c41e74339876601042d486590c620f3c1d980410b520ad419c836b0b010f3e1e7836487671c6c1d9841e8e3716141d9c3b30b79033e02082cf107a011c07b80cf04620ca2002c00508d917e638d8a80876715fc1d9841f85e613142ad87968767010432b83a70c260bb402384c301ee146409380c280830ecc38f83b307f6010420f8539856e063220fc3b3083e0eee47a82f3098a0eec3d0441f87660c5c1d987ad02de0bcc20f83fb047201041788f430be21d5c1b2866b04d22312024c04901a1120e0248398883f0ecc02083ff874236dc0c48ef287673eac1d9841f0906195c179804107fe16bc1ca87a087ff0ecc20f84830cae0bcc14d8631100a05fc7638c4b07fe14be17987a08907010426283a70c261b94366441f8766084402043b38f5a010420f848305e60a6c1d9863106ca0594292c5eb02fd120e3c8836a883f06dc2c080410b621eb41d986311e2a0d9430683cf82ca05fe763817e8767010415b82b50bda0b2c19c853900590dae3d78f148673131426185190d9a1864374421198ee084219ac75d083e2a8a154cef305a20632134c26903ca07ac6b442699ab607dc71c423f8766356a020c0411f560daa095cb9307122d9a020c12b00820f3c11f84c50f1908fe020836902560f3c02084c30f6901063d8823f008204ac18b82a905e203742a88a95079e0ce41348ba9088a2f0a11fc7b1034a06dc3d885f902560f3c1548acd0a4a0cd4241823f0a5d1ec609583cf0f5a1ec43dac6570f1b1e343cb47b18b0a1eb42bf86568b7b3bcc30985bc8f5f184c36647ad8a3a130a34ec69d07311ea60ff8f3706c904ae318812b1f563bcc17886190077184c30e803b01a11e8648785fe8f33012c1ca83990aee1a723bbc027002e03da095c7770256191417984c50abe1e5e165858c876739141d98e488f1f17ec21d477b816a05fa3bbc12b0c8a15f2095c12b0eee1dec1788707098a0bcc165803b021616323bdcfab02560b2c17984c50eee00b402380f7004e0e641b885fe84a7094c45c4777825615f238fcfa305e11c0e0bf80b5057504ae09586b78cae1474798412b825615fa34ac1f703e607ac70c429185221ada349c21902e20d921b5c2f100761c1a095c69302560da628e865682570d640ee82d9008217e43bb816f1e2a0b2c10681bb041e)) (q (ReplayFast.packedGroup 6 0x3da05ec04100920aa4318800b02f205c429282dc8093010400582b5066a05e4219825c80170104008806d001601242bb81b70f5216142ad810703f205e40ac80d1072a02f2083c0410016012412d86311d8d01260058041002201241b2817902b2041c41e82ed0c3e184c1688561027617ec0af413b802201b40de4107808201240bc8159001600441748107002201b40e24049866a012409d82ed0c26187c0058041002205e40ac81df0ac104ee008804105da0ab400582d307b2184c30f8179017605641d185608093012400582e9008200440c781078d9a034625d83d280930cd4024405f8bf63baa024c2ad008200440c78179017613dc353851d0911002e02082f11de6002c2bb804906fa099c2d681888093010477986130c3e0044178818f0ac2002c2bb863102fe187403685850ab6079c02f8049017b04ec6ff81111af1017e25d85cb06e60db2005c17f1de60b44309861f05e20c5c020801100da017c1b280bd08de3d0c2c2855b020e002c462405f85e23bcc318817f0c26187c02f83350c3a0104008818f0ac2056c2e580d082ff0aa41568041002201b40ed4149841a042c0e440718c320bb477981b71e860adc0ea89e68083010430c82ed1de6011c0088ef7196e01c40cf8eed07de03da038c0410c323bcc77b8f01002201c4635860d0cb2185c0da806f1dea10c40bf877280e3010430c8ef300e206dc047c585029101c60208c6b0c320bb477980470c1a196430b80111e86023c0d981b500de01c426483db0d7906d631080088083010412f83e50aea1ac400886410be20e9a047c7031ded01060da804104be1ac42ba400d91d61ecc0064041836a023c15b82b50082089c1784041836a0ad415b808f0082089e0e1873e8083023c0088227008106d6760808e80833bcc30f8613008105fe157817f04b9023e113823f04be004404781b508623b92047c08f05d909b631a803c84ab017c21d423f844e08fc085857d0992135c29e858c847f023c0084233874610ea113c25f09c215d41f2404189921c1c00b84291dd6010424541db8afa3bcc10b82d103b5079e779810705a2132a0efc05f02bd07160d981bd8afa1a4a068c34d01a106d60c784c90911067616d890882b71dbc0ad417f82c60b6c248415f83863baa0acc18f0fea04120a4c55b039104b639684d70535031e0188325029205ca048c255046e0ec44c981c880e33bd414c8027115501be18f802707d1017e05c82ba80b317fc61a8cc50ea1013e0ce81e6808302dc0c3401d9f561c7a008c01d00223eac178401d9f46004600e8011008201bc03b87170a55004600e801102f605bc32b804f0c6215fc1068365008209cc3c74041809e00740bd843c802301c402f801d002203140bd80410596012c1cc837300b2013c2c684fb0bfa02442b88072818b01dc07880c480e3017c00e807105e60a6c00880c1880232d2008c05f00220072056c28104350046040839500221bb407880710b3e11a204cc3db0879017e00e817b009e007423382f300b23b042ff40598afa013e02c801d009e017c037808100ee03c409687810e2e0bb42bd86c30c32267a027c059003a013c78a860d0c261a8c17680f10729013e02c801d013202b40788071009e11a2056c05905e60e5414d85748133016400e808189c613941ca405980b20074295806f82f6130a02fc48f0039016600e80590cae14ac297405980b20074295817b035e0a6c31886ee80b3007427184df09860164165802c80b3053400e404f8c2e1124025803b877a0e5a00ec03b0e6e00ec31880590182007405282b70d5d007606080590076007402f806f0ede013c3d38ef3062e086c06382d108e21d5415683910101013e060801d0366013c34940918e8217f41da811d022a34ca027c0c1036601bc3b7804f00b2196401d8631018e1af40138091059e190c0ef4091818200ec02c806f055a031c0d9876f0d7a0e440138c25010324cc056406f818200740378ef30436085c16882ad03b501be00e80c103661a4c06081b30376016401d806f00fa1af41f083df087101be06081b30376007402f804f00b2196401d8631018e112c35e8527070a06d43aa82cf099d017e0db86fe809f024400ec57d02be00ec00e82f108c605ba00ec15f0ede030401d805913160e5c1b386bf0022020437684ff05ca077432c8587036e080c106809906ca0b2c0bf8f150c260bb423286e9087a1414119840d0bf6048419485991d9a013c00e841f04f6128c08a893512a234d469c8d1102b209b405f82c8803b01bc027805f051604740888df5126a381c704826d02b2133400e822682bf15f402c803b1316057c0bf816e836b0c4c19c415f807601644c580c1036e06ec0d9833502be06d40bfc4c10879030602c8659007618c406082f102fe16a4052897308c211940b78581047d05fe01d80c105e23bcc309861f0596016432c857f11ea156c0bf8463017a041c1d9858c82ff0304779861f007605fc0dac0ff07c905fe060857f11ea147426340cf8626309c1b786d70755030602c8659007618c406085a9014a033c22e846508be20f417686130c3a0b4c1688f150a0211fc0aac5810421033e060803b00b219642d489730c6202940aa81bd074e033c32b41558c6200ec02c865901820ef42d4897302fd030602c80c102aa0cd402586c30186) (ReplayFast.packedGroup 6 0x5f42be802701320564779820f02fe19042268e8104ad05fe08484c3025905f62a88025005210f40078ce502e2002c0be8387006905f60058025001e10f4672850f0aa200a40b8852b020e0e3401a4171836e08ea01ac50f0c4e140c01a8ca90b4e05c4313853f0302084a0b8c6fd0a7d05b63b68ac282d335c40888df882c71ae410985b90c9d03ae0838113093603aa0acc61f0d0903de00e80f6819b0bc406681ae82ab2d4c1968b0a81171b9c0454135826a143c08386e318ca2c441a18ae4811718d43ec8f2b0efe194439586e30115003e005834f004a003c03e800902aa25a400c837302b616842e841558de2003a03ec07d06f60062007c00b069e00940078155001216840ac415f8e561a1c3cf84d30cf1056e2d584e50f92115400c852701ae00420acc025001e1394318808f0ba10556007802502aa0564351860d12190566012800b001e01f400c83df009a0dd4295848702aa16bc1a784c909ae336c65a4155804a01f400c83df0ba1003e012800f087a053e3c8890d0c260bb407880d081d7143c083850302261104290853508ad01661a88b80801f0094007843d0bce0162053c527014d01662b68395003a0162007c00b004a25a400c800f036e1e04264400f802e009400584c9098e03c4271800f05da03ac5c08613092205b40c1414982920a3c33f4149857a121208dc50f090e041c1c6826c820b189c082408b8236022a09dc57d0216120206ac0a901aa2e22097c04d158904ae57f8bf11692114c5f54121890e12b4083ca670686294a082c6291966087c5c240f784360a0410b40ed9cd603b472c40f3815237646108bf481db04ac054821f01ab0e241c68b6281530e2c1c68b56805b0c24084402b8a1e15542434025803a002c3868025059e0c94090883c804b002c01280a902f90096005834f01aa18c4015809b004a20440db861902de03ac016810709a227840ce82f2805b121c02685ad1d8d0096012809b01d600b2034c1090059009601587770016026c1a780d5090603b40368791004a0dc426889e10a2a175c03480f7069e041a034c34f00d212bc251812e80d30c1c03440ed801600ac3bb809b069e035431884d10a3603ac28a867b0cd203b4179837100b217ac21c808f009a121c08340ed8e7e1222075c16302b1017e775805e811f19640b4402b801603540158811036e105c35582d101e6026c0b7808e8057035404d802b0a860bb2015c09b01aa136c005834f0c6203ac07980ed07d600ac1cb8375001213440c7810502761ba43c885b4827701341a78487025b03dc083cdf7022235ba082c0a5087103de08a811d1a6103b630f870080570e44015409b8a3a0352012c025001614f40c382e9016a026a06ac00b0309034626184c90c822432066c641019901be167847101ae01ba061c57b1e6102f62b38557159102ee28185570a1d02de3138b02815b19643a640a78b520c641d4409b857a3a72047c57d015a15e2037c61d002211c2020c63b04d500461ef872e801b2f346328b8e80170074005817b0022002c006861905da03c40208ca300de20442bf82b502961dca037c0110016003430c82ed01e201040768ef30cc6183433086590c2e023c486869d0386052c0da886700dd023e008800b001a186417680f10082328c779814b0ee6083412a4041899204b2006c00b001a010426c82b51b6e05340a7897f02ea0a241e74041801a002c318805d0879003619a800b001a01041b280910bf6007c0478c9d0be5023e006804106ca002c04885fb011e1a8c21b4091907a00c40a68172811f1544005800d008205d40ac836506820044047859d05da184c161861f02ea056419a84e30a561cb41de817302b601142498491023e139c048879b17de26cc5f5875315fd0246028873b1d3e0d12047c00b0c6205343774041801618c4020807184e610f2020c00d00160d940ba8478801b002c008804100e2003415b809105da03b434e808f1946132431880590de213942f7409180160cd40068041056e070c35480b70c26187c0618071002204140478ca309921e9404d408f8be2003619a804100e2003412a800b05da00441ac81dd00320ab41068ca303fe135c264808f039a0652047c10b1c9e163472f87610dba385c0538e74801b0104038825505a6184c008820d074e0032038c00b09c603c42958a1505da1dbc06282d304b20542020c33500160044318878105e23bcc36a80e70c3e184c02082af00e2026c1d385ed181101060058ef30c260bc40738781002200341d3857f0016004419a86d5055a0104038c3a302ea0352020c00b1de6184c00883350f020c5c17880e7001a0e9c1568551120e124c16887550c3a187c06e829502ea063c05d8491084a10b427383ab008217d45478ab50c6e2ae2020cac3159a18dc54b400d8c26187c760809a8017002c30c8ef300220104036800d036e0554047405f831e1582006c041001618641768f430ee600443068659036a3bd4006800b0cb23bd430c8ef305da011c008804100da017c038869d0121017e0a4808e801b08240c389a480170104318800b001a01262d88ec6801b01040248631001602ac006836502f202f40ac801103861b0c2e586cd0c3e184c167805f0ac10036020804906ca05e40ac800b001a004418b82f11de617ec30f861305a615840ad85cb069a)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c259850707160fcc27584ed07e230dc1e140ed8f82030a075c25d089e0d92073c5b71165035e4508c5481ab1b2c2c9833d081d033e4ea832f14c100061588000819b24ac19f8862818b0cf419d884c8187030c19e833b10a1030e493833f10c1029e053885e818312cc056c0ad10aa0cec43240ad867e02b205dc9d3067a02ea05ec4b3144d02ee41889d2815b0cf449640a990ea029e19f833d1249027e0898099873e140a04ac00b00ed024624c808b86061e0a03ec30511cd016e006805a80ef0c1400686c080e316c415582890ce21014131406f801a075c67b898480bf0c14472405580aa143202cc567073500d61c68d088063126c29d402d873e0302015c6270d91009604f846c804714842a640198b5602b2007ca5106862992006c025001e003400c84df0c62029441784a08033003c00684350016003c01284df0c6200340528019036e1c74015802d004614743c84023869e0134243802301e214ac06580508057003c00684350016003c0368019004a137c318800d014a01342438775036e1c740d2834f072a035472b815f00560bb406e80d5025e03cc3a1866d095e116a015c1bb036e137c16982e900b1008e1ca84c505e603b200cc025001e137c0068ef30c62186416886ef01ed003600682cf107a00940058177001d0036012800f09be008c00c890b01ba310403b800d001601341a7801d006201b40158044806331042e8834f090e07b40b4402b8a1e140c2ab802b028e00c2011c00f004601b4013800b069e009426f8109006a0bb40a8861f0586184c7da83a7049615440188051883a106201ac025001e008c01a800b069e01b400e80dd01e23bcc0d2802b004e0424022c51d025900d600780230c2615ca018c1070a1e140c08986290a21008e00685d1001601341a78487027500360078025001a008c00c81410ae5008e005834f004a01bc17680f1001e0034779865901a601b40d988110a4e033c1b485270b560e54106820300460e1430885728047008c1f085970b360a4c132402b820e143c1c680ea801b009403782ed01e2039c005800f00620424006801918f2025401a400d8c8603c47798321001603740d288110cb218c41bc838102b600ac048840900e21504793853f0cda3a7c2d3812b001a151469282f6801b0144692800c8063009403782ed01ce3bcc0dd81b3001e011400c8ee31352186c307805e8057121c31a84870056041c2588030808b00940378ef305da002c07881a510220d3c2be810b008a01f467283951cda035425c808a80fb048408d406f804a18744d48019002e003c26f806f00f90256243802b020e143c179863501ea0c0c532407d801e01f428e816e81230bcc045407d85a215f407b406f85d206dc169815100de0252022c00b008901c6198833715c101460aa8b950a762eda01ac34f098a3e8c09640318c9a04d43bf400f804a003c16788110122003c01282cf102200c44758019006a339421e4045803a052201ac00f004a18c4139800f004a0b3c40880310c6201c42e68436801f00940078019001625a2007c07d006a08540058025006a053c007807d01320134243801700460d3c054838706e60ddc0228321158a014456585210aae02ec62b40519cf6155c565404581020e1c07884690e2e0bb402282c3023e3ae405e80a70a16189c02885571372068c5fa40bd9cf639cc1dc8d70815300a411c800b009a0d3c29580c3090e2b1406280cd071a2b2c2ab8e6c8133085404c407d806a002c1a780250c6202a4272807d06ea02f203ec0350152009427280290622002c00780990472013403e857b069e18c42958ac5018a03341c68cd30ddd03361c18b92818b39bc72d838d02bd02a601280350622002c007809900fa15ec2a8834f0c6202a41ba8081017b002437740a797d6170c5f740518a160144053873b063602ee2e18212815301341a7852b06422b140548e6f014e32a42e185a7042614fa053c64f1d4e2fd204cc02919ca029c1f0843680fb002c2bd8551090e140c287804d0b52149c1d483750a5604840838ef11e5d00d6014800f00160d3c012843d19ca01340b880d700fa02641c380c506e60ddc01a813b0176041405e80cc81770d3c73d8e5b02fa05b201ac5030a1e155c01a4099801e10f4012807d01760262082ced515850266005834f005233940b8852b01ae04140ac865115862ad404c84a719010566295802919ca05c406b800b069e058c0ac838d1cda395c0bec5570ace18e45f9416380160d3c05e8e7a81770094295800f087a3394014817100fa002c05d40c18a42152c5fe85308177143c31381070a060e3405d8e831952058c76f407d887a0094060807c819b058c0ac8ee10736069424980cc8183002c1a78375001203020afcb930c022baa03ec0250a5605f42a8843d0052003c672817101ae002c1a7810500fa1944561853f0d123b542ef409995ce2e14605898880fb0264012807d001e10f4672802902e215f4295817d0aa2035c1f6800b06ce0d3c0af8e6f1cae39a40b181590b1609dc20983d50e0a1b1c0bf847d073505fe1ce83550c6219041bf817f041e0ba46b681171ba505fe1788e2903160894123814b1b91057e012800f087a3394295817d005205c406b800b02fe0e341a7810502b2057a0bfc233013105665c68b908133002c1a780250a56) (ReplayFast.packedGroup 6 0x32dc04684ff068e08dc1d7841b0876147414d4083802e3afc102808305d6196432d8029044607940af800904fa0d041a7868b0016082c0e0858b1e6a246c11e85dd00821a920afc2eb040a19641e483470a92341a041c6590cb6009c0148291122217540e8800904163ccc04181d3050a0c5411181e511b1056e255814e81ef15ec10840438b5208bc15a83a10086066416a80f682a7128c0a9404d803e01320acce3f03d635b205ec0bd0931055e24a84ed12b105560d681a913ae00344774151869e002200dc01b01f9027e32d834f00120f240e8809f068d02d60c180b5057d040e08183708237046c1b84105867a13ac082414f91e23c6c6324149893a325a0a3c4ed028101562df8054826b13b409a4145828a3cf20a0c63d05f61e8c4f4413b8c76325a09ac50717da3cf201bc5bf006d04ce2ae80ac824b0b1431e8125088a1c4442185b70e461ca4350868f0a3e22fa098c33b00f1031631e84ed018904be1c681fa818b11042848c050e6a043c22c40a78ad218ec2df80a70ed217840f780c481e70b7c079412b9d76078c38a40e78df21ccc073412182421a542748d42824307bc0f081f31aa1046e04282a08227159c31b40f38aa630042df873d1e8903b628c8126805b16dc01640eb835a00b2049c7670f3e024a073c4af00ed02be2ab80ae81ab12bc650402d8aae00b2066c38b04fe0f9a061c1ad019102961c680a4818313b40f440af8c4e02b62df8c5e812716fc04940a58c4e2262049c28717b101e60d680258c4e009203bc681078d00e63a4879f0125007e005856b002205ec00f84b90dea1f643bf87850f0e1cf434b85c10cfa0bf407989c4804b1e4c3ac80b6803f004400f802507f20ef405489e702ea3ca41ab4025803e006427c8353097204d200fc01102f600442728175015208ac3378039003e279c1a08ea100ee046c012835680ef18d41a9897d0b862a4a01cc4f90cde00e43ec87850d1213ba01cc2fd13a1007e2d78614802700a43ce40118ad6004403b835d002312e4005801300221384317803904420482008c0a50022003408940118022007c060801f00261f643c3867d001a18d40958c771b6e0594218850d01d60f2c795401f8fb21e14008800d0026007c07685b309f202bc1a9401f886a004a008c0d50cde035400f80130b5600343ec877f0efa1acc74f801103fa033405680c30886039c30e8130802316ac158822f198201e400881b9088e0b5c1ee834111920eb2095c6270265046e2d589e706820d2c1a48ea10b6e10c429483230759035600f8013001a046c08980ec803f191400f84d7001a00e631a80391e55007e0068013003e044c06a401f89ba055c2d586590cd21de430385fb003e0c8c60c40d58fb21dfc06a8820818b079443540c1801a03042548a11018a04ac19e843f10f5031631a80c5025e24fc67589448183003431a80130c4e1f640998f2b0f0a16cc06080af13a60cf444041358fb21df474f86351796223c1224133801a18d43ec8f2b0efe031442d8997123d04ae00985b30c6a189c0fe853f095202bc095412f8c6a1624095cab919d62a5208dc6590b66137463c86690c16181c07b40e79302039c3b540cd819a0cf4066833b10a503de3c58423089d00e6186803881831bac4ea401381820034009800b01ed0416276889a81ef0c0453240c185fa004c4e2403d858a2982009c635002606941c584b90079022e1e4821d08d5004e009808b0026191405ec00d0bed029e29086990d3e1b4c60040258b5202d414480248027004c04ac095015100e64e0833310b500ce0d680b68027004c0068240802700cc32582fd0182029c01984b7001a00e45028a39017a0f2c00989d301eb148c2dd88d4817b003431285410d0e197c3b380bd0df601fc1dd89d281830bf401c8033001a030425b800d007218942a0865f140a21ec4968089017b28141c583f4814f00e407a8033001a00e406082fd001a00e405e80a7140902f601980390c6a003431289e70682225405e40a7807200341008a348067157c1878033067a21d401c830f00660cf443d87d90f0e19f43c285c10efe1a5c39e80f280671f643c286890efe0c3c0068625020a03dc0538a0b00661bec00989d281ef1f643c3867d0efe0c3c006803902360ac407b8cc10a1a0f2a08dc7d90f0e19f43c285c10efe1a5c39e800d01e602b2082c03901ea0c3c006811a81eb04141d040939e7a11cc6384039801600e4049856509f1029600580a88073002c0548093001a04ac052824109f200e417e81130c92274c385873d0fee0e1c2e5812e80730ac42d683bb036200e40c640a582560034049877909f2029407a82fd06823a5c4e940a5814a0902095c4b9025504be17e84a5139104ae006812183fa046e17e852c82270bf425889c6814b0bf442d84f9138a274415989c68127024c2af80a481270ad41c9803906fa0bc404980a9002a0632052c095014a02a2076c7d901da1dfa054c3050d7502960068241097200343ec877f0e7a03b431784db014a02a40fe40ed81da07f2085c4690c1208d41f540118a4e0042083c567048502ee31e8278815302ec1f980a88067217c3e689d8802708bc3298013002e00cc30e81330fc900ce019842307c504166db8eed064503d631780f4800b16b4117800481ef1cf41f989d281eb19642d68be681e7)) (q (ReplayFast.packedGroup 6 0x3c8a044c49f0c4e09c4791408381060234008801705ea0bfc0448271104202dc0cb89c8816f0bd417f8083011a00443138017011209c44f2849319010226313800d118a0cdc32b8493074e0ff4320808880230044537800d05fe239a00bc083000602dc01f82f505fe005c04440c791da00344ea403f811a00fc04140b7811a020c001849f016e0e9c30680c7018a267c53384e30309031e24f88a509da18f464b80c186b6208205bc08d0c4e02dc17a8a7514e203cc44640b7818e030400684ed093e189c4e189d5016e2742063c2ff14ea029c53840c189da127c31388db11d223b405bc13b06b62232047ca6705fe237a046c00b0006020c04786270cae124c1d38641011a274455082f909da23a4063894906760ff2046c0030106023c1d38641011a272406085210c4e155c09980b7154a06b4108894081830cec079894104222a92046c4ed0006020c04786270cae124c1d3860d011a155c1cf80cd0282030406882110146035c46788dd1e421a8c42340d785f2069c4e982cd1c61023627680030106023c313865709260e9c3208557073e03340a080c101a21b940818e8f059a023454240d1959a27545438f2101b6220a063c65709260e9c31980ab8c061de2047c65709260e9c320862d153e13b400589cf0c56023c5488f2110fa138c1fe832f0676296c4a3827304ea049c5558a8115861fb45604083805e020c00f807d012d020e04180a913ae2b2c31d8ac50c4e00bc055894f04220ac456885bf01e6035a055c08313ae2b14565852102aa0cec04ec557016d020e5628acb0a4200bc001800d00de23bc053855915a208444a78155016e0cfc198813d14c60b3c41e8083018d025e00f8240811f12ac2768f1d1a0902264e4800d11c100fe0018a69002f09347984011939e0bd4537400380060e94008880f00060e940688011013a025c7da8fa31d7231cc00b803f07a22a6404484dd0156102c2178f95011e314c1c68ac481571984332808e8113000c1d280d1002200bc7d18c73153202747da811b07a23ae401f813d15120e240448ddb129e084406c409780060e940688011005e02a404e81110156025a088c003074a03440178111015102ae3bc82b10155044636f8179085e1652055c21904360a342e9408f89ba023c05584af159e2b440898ac4812f253c09e80971512022408d811118e6082408a811d030e3442088c11b18e612ec10481871a2a04446d8411b87a21ab2008c01101a3000c1d2800b005d004617e809d0022273a001c09d01a2003400180110481000e068800d013a000c09e89d701be046c07c82f3154e2b2c262839f121e377208dc09d000604f4068800d13ae037c5538acb09b6046c1cf814d1bbe155c562414d80062b2c553839f0946027426d80d1001a046c413851d1c0204447d18d7e81a3000c06880a981521c2447740d18016034209ec88505fa0c1442d800d108d000e068809d02ce002c07c800310fe21e443b885b073e038c4878ddf0aae21f2001c09d02ce034400580f90cae124c087813d0006053419e8163154a2a2c02c8a9e82c70344005809d02ce03e40878657027a000c0a6833d0926058c5648a9300b22afa0b1c0d1001602740b380f9021e195c09e800309260e7c4878ddf0aba2a5c631870f0e3213d4558414d93a227244ea839f0aba16fc6ef8c271bc904f60b380d10016043c04e80f90cae124c09e89d11392233c2b1839f00c6377c0818d28827b0be409e88e08197231417c891e8007084404e800b01f21b9421a8fb50206000c49e8941127e25241c4839f01963752087c0e101be271a001c4350006022453d8a83073e377c2ab8a8081a30274017865702ce0e9c2498633021e00340a682ff14d2299c4398a7101a204fa0a6c8e1108e04f6474811f91be04fc1cf870f0e320f04471410f821e0bd442d89d1138e27241cf813f0e1e1c6405a88ac821f270c5348a6714e23414068c39f0e1e1c641e08a6a816b272427889ca813b05ec1b4802e8123043c691402f805e17da046c90d0f2215ec372861101a23ae47d1809c80fb003403e4015823e023400a85e3027900567cd829b002a09a405a809113c23edc32b40b5829a02440b182c1016a034c12d816e82c7195c2f686e8823f02343c48317107a011c08f823104a5047e41e811f1f36063c6b481111be904f67cd818f0259047e0468721023e20f406e82cf02c6079446d835f06c233643b8813d108d058e41e8317008e023400a8e4106be005446d8ebf04d104a644185bf10fd02361a7808d107a006e167801a811b01ac00a874b050609a423d4015802a0a343a5401599ee33e400a819b02c61714462812903ae39dc116808d12463ce20b1c0150bc6075c0cd8afc802b33e400a81f703e633dc712401582c6075c00a8ebe82c735a40f78cf71a9500ee01d8eee82bf2f6444785e0811b16fc2dd891480eb0a5c0d4856900e9000607b87790ba20002041c00d107a3e6c1b181f880f718ac1df406584de045c1fb402f801a0242014c4a31e49009e00a89668013005c014865b0cb23afc0328027001232dc1a7868b0016004c0e040278cb2005c0138029079213fc1a38237076201ec0e485f10bce0754175802f03a1019600b8ebf0cb600a4041866b0996074400483650446178c0f781d9131e10ac0324083802e3afc01380290106) (ReplayFast.packedGroup 6 0x18cc48383590a42004c018894d067604340d68cad03e21d243a2868d05ce0b1c01d8551195a1d1434181ad06762a9429081dd01c203ac311854f0b92072c35a85470ebe1b441148251049e02fc1534031920e00a40098aa5000a14841c3801f0cae154478a86330c1e012c01881a501c214cc39d87450b461a3431181f503222b342db879514c1012e014801300770be4476401385b23c54319860d0cae241c2bd8c8b00ce01246db82b50b62027405581210096004c01d40ab8af6238405c88e480cf241c32b857b19160014290838705b2154478a860d0c5a028c04485330e763a7c01c806702420d9447083411eb617ac76388e480cf17c432b40319e2a183401880fb0b66101c3f1403185623c5430883950dda06347d1813908d2109c2c8402980620e1c0028067120e001454f80291555022e43c80d510f5014e2df804f09aa1cec39e8e9f0ece057a027ca9f01aa2ad2018c04f1e2a007c00280d500a600c203ccc550d0e1d6a018c611156a05ec07f887d15220cf40184053800a0e7c2df85db1e2a18cc32b804101d607a42bf834109e21de44a1404f8bb6001432b89070afe2a7c02083410ef200960618940800b241c78a860f0c66195c2a8801f009e014c012879100f200140458bb1136e13b424e80aa8117241c78a860f0c66195c2a8804f00a600943c8801f00f20014315808b04922a82045c6570f223c5402785510c66183c483832f01161de41a08727039e16dc0568baf0f2a2bb2056c49d017500163158b9f13562f7c3bc8341015a0cbc52c8727069200145ee40ad90da2ee203cc33b015a01e45ea40ad867618ac09880ac804b013c00f8657004a15440988abe804b009447440b989da36dc1a08148804b014c02782d9003e195c2a88f150c66183c309890710062a8455f8ab7129213b40d5802514ba010c5638c6d0e4a1cec5648e9f179236da012c32f0049010e02184230f2a1b843c540ad974e05745e0408b80a6013c19e833b0ce6215c06d843c80a7014c78a861109b605ec02782d9021603fc30684010e990126316804880d3195c2bd806a80a72a4c027890702f621fc315833d0a8219b46828aa0809f002c4e84039853e33e41b2401f920e01a4079804f00a6007c0728879110600e407b887a807301a402980f3003e0394441890710f204a40278f150c260374176808b0c6600e443a810101d6213200fc053003e03cc06f887680a7013c00f8069120e05ec0298a8b152e0354547405381c603ca027c01f01e6038c549401f81e618ac06e8f150c22241c09c824b003e2a8443f8ab7155a0cf40ae401f9e2a184406e84690cce1bdc1258403027203cc03486330c1e195c483801f070e18ac0568aa511062a1c0398ab1067a11147588acd009e049405c8a61000a25341718052815b15442df862b015a041478140f380d23c5430980dd05da195c2a886330c22241c4e889d50b7e03cc12584151e0503ce78a861301ba0bb403489d5138e3c5430982ed13a2241c4e48107139d01a678a861301ba0bb43198657120e15ec07989c913a2233c4e7839f00d2040c4e340698cae15ec78a8611120e01a2079c6570af6037478a8611120e03cc034c6f708061afc645806881e73c5430680e302221a8c079411181c62a445498907151629e40548a8f02f603ce07988768207125c1c6812a81ef16fc0ab40f58d46273c05489c481e73c5430980dd05da043a045c9cf01ca21f203ec08b00fa025a070cac9073e2a9206bc297127501fe476804d85fe29d2016c02d03ca07ac697402d9a5a07dc6f7402b83ca058200fca7f156a007c1c5802b1576019c55b401f9186004417c88e480232adc00880c91575004600f8abd156e24342bd860f0c66190454e80110b5e00b4415401180220edc21b402b85b20cac0d580f711c900460268abd15720b64313802b065e01fc19581ab11ca03dc55b8abb0c76154c008407f80560cbc06b402b809a2af43168ab90a4629fc52c80d915520f3407a8abb071600ac3d58c21067601fc39d89450b4a20bc15a8c61043a25fa06cc04d157a2ae416c832b0356239407b8779156e2aec1a0863b0aa61c9a06bcab90a4629fc1c5802a81ab127409a40d180da1474487876309f900ce2908032819b159c1c589828083159c02040c5896a12bc5474029888a13c40a28028816f03840ad40018cb20002054c5570199022e32280a880c3157474a40358ade00d202cc059151d014e029808b00c102c6547838d01a9020e48280831385017e02f894e8153007c0174057870e015a053c5670b7e12345dd85de80af159c0584039871e14842a984d500ae1cf401c40978c8a025c017409d83363cdc130408d9a4e11dc68b4089834e233c46281ad11cd020e17f847a80bf0554562403f8c7a11041704017805e005c01f405b805e00fe00580a8802f00344eb40118d0e1c2a001c003002200fc55e8017118629b44e682ff001a239201fc2fd007e017a00bc00300220e9c309801700b6251419d833f0662273443d8a59001a23d4176806f11ca31a40fc814306c60c9202dcab704222aec55a80a70192239416f803f801a273200bc3a70c66000c0088ab7002e084455d8ab50b7e189c0538c550166239200bc00300222adc0058ab50656148404e4011811a00443138017010600fc24f84ed018a299c044805b040e))) (q (q (ReplayFast.packedGroup 6 0xf1c39981170e7a043403d85370fee252452e81a511822b1a00cc7c7071a039a009c0010022008c17a8a71000a000c2a8806d09822a4c009857b15422b2455f80e908222b1c0d680ed1291004e01380010022008c17a8a71000600142608a9301c601b4315855111c2318c473871308220b7c3c940118002008c17e8aca8003008c17a8029002600640088000802700a4011801f05ea008428e8012803f007c01180030aa200b45478ab50a420e340fd80b0805b031419e80258c563202008c02305ea00a4008801900da007c01380210026124c012811f11c1009617a80210026124c00c806d067a037c001857b004a2a7c29d8a90804b000c2a88521004a2a9454b812f027d009619e8025014a2a2a012c33d0c5618fc0164021803201b4001890514d2299c2bd8a75020e29ba00cc06d0006130426d80211e2a241453486110af60fac53a805714dd0046011801f067a18ac008887111850046011801f01be00a40018027005e067c00888e511c218ec06a88ed0076239a008c19f0006196c2a8857b006e00643628031004a03640084025804a00ca017c0290006008c0098493003e0cf4315802f0af600d455d8059156900d60998a97016e2ac2017c01f004e239446f80b711c5007e0118029003e00bc01a80270106211c00988e50072130c470827501aa23b201cc0270106008c0098493033e237c071814f11c500d631680030af600d401b827310fa21ec44181290116383c0cf8876806f004c24980030af6154401b819f0072013c5614039807200f40538a7a807b0e2c029403995762a940548a86806f000c2a8803715862a5c543852100c900de0018551006e015455a40378c56000c2a8863b0b7e032416f8078806b000c2bd82f514ea18ec3238036805f007c014862d00460bd4001806d005e15ec01a887314ea29bc53480ef094629941c583e70caa018201ac003005200bc2bd806d0046004c260817b10fa220c43c810710ed00be0138034803f00a40118027005e007c01ac08302f6211a00fc0030af601b417a862b0072148401a8a75003e00f455284c1152e038c1c6803e807329bc0bd887c806b16fc31d806d00820d0401a80a714d100d6036877902f621340758878805f00a401182f50003000c017857b000229b455d8ab500220104059832a8003000c014802f0af6008c17a84b50002293c53a8a6f065e02ba000c0030af6154400086db0c5604cc019c94d00662b0a012c0d5004a013a000c0030af618b43bc80010682234c02e850d0e623a7c5ec8a871586033c100402f8052008c0018551004e020c4728013092600bc4738033019636dc1a084f3027500be0118083004e18ec46c832f0c56000c2a888ed005b16fc03c4029800615f4014802f13ce016a014c023005e000c2be802902f604f406f82fd158a1484407802d06920d2c1eb402d805e000c2a885fb14c605ec5628323086a010c02f81f08053008c17e8abd096a016c001857d005e279c1a0813b09d62aca011c027119e000c2a8802d004e233c001855106b200a4322857b018e27444e780410c7616fc0648341064e0d9401182950d3e1da42f2402d805e270c2bd80c713a2273c02080c1012500a604b8016804f077403582f903ba020c013817b00b6008424980030aa2018c01484c309c600d401689c5139e09bc1c58523010e274c09380ca805b0774041802702f6016c31682f904e6270401689ce806b13ec05a82a2805b0be40ee805b01b6274c31686a300ba275403a80ca8053018c17c81dd0106016c0108493097a271c01a89ce804f009c00182f900b6020c010806300d23bb421d805b0106008401382f90006018c0348eed005a12f4014877b0246019c68e82b503ca347a016c06305f2020c05089c9009610ec15a803913a20dbc016839f012101a642d8551092612fc2608513014227244e38029027e023438a85c1038e0f12033c05b0106008428e8063004e016c04180211dda012c25e80291a3a07840518d1a8097018c17c89c913a20224051839f06de3522013c00300b6020c010802701f21304025877b037e3e4c09085f104a9012e07c846100b61304042877b1dda012c4cf80fb0879012e7aa867a8093196c0a840438b620ad43384033867600ca014c10f10ee038c42d4021920e004c00589c90cae00a4005857b0026233c32b8029001615ec0098f150c1a00844e6804900d2028c0d381528043195c014800b002615ec00285511e2a183c309860d139e03d442d802102d6247c2e387328043002c0108043028e274a014c00b0026273c00f8013000a241c05389c8803f002c4ea80138096004c78a8611003e03fc0c9401f8052012c48380670052012c00982d9003e01c40bd80f900e62b0a038c0290096007c483807080e7375c1c68a9680e30b6403984fb1bc219741b880e11d11019e552849b152d012e17c804b0cae007c78a8633120e00ec32b857b120e007c0098f150c22019c16c860d02f603fc02480f9014602246e84067895e128c25a88fd01fe2402025c6570af60be447340439b6e267c021816500e20d5a01dc57b0aa202ac09888c480632a7c55a81471581004e32b80310026241c172857b000a3c54306803b009236dc4cf808111a500ee54f82d9073e028c04484a31c5900c600980291585004e1c38029000a007c32b85511e2a) (ReplayFast.packedGroup 4 0xe005800500da00840ee80170982023c03780070012000c2bb8395003e018c6a381e11aa9000e03780090242002c002806d0042001c00181dd058217b406982b88013004c002806f03ba005c260800b00da00840038799001e023c249834f0c7a13c400c8435003e056404c8976800f07740248009002613c4003400f8016005c011804d034a01bc0ee80050982023c1a787990aee007c0ac802b0a1e033400740238016001403686310b62027c28b401f871217e200cc00b009a077416080d1053a035a00bc00b000a01b401081dd1e2a184400b8cf30946005200bc0051e2a184c005806d004207740478497002a0bb2002c005002e004c00c84eb003e067c27d802105fe0774538839f00c601ac4878d80803f004c002801903ba007c03f80030aa20004047845105fe29bc5328ce1016e29cc43986590b41008617f8a68802f077417c8095002d007e2ed81dd0afe000a00cc2ff14d9004e00282ff14d5004600580bc800b002c000c001004e23a400880230002004c001862b0aa215ec5648abf156e0064549819f1542001452e832f049100160018011000215442bd8ac9157e004c55b80191526008c17a8a71000a124c00f838b150613843168221131619dc012401f8006154400f86f90d361cf429b82df0e71007e001855100ee)) (q (ReplayFast.packedGroup 3 0x209c00e8044801331a402840058212209c16982ee8007002c18b800d00120044006800b003a005418b834f00da007c00d8ef301a6137c30f861305a20e9c001814b00460014185857e800b0d3c0068021000a1d942f682c0804700340b9857e80430034462401f85de0b4c08480508037026c0b780108033005c005800d0011005e41e800b0035005632d80031ea2178c0e84013833e004603e80110001001600281a0801f000c47240098006178a003c001001a000c47140058c620002001c00103ba016c0038003107a0b3c005800500da00840ee84a3002a13043b88317107a011c167800b0bb203f2003c1dd00d5) (q (ReplayFast.packedGroup 2 0x2c00780050026023c255800901ba053c0034009803a002c00b834f00320bb402882d3026d001600880150032003441380090009005600686cf0032000c005812d00a2061407884c28023002c00840038032002c0018011802e0d3a004c0a10011000e008800300da003400a82ed0232002200ac01100da) (ReplayFast.packedGroup 0 0x800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28993 : (runProg 6 (evenMask 217) (s28993,get4 s28993 0) p28993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h27 h28 h36 h46 h54 h63 h64 h76 h80 h91 h94 h100 h104 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28993 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4350 u27 27) u91 91) u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z999,Z5364,Z999,Z999⟩,⟨(R u104 Z1962 104),Z5918,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7274,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z259,(R (R Z4962 u27 27) u91 91),Z259,Z259⟩,⟨(R u71 Z1161 71),(R (R (R Z5458 u27 27) u91 91) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z6264,Z2224,Z2224⟩,⟨Z3322,Z7813,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z500 12),Z5158,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u28 Z1412 28),(R Z5577 u115 115),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2452 u127 127),Z6672,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3663⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z5266,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨(R u65 Z1703 65),Z5772,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6866,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4603 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z5386,Z1038,Z1038⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6016,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2964 121),Z7510,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5029 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1204,(R (R (R Z5476 u27 27) u91 91) u115 115),Z1204,Z1204⟩,⟨(R u36 Z2250 36),Z6416,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3427⟩,⟨⟨Z602,Z5194,Z602,Z602⟩,⟨Z1484,(R Z5611 u114 114),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R (R Z5286 u109 109) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5798,Z1791,Z1791⟩,⟨Z2767,Z6892,Z2767,Z2767⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4700 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,(R Z5405 u114 114),Z1078,Z1078⟩,⟨(R u57 Z2086 57),Z6092,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z7601,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5052,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u72 72),(R (R (R Z5495 u27 27) u91 91) u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2280,Z6488,Z2280,Z2280⟩,Z3519⟩,⟨⟨(R Z677 u46 46),(R (R Z5213 u27 27) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨Z2626,Z6775,Z2626,Z2626⟩,Z3780⟩,⟨⟨(R Z912 u114 114),(R (R Z5313 u27 27) u91 91),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1838 36),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2833 63),Z6980,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4942,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1124 u94 94),(R (R Z5428 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z6184,Z2175,Z2175⟩,⟨(R u126 Z3197 126),Z7701,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5093 u27 27) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1300 28),Z5519,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2391 126),Z6600,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5232,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u28 Z1617 28),Z5736,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2675,Z6821,Z2675,Z2675⟩,Z3823⟩,⟨⟨(R u28 Z972 28),(R Z5334 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1909,Z5847,Z1909,Z1909⟩,⟨(R (R Z2900 u54 54) u64 64),Z7167,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4358 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1006,Z5369,Z1006,Z1006⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7287,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,(R Z4973 u114 114),Z267,Z267⟩,⟨(R u71 Z1169 71),(R (R Z5462 u27 27) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2237,Z6284,Z2237,Z2237⟩,⟨Z3335,Z7827,Z3335,Z3335⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5168 u109 109),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6706,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3672⟩,⟨⟨(R u1 Z814 1),(R Z5271 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1723 36),(R Z5777 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2731,Z6872,Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4632 u109 109) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5391 u109 109) u114 114),Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z6029,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7531,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5034 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1209,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1209,Z1209⟩,⟨Z2254,Z6436,Z2254,Z2254⟩,Z3446⟩,⟨⟨Z620,Z5199,Z620,Z620⟩,⟨(R Z1498 u94 94),Z5615,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2551 121),Z6746,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩,⟨⟨Z877,(R Z5290 u109 109),Z877,Z877⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5803 u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 Z2800 126),Z6897,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4917,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1087,Z5412,Z1087,Z1087⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u28 Z3081 28),Z7614,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z404 1),Z5063,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5500 u27 27) u91 91) u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6508,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3531⟩,⟨⟨Z685,(R (R (R Z5217 u27 27) u91 91) u115 115),Z685,Z685⟩,⟨Z1581,(R Z5641 u114 114),Z1581,Z1581⟩,⟨Z2632,Z6799,Z2632,Z2632⟩,Z3786⟩,⟨⟨(R Z916 u114 114),(R (R Z5318 u27 27) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1871,(R (R Z5828 u109 109) u115 115),Z1871,Z1871⟩,⟨(R u63 Z2843 63),Z7001,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4197⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4947 u115 115),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1129,(R (R Z5434 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2185,Z6204,Z2185,Z2185⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7770,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z473,(R (R (R Z5097 u27 27) u91 91) u115 115),Z473,Z473⟩,⟨Z1322,Z5547,Z1322,Z1322⟩,⟨Z2402,Z6620,Z2402,Z2402⟩,Z3609⟩,⟨⟨(R u71 Z742 71),Z5240,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5753 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z6835,Z2679,Z2679⟩,Z3828⟩,⟨⟨Z977,Z5338,Z977,Z977⟩,⟨(R Z1922 u109 109),(R (R Z5854 u114 114) u115 115),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u104 Z2914 104),Z7181,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4318 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4390 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1015,Z5375,Z1015,Z1015⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7363,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u72 72),Z5014,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1175 71),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2241,Z6356,Z2241,Z2241⟩,⟨Z3373,Z7842,Z3373,Z3373⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5180 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1455,(R Z5600 u109 109),Z1455,Z1455⟩,⟨(R u104 Z2485 104),Z6714,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3708⟩,⟨⟨(R u1 Z830 1),Z5275,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1743,Z5783,Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),Z6881,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4658,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z5395 u109 109),Z1067,Z1067⟩,⟨(R u104 Z2059 104),Z6040,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7564,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z5040,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1219,(R (R (R Z5485 u27 27) u91 91) u109 109),Z1219,Z1219⟩,⟨(R u12 Z2258 12),Z6452,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3488⟩,⟨⟨Z628,(R Z5203 u115 115),Z628,Z628⟩,⟨(R u62 Z1509 62),Z5621,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2582 u54 54),Z6755,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3758⟩,⟨⟨Z891,(R Z5299 u114 114),Z891,Z891⟩,⟨(R u36 Z1821 36),(R Z5808 u115 115),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 Z2813 126),Z6913,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u54 54),(R (R Z5420 u27 27) u91 91),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R (R Z3119 u92 92) u128 128),Z7634,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z5077,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5506 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6532,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R Z703 u94 94),Z5222,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5648,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2666,Z6807,Z2666,Z2666⟩,Z3801⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5322 u27 27) u91 91) u115 115),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1888,(R Z5833 u109 109),Z1888,Z1888⟩,⟨(R (R Z2872 u115 115) u127 127),Z7091,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4952 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5438 u27 27) u91 91) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R u63 Z3231 63),Z7779,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z485,(R Z5110 u115 115),Z485,Z485⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5561 u109 109) u115 115),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2413 63),Z6640,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),Z5244,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),Z5758,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u36 Z2683 36),Z6855,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3833⟩,⟨⟨Z982,(R Z5344 u109 109),Z982,Z982⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5860 u114 114),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u104 Z2923 104),Z7223,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4332 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4536 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1021 u92 92),Z5379,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z7490,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨Z1197,(R (R Z5471 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2245,Z6392,Z2245,Z2245⟩,Z3386⟩,⟨⟨(R u12 Z561 12),(R Z5185 u115 115),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1469 u61 61),Z5606,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u80 Z2493 80),Z6732,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3716⟩,⟨⟨(R u65 Z847 65),Z5281,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5791 u109 109) u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2749,Z6887,Z2749,Z2749⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4686 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,Z5400,Z1074,Z1074⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z6060,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5045 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u72 72),(R (R Z5490 u27 27) u91 91),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6468,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3503⟩,⟨⟨Z652,(R (R Z5208 u27 27) u91 91),Z652,Z652⟩,⟨(R u62 Z1516 62),(R Z5628 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2619,Z6761,Z2619,Z2619⟩,Z3763⟩,⟨⟨Z902,(R Z5305 u115 115),Z902,Z902⟩,⟨(R u36 Z1828 36),(R (R Z5818 u109 109) u115 115),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2826,Z6955,Z2826,Z2826⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4933,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5424 u27 27) u91 91),Z1114,Z1114⟩,⟨(R Z2161 u46 46),Z6160,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7656,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5088 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5515 u114 114),Z1288,Z1288⟩,⟨(R Z2321 u61 61),Z6585,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3568⟩,⟨⟨(R u7 Z720 7),(R Z5227 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5717 u109 109),Z1606,Z1606⟩,⟨Z2670,Z6812,Z2670,Z2670⟩,Z3808⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z5329,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1897,(R Z5840 u114 114),Z1897,Z1897⟩,⟨(R (R Z2877 u115 115) u127 127),Z7149,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R (R Z4256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4957 u27 27) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5454 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z6245,Z2210,Z2210⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7795,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),Z5138,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5572 u114 114) u115 115),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2434,Z6660,Z2434,Z2434⟩,Z3653⟩,⟨⟨(R u80 Z794 80),(R Z5260 u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1695 65),(R Z5764 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2688,Z6861,Z2688,Z2688⟩,Z3840⟩,⟨⟨(R u28 Z988 28),Z5348,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z1952 104),Z5869,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2940 57),Z7264,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4342 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4352 u27 27) u91 91) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1000,(R Z5365 u109 109),Z1000,Z1000⟩,⟨(R u104 Z1963 104),Z5926,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2949 121),Z7275,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z261,(R (R Z4963 u27 27) u91 91),Z261,Z261⟩,⟨(R u71 Z1163 71),(R (R (R Z5459 u27 27) u91 91) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z3323,Z7817,Z3323,Z3323⟩⟩,⟨⟨(R Z519 u27 27),Z5163,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5578 u115 115),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6692,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3665⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z5268,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5774 u114 114) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6867,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4606,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z5387,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2965,Z7513,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5030 u109 109) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R (R Z5477 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6420,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3428⟩,⟨⟨Z606,Z5195,Z606,Z606⟩,⟨(R Z1495 u94 94),(R Z5612 u115 115),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),Z6741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨(R u65 Z856 65),(R (R Z5287 u109 109) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,Z5799,Z1802,Z1802⟩,⟨Z2769,Z6893,Z2769,Z2769⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4702 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5406 u114 114),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3069 u91 91) u115 115) u127 127),Z7602,(R (R (R Z3069 u91 91) u115 115) u127 127),(R (R (R Z3069 u91 91) u115 115) u127 127)⟩⟩,⟨⟨Z387,Z5054,Z387,Z387⟩,⟨Z1235,(R (R (R Z5496 u27 27) u91 91) u114 114),Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u100 100),Z6492,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3521⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1557 63),Z5635,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2629,Z6793,Z2629,Z2629⟩,Z3782⟩,⟨⟨(R Z913 u114 114),(R (R Z5314 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1839 36) u40 40),(R (R Z5824 u109 109) u114 114),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u63 Z2836 63),Z6983,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4182⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4944 u109 109),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1126 u94 94),(R (R Z5429 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z6188,Z2177,Z2177⟩,⟨(R u126 Z3198 126),Z7705,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 Z1302 28),Z5532,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2393 126),Z6604,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5236,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1640 80),(R Z5741 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u36 Z2676 36),Z6827,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3825⟩,⟨⟨Z973,(R Z5335 u115 115),Z973,Z973⟩,⟨(R Z1919 u109 109),Z5848,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7171,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4360 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1008,Z5370,Z1008,Z1008⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z7288,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,Z4975,Z268,Z268⟩,⟨(R u71 Z1171 71),(R (R Z5464 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,Z6288,Z2238,Z2238⟩,⟨Z3337,Z7828,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5170 u109 109),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1449,Z5584,Z1449,Z1449⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z6708,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R Z5272 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1724 36),(R Z5779 u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2735,Z6878,Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4633 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R (R Z5392 u109 109) u115 115),Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z6030,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7535,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5036 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),Z1212,Z1212⟩,⟨(R u12 Z2255 12),Z6440,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3447⟩,⟨⟨Z621,(R Z5200 u109 109),Z621,Z621⟩,⟨Z1499,(R Z5617 u109 109),Z1499,Z1499⟩,⟨Z2563,Z6748,Z2563,Z2563⟩,Z3752⟩,⟨⟨Z879,(R Z5293 u115 115),Z879,Z879⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5804 u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 Z2806 126),Z6898,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4921,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5413,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u28 Z3091 28),Z7621,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5068 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1253 57),(R (R (R Z5501 u27 27) u91 91) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2306,Z6512,Z2306,Z2306⟩,Z3534⟩,⟨⟨(R u80 Z689 80),(R (R Z5218 u27 27) u91 91),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1582,(R Z5643 u115 115),Z1582,Z1582⟩,⟨Z2634,Z6802,Z2634,Z2634⟩,Z3787⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5319 u27 27) u91 91) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1876,(R (R Z5829 u109 109) u115 115),Z1876,Z1876⟩,⟨Z2848,Z7037,Z2848,Z2848⟩,Z4201⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4948,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R Z5435 u27 27) u91 91) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6208,Z2186,Z2186⟩,⟨(R u63 Z3228 63),Z7772,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z476,(R (R Z5098 u27 27) u91 91),Z476,Z476⟩,⟨(R (R Z1336 u92 92) u94 94),Z5549,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2404 63),Z6624,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R Z5241 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2680 36),Z6837,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3829⟩,⟨⟨(R u28 Z978 28),Z5341,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1923 u109 109),(R (R Z5855 u114 114) u115 115),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u104 Z2916 104),Z7184,(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R Z4320 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4392 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1017 u92 92),(R Z5376 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7380,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u72 72),(R Z5015 u114 114),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1177,(R (R (R Z5468 u27 27) u91 91) u115 115),Z1177,Z1177⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨Z3382,Z7849,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z555 12),(R Z5181 u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1459,Z5601,Z1459,Z1459⟩,⟨(R u80 Z2487 80),Z6718,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R Z5277 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5784,Z1756,Z1756⟩,⟨(R (R Z2743 u54 54) u61 61),Z6883,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4674 u114 114) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R Z5397 u114 114),Z1070,Z1070⟩,⟨(R u104 Z2064 104),Z6048,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3018,Z7565,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5042 u114 114) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1221,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1221,Z1221⟩,⟨(R u36 Z2259 36),Z6457,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3498⟩,⟨⟨(R Z647 u109 109),Z5204,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u62 Z1510 62),Z5623,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2584,Z6757,Z2584,Z2584⟩,Z3759⟩,⟨⟨Z892,(R Z5301 u114 114),Z892,Z892⟩,⟨(R u36 Z1822 36),(R Z5809 u115 115),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2818 126),Z6920,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4132 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4929 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z5421 u27 27) u91 91),Z1103,Z1103⟩,⟨(R Z2157 u46 46),Z6138,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7639,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z5078,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5510,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6572,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3563⟩,⟨⟨Z705,Z5224,Z705,Z705⟩,⟨(R Z1603 u127 127),Z5650,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2667,Z6809,Z2667,Z2667⟩,Z3803⟩,⟨⟨(R Z964 u91 91),(R (R Z5323 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1893,(R Z5835 u109 109),Z1893,Z1893⟩,⟨(R (R Z2873 u115 115) u127 127),Z7137,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4953 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5439 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z6232,Z2194,Z2194⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7781,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z486,Z5111,Z486,Z486⟩,⟨(R u28 Z1405 28),(R Z5562 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 Z2417 63),Z6644,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3645⟩,⟨⟨(R u71 Z751 71),Z5245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z6856,Z2684,Z2684⟩,Z3835⟩,⟨⟨(R u28 Z984 28),Z5345,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5863 u115 115),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2926 u128 128),Z7241,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4334 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4570 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1022 u92 92),Z5380,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6000,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2961 121),Z7499,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5021 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1198,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1198,Z1198⟩,⟨(R u12 Z2246 12),Z6400,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3388⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5187,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1470 u61 61),Z5608,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u104 (R u80 Z2495 80) 104),Z6734,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z3719⟩,⟨⟨(R u65 Z849 65),Z5282,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5792 u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2755,Z6888,Z2755,Z2755⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4688 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,Z5401,Z1075,Z1075⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6068,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7585,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5047 u115 115),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1231 u72 72),(R (R Z5491 u27 27) u91 91),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z2269,Z6472,Z2269,Z2269⟩,Z3505⟩,⟨⟨Z658,(R (R Z5209 u27 27) u91 91),Z658,Z658⟩,⟨(R u62 Z1518 62),(R Z5629 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩,Z3775⟩,⟨⟨Z904,Z5307,Z904,Z904⟩,⟨(R u36 Z1832 36),(R Z5819 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2827 63),Z6957,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4937 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1115,Z1115⟩,⟨(R Z2162 u46 46),Z6168,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7659,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5089 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1289 28),(R Z5516 u115 115),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u126 Z2386 126),Z6588,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩,⟨⟨(R u7 Z722 7),(R Z5229 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1607 28),(R Z5719 u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2671,Z6814,Z2671,Z2671⟩,Z3818⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z5330,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1898,(R Z5841 u114 114),Z1898,Z1898⟩,⟨Z2878,Z7150,Z2878,Z2878⟩,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4959 u27 27) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5455 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6248,Z2212,Z2212⟩,⟨Z3318,Z7796,Z3318,Z3318⟩⟩,⟨⟨(R Z490 u76 76),(R Z5142 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1409 28),(R Z5573 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6661,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3654⟩,⟨⟨(R u80 Z800 80),Z5261,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1698 65),(R Z5766 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2710,Z6862,Z2710,Z2710⟩,Z3854⟩,⟨⟨Z989,Z5349,Z989,Z989⟩,⟨(R u104 Z1954 104),Z5890,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4344 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4354 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1002,Z5366,Z1002,Z1002⟩,⟨(R u104 Z1965 104),Z5942,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2950 121),Z7276,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z263,(R (R Z4964 u27 27) u91 91),Z263,Z263⟩,⟨(R u71 Z1165 71),(R (R Z5460 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨Z3326,Z7821,Z3326,Z3326⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5166 u109 109) u114 114),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5579 u115 115),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2454,Z6700,Z2454,Z2454⟩,Z3668⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5269 u109 109),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1706,(R Z5775 u114 114),Z1706,Z1706⟩,⟨(R (R Z2718 u100 100) u114 114),Z6868,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z5388,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6024,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7518,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5032 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,(R (R Z5478 u27 27) u91 91),Z1206,Z1206⟩,⟨(R u12 Z2252 12),Z6424,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3443⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨(R Z1496 u94 94),Z5613,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),Z6744,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨Z864,(R Z5288 u109 109),Z864,Z864⟩,⟨(R Z1813 u100 100),Z5800,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2770,Z6894,Z2770,Z2770⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4704 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R Z5409 u115 115),Z1081,Z1081⟩,⟨(R u57 Z2095 57),Z6104,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z7608,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5058 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5497 u27 27) u91 91) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6500,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3522⟩,⟨⟨(R u80 Z680 80),(R (R Z5215 u27 27) u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u63 Z1563 63),Z5636,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2630,Z6795,Z2630,Z2630⟩,Z3783⟩,⟨⟨(R Z914 u114 114),(R (R Z5316 u27 27) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1842 36),(R (R Z5825 u109 109) u114 114),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u63 Z2839 63),Z6988,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4194 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4945,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1127 u94 94),(R (R Z5432 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z6192,Z2180,Z2180⟩,⟨(R u126 Z3204 126),Z7708,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,(R (R Z5095 u27 27) u91 91),Z459,Z459⟩,⟨Z1305,(R Z5534 u109 109),Z1305,Z1305⟩,⟨(R u126 Z2394 126),Z6608,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5237,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5743 u115 115),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2677,Z6831,Z2677,Z2677⟩,Z3826⟩,⟨⟨(R u28 Z975 28),Z5336,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1920,Z5850,Z1920,Z1920⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7172,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R (R Z4313 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4362 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z5371,Z1009,Z1009⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z7323,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,Z4987,Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2239,Z6292,Z2239,Z2239⟩,⟨Z3341,Z7829,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z548 12),Z5176,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1450,Z5598,Z1450,Z1450⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z6712,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R u1 Z823 1),Z5273,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),(R Z5780 u115 115),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2738,Z6879,Z2738,Z2738⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R Z4636 u109 109),Z35,Z35⟩,⟨Z1056,(R Z5393 u109 109),Z1056,Z1056⟩,⟨(R u71 Z2023 71),Z6032,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7548,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5038,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1213,(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),Z1213,Z1213⟩,⟨(R u36 Z2256 36),Z6444,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3456⟩,⟨⟨Z623,Z5201,Z623,Z623⟩,⟨(R u62 Z1504 62),Z5618,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2576,Z6751,Z2576,Z2576⟩,Z3754⟩,⟨⟨Z882,Z5294,Z882,Z882⟩,⟨(R Z1817 u115 115),(R Z5805 u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z2807 126),Z6899,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4126⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4922 u27 27) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1093,Z5415,Z1093,Z1093⟩,⟨(R u121 Z2123 121),Z6124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3092 u64 64),Z7622,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z5069,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R Z5503 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z6520,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u80 Z691 80),(R (R Z5219 u27 27) u91 91),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1600 u91 91),(R Z5644 u115 115),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2635,Z6804,Z2635,Z2635⟩,Z3789⟩,⟨⟨Z940,(R (R Z5320 u27 27) u91 91),Z940,Z940⟩,⟨Z1879,(R (R Z5830 u109 109) u115 115),Z1879,Z1879⟩,⟨Z2854,Z7044,Z2854,Z2854⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨Z194,Z4949,Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5436 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨(R u63 Z3229 63),Z7774,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z483,(R (R Z5099 u27 27) u91 91),Z483,Z483⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5554 u115 115),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2407 63),Z6628,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R Z5242 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5756 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,Z6848,Z2681,Z2681⟩,Z3830⟩,⟨⟨(R u28 Z979 28),Z5342,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1924,(R Z5857 u114 114),Z1924,Z1924⟩,⟨Z2917,Z7185,Z2917,Z2917⟩,(R (R Z4328 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4406,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1018 u92 92),(R Z5377 u115 115),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z5984,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7392,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u72 72),Z5017,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1182,(R (R Z5469 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2243,Z6368,Z2243,Z2243⟩,Z3384⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5183 u115 115),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1461,(R Z5602 u114 114),Z1461,Z1461⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6727,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3712⟩,⟨⟨(R u65 Z843 65),Z5278,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5786,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6884,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4676 u114 114) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5398 u115 115),Z1072,Z1072⟩,⟨(R u104 Z2070 104),Z6052,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7571,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5043 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R (R (R Z5488 u27 27) u91 91) u114 114),Z1223,Z1223⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6460,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3500⟩,⟨⟨(R Z649 u109 109),Z5205,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u62 Z1513 62),(R Z5625 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2585 u54 54),Z6758,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3760⟩,⟨⟨Z895,(R Z5303 u115 115),Z895,Z895⟩,⟨(R u36 Z1826 36),Z5812,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2821 u114 114),Z6926,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4150⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5422 u27 27) u91 91),Z1105,Z1105⟩,⟨(R Z2159 u46 46),Z6144,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3121 u92 92),Z7641,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5080 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5511,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6576,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R u7 Z716 7),Z5225,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5711 u114 114),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2668,Z6810,Z2668,Z2668⟩,Z3805⟩,⟨⟨(R Z966 u115 115),(R (R Z5324 u27 27) u91 91),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1894,(R (R Z5838 u114 114) u115 115),Z1894,Z1894⟩,⟨(R Z2875 u127 127),Z7145,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4955 u27 27) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5440 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6240,Z2198,Z2198⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7792,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5119 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5564 u109 109),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2423,Z6648,Z2423,Z2423⟩,Z3649⟩,⟨⟨(R u80 Z787 80),Z5258,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1692 65),(R Z5761 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2685 36),Z6857,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3837⟩,⟨⟨(R u28 Z985 28),(R Z5346 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5864 u115 115),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2936 57),Z7244,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4336 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5382 u109 109),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6004,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2962 121),Z7503,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z5025,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1200,(R (R Z5474 u27 27) u91 91),Z1200,Z1200⟩,⟨(R u36 Z2247 36),Z6404,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3390⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5190,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1471 u61 61),(R Z5609 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6735,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3722⟩,⟨⟨(R u65 Z851 65),Z5283,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5793 u109 109),Z1765,Z1765⟩,⟨Z2757,Z6889,Z2757,Z2757⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4693 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5403 u114 114) u115 115),Z1076,Z1076⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6076,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7586,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5048 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u72 72),(R (R Z5492 u27 27) u91 91),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2271,Z6480,Z2271,Z2271⟩,Z3506⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5211 u27 27) u91 91),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u62 Z1519 62),(R Z5630 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2623,Z6766,Z2623,Z2623⟩,Z3776⟩,⟨⟨Z907,Z5308,Z907,Z907⟩,⟨(R u36 Z1833 36),(R Z5820 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2829,Z6973,Z2829,Z2829⟩,(R Z4172 u115 115)⟩⟩,⟨⟨⟨Z141,Z4938,Z141,Z141⟩,⟨Z1121,(R (R (R Z5426 u27 27) u91 91) u115 115),Z1121,Z1121⟩,⟨Z2167,Z6172,Z2167,Z2167⟩,⟨(R u62 Z3190 62),Z7672,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z440,(R (R Z5091 u27 27) u91 91),Z440,Z440⟩,⟨(R u28 Z1291 28),Z5517,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2388 126),Z6592,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3583⟩,⟨⟨(R u7 Z723 7),(R Z5230 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1608,(R Z5720 u115 115),Z1608,Z1608⟩,⟨(R u36 Z2672 36),Z6816,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3820⟩,⟨⟨Z970,(R Z5332 u109 109),Z970,Z970⟩,⟨Z1900,(R Z5843 u115 115),Z1900,Z1900⟩,⟨Z2885,Z7154,Z2885,Z2885⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4960 u27 27) u91 91) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6252,Z2220,Z2220⟩,⟨Z3319,Z7799,Z3319,Z3319⟩⟩,⟨⟨Z491,Z5148,Z491,Z491⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5574 u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6664,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3656⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R Z5262 u114 114),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u65 Z1700 65),(R Z5769 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6863,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z3858⟩,⟨⟨(R u28 Z990 28),Z5350,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1959,Z5902,Z1959,Z1959⟩,⟨(R u57 Z2946 57),Z7268,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4346 u27 27) u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4356 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R Z5367 u114 114),Z1003,Z1003⟩,⟨Z1968,Z5950,Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7279,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z264,Z4972,Z264,Z264⟩,⟨(R u71 Z1167 71),(R (R Z5461 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2236,Z6280,Z2236,Z2236⟩,⟨Z3331,Z7822,Z3331,Z3331⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5167 u109 109) u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5581,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6704,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨Z1712,(R Z5776 u114 114),Z1712,Z1712⟩,⟨Z2719,Z6870,Z2719,Z2719⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4630 u109 109) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z5390 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6028,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7520,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5033 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,(R (R Z5479 u27 27) u91 91),Z1207,Z1207⟩,⟨(R u36 Z2253 36),Z6428,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3445⟩,⟨⟨Z615,Z5198,Z615,Z615⟩,⟨(R Z1497 u94 94),Z5614,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2550 121),Z6745,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩,⟨⟨Z875,(R Z5289 u109 109),Z875,Z875⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5802 u114 114) u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2771,Z6895,Z2771,Z2771⟩,(R (R Z3914 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4906 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5410 u115 115),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6108,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u28 Z3080 28),Z7612,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u1 Z398 1),Z5062,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5499 u27 27) u91 91) u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6504,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3524⟩,⟨⟨Z683,(R (R (R Z5216 u27 27) u91 91) u114 114),Z683,Z683⟩,⟨(R Z1574 u27 27),(R Z5639 u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2631,Z6798,Z2631,Z2631⟩,Z3784⟩,⟨⟨(R Z915 u114 114),(R (R Z5317 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z5826 u109 109) u114 114),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u63 Z2840 63),Z6990,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4196 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4946 u114 114),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1128 u94 94),(R (R Z5433 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,Z6200,Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7714,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z472,(R (R (R Z5096 u27 27) u91 91) u114 114),Z472,Z472⟩,⟨Z1313,(R Z5545 u114 114),Z1313,Z1313⟩,⟨Z2401,Z6616,Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5239 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1659,Z5748,Z1659,Z1659⟩,⟨(R u36 Z2678 36),Z6832,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3827⟩,⟨⟨Z976,Z5337,Z976,Z976⟩,⟨(R Z1921 u109 109),(R (R Z5853 u114 114) u115 115),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u104 Z2910 104),Z7176,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R Z4316 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4364 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1012,(R Z5374 u109 109),Z1012,Z1012⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z5013 u109 109),Z293,Z293⟩,⟨(R u71 Z1174 71),(R (R Z5466 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,⟨Z3372,Z7830,Z3372,Z3372⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5178 u114 114) u115 115),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1453,Z5599,Z1453,Z1453⟩,⟨Z2481,Z6713,Z2481,Z2481⟩,Z3707⟩,⟨⟨(R u1 Z828 1),Z5274,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1729,(R Z5781 u115 115),Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),Z6880,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4642 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R Z5394 u109 109),Z1058,Z1058⟩,⟨(R u104 Z2058 104),Z6036,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7554,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z5039,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R (R (R Z5484 u27 27) u91 91) u109 109),Z1217,Z1217⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6448,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3458⟩,⟨⟨Z625,(R Z5202 u114 114),Z625,Z625⟩,⟨(R u62 Z1507 62),(R Z5619 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2581 u54 54),Z6753,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3756⟩,⟨⟨Z885,Z5296,Z885,Z885⟩,⟨(R u36 Z1820 36),(R Z5807 u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2812 126),Z6900,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4128⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u54 54),(R (R Z5418 u27 27) u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2131 u109 109),Z6128,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3105,Z7628,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5073 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z5504 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,Z3546⟩,⟨⟨(R u80 Z693 80),(R (R Z5220 u27 27) u91 91),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5647,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2637,Z6806,Z2637,Z2637⟩,Z3800⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5321 u27 27) u91 91) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1885,(R Z5832 u109 109),Z1885,Z1885⟩,⟨Z2855,Z7049,Z2855,Z2855⟩,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4950,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5437 u27 27) u91 91) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,Z6220,Z2188,Z2188⟩,⟨(R u63 Z3230 63),Z7775,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z484,(R (R Z5100 u27 27) u91 91),Z484,Z484⟩,⟨(R Z1339 u94 94),(R (R Z5560 u109 109) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2411 63),Z6632,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),Z5243,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),Z5757,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u36 Z2682 36),Z6852,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3831⟩,⟨⟨(R u28 Z981 28),Z5343,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R Z5858 u114 114),Z1931,Z1931⟩,⟨(R u104 Z2920 104),Z7216,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4448 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1020 u92 92),Z5378,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z7393,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z297 u72 72),Z5018,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1195,(R (R Z5470 u27 27) u91 91),Z1195,Z1195⟩,⟨(R u36 Z2244 36),Z6380,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3385⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5184 u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1464,Z5604,Z1464,Z1464⟩,⟨(R u104 Z2491 104),Z6731,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3713⟩,⟨⟨(R u65 Z845 65),(R Z5280 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5790 u109 109) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2748,Z6885,Z2748,Z2748⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4684 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1073,Z5399,Z1073,Z1073⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6056,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u57 Z3020 57),Z7577,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5044 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1226,(R (R (R Z5489 u27 27) u91 91) u115 115),Z1226,Z1226⟩,⟨(R u12 Z2261 12),Z6464,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3501⟩,⟨⟨(R Z651 u109 109),Z5206,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u62 Z1515 62),(R (R Z5626 u109 109) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2586 u54 54),Z6760,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3762⟩,⟨⟨Z901,(R Z5304 u115 115),Z901,Z901⟩,⟨(R u36 Z1827 36),Z5814,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2825,Z6950,Z2825,Z2825⟩,(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4932 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1108,Z1108⟩,⟨Z2160,Z6148,Z2160,Z2160⟩,⟨(R (R Z3123 u92 92) u128 128),Z7652,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z5081,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5513 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6580,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R u7 Z719 7),Z5226,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5715,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u36 Z2669 36),Z6811,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3806⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5325 u27 27) u91 91),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1895,(R Z5839 u114 114),Z1895,Z1895⟩,⟨(R (R Z2876 u115 115) u127 127),Z7148,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4956 u27 27) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5441 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7793,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z5120,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1407 28),Z5568,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2432,Z6652,Z2432,Z2432⟩,Z3651⟩,⟨⟨(R u80 Z788 80),Z5259,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1694 65),(R (R Z5762 u109 109) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2686 36),Z6859,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3839⟩,⟨⟨(R u28 Z987 28),(R Z5347 u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z1951 104),(R Z5866 u115 115),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2939 57),Z7261,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4340 u27 27) u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z5383,Z1032,Z1032⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6008,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2963 121),Z7508,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z5027,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R (R (R Z5475 u27 27) u91 91) u114 114),Z1203,Z1203⟩,⟨(R u12 Z2249 12),Z6408,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3425⟩,⟨⟨Z599,(R (R Z5193 u27 27) u91 91),Z599,Z599⟩,⟨(R Z1472 u61 61),Z5610,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R Z5285 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1773 36),(R Z5797 u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2766,Z6890,Z2766,Z2766⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4696 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5404 u114 114),Z1077,Z1077⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7597,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),Z5051,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u72 72),(R (R (R (R Z5494 u27 27) u91 91) u114 114) u115 115),(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨Z2274,Z6484,Z2274,Z2274⟩,Z3517⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z5212 u27 27) u91 91),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u62 Z1520 62),(R Z5632 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2625,Z6772,Z2625,Z2625⟩,Z3778⟩,⟨⟨Z911,Z5310,Z911,Z911⟩,⟨(R u36 Z1834 36),(R Z5821 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2830 63),Z6978,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4941,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1123 u94 94),(R (R Z5427 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6180,Z2173,Z2173⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7683,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5092 u27 27) u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1299 28),Z5518,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2390 126),Z6596,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3585⟩,⟨⟨(R u7 Z725 7),Z5231,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1611 28),(R Z5730 u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u36 Z2674 36),Z6817,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3821⟩,⟨⟨Z971,Z5333,Z971,Z971⟩,⟨Z1903,(R Z5844 u115 115),Z1903,Z1903⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7156,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,Z4286⟩⟩,⟨⟨⟨Z247,(R (R (R Z4961 u27 27) u91 91) u115 115),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5457 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z6260,Z2222,Z2222⟩,⟨Z3320,Z7801,Z3320,Z3320⟩⟩,⟨⟨(R Z492 u76 76),(R Z5151 u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5575 u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6668,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3658⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z5264,(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u65 Z1701 65),Z5770,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6865,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z3859⟩,⟨⟨Z997,Z5363,Z997,Z997⟩,⟨(R u104 Z1961 104),Z5910,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2947 57),Z7270,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4348 u27 27) u91 91) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28993 ok28993)
