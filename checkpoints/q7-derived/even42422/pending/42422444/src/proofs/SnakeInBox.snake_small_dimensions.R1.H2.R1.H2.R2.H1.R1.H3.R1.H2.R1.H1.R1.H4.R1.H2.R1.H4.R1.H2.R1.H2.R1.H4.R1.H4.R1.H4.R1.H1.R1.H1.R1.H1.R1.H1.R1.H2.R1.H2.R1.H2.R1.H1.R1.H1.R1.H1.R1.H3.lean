import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422362648) (lf 90117) (lf 90117)) (node (lf 1450151) (lf 8265060181606887161914) (lf 1450151) (lf 1450151)) (node (lf 52232641372183) (lf 1130507971080994852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 792724803814735892) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 7527136358968959959068) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 136352864600136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034212570) (lf 1130534361507938372) (lf 15034212570) (lf 15034212570)) (node (lf 3195205) (lf 7231889373497756303386) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897410068490) (lf 94563772039212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342723) (lf 1117012562409242714) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726957799) (lf 882798990016725000) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473785) (lf 127555161341990) (lf 3473785) (lf 3473785))) (node (node (lf 15235080355) (lf 123151745466420) (lf 15235080355) (lf 15235080355)) (node (lf 119860459299010) (lf 134702523645972) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986798679) (lf 7453160222693544607756) (lf 7986798679) (lf 7986798679)) (node (lf 15033171979) (lf 7305793463174249873470) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1089541) (lf 119852807929880) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1130507971483648042) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 972878684514615316) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 981870486714220572) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 9150566957436944203852) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490641) (lf 882782497342062600) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178833) (lf 7231862355198526914592) (lf 3178833) (lf 3178833))) (node (node (lf 1946329101) (lf 981879283881033772) (lf 1946329101) (lf 1946329101)) (node (lf 98530627489893313900199942) (lf 137998641561608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 118759604551688) (lf 136355080093924) (lf 136355080093924)) (node (lf 774704900767711243) (lf 1071984265803972646) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 125355399856260) (lf 7379535399074901999670) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 134701986791446) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956185305) (lf 792723703766220812) (lf 141303956185305) (lf 141303956185305)) (node (lf 1035913683047514136) (lf 7969930297422576746566) (lf 1035913683047514136) (lf 1035913683047514136)))) (node (node (node (lf 188423) (lf 868376) (lf 188423) (lf 188423)) (node (lf 101717107957911) (lf 12885606464) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776136) (lf 134703731834954) (lf 16644776136) (lf 16644776136)) (node (lf 3457321) (lf 1044923084546768918) (lf 3457321) (lf 3457321))) (node (node (lf 10470203538) (lf 819749693805723692) (lf 10470203538) (lf 10470203538)) (node (lf 106115557105825) (lf 136347495612500) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 747680004065902600) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 1044953871543894048) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 100061329932340) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 138001997414408) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493627318350) (lf 1071965570347876360) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 425991) (lf 936856486444400708) (lf 425991) (lf 425991))) (node (node (lf 10994736873683535806474) (lf 1008906378532257846) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449731143) (lf 138000521707546) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 7305793435686459179020) (lf 2105533) (lf 2105533)) (lf 5637570584))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483658752028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136352328261814) (lf 109958277005384) (lf 136352328261814) (lf 136352328261814)) (node (lf 745557) (lf 134704134553680) (lf 745557) (lf 745557)) (node (lf 3522869) (lf 855785094336987158) (lf 3522869) (lf 3522869))) (node (node (lf 13745439023113) (lf 7084387488397454164012) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 16643981396) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 101165807435784) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342703) (lf 7231979450987862016036) (lf 3342703) (lf 3342703))) (node (node (lf 87046201075363972919787536) (lf 1026930672914726964) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 972891882211819716) (lf 134702523580428) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056439) (lf 792714907673067532) (lf 2056439) (lf 2056439)) (node (lf 112155958018059) (lf 909834889216999492) (lf 112155958018059) (lf 112155958018059))) (node (node (lf 130303739125925) (lf 123157516910646) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 138000521756704) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7969687075554907602964) (lf 3514795) (lf 3514795)) (lf 102260353220632)))) (node (node (node (node (lf 286731) (lf 1026932871938015256) (lf 286731) (lf 286731)) (node (lf 1564843) (lf 102260353433658) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 134701986922534) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 1044926382947483668) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 7527172387765978988572) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1035940071327039564) (lf 12953559213) (lf 12953559213)) (node (lf 1827034) (lf 1130534361642156102) (lf 1827034) (lf 1827034)) (node (lf 3227975) (lf 7969759136447480545306) (lf 3227975) (lf 3227975))) (node (node (lf 102265051635858) (lf 1035922479140995116) (lf 102265051635858) (lf 102265051635858)) (node (lf 112713432342661) (lf 125359358771296) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288167) (lf 12349472776) (lf 135805324288167) (lf 135805324288167)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 704564) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1103489670777962516) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743)) (node (lf 16643981323) (lf 7969885260326791331908) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 4630585349) (lf 7114244120) (lf 4630585349) (lf 4630585349)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 1130517867088445482) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 1044942875622146068) (lf 3178785) (lf 3178785))) (node (node (lf 12013756563) (lf 85769021194268) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 693635708220506120) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473749) (lf 1044925284241145888) (lf 3473749) (lf 3473749))) (node (node (lf 86322065875085) (lf 1008900881645305900) (lf 86322065875085) (lf 86322065875085)) (node (lf 13423403202) (lf 137999446966280) (lf 13423403202) (lf 13423403202)) (node (lf 61030076604459) (lf 882809985133166600) (lf 61030076604459) (lf 61030076604459)) (node (lf 1026906483658555403) (lf 7674728333653995716650) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 6912663591) (lf 864791189650931766) (lf 6912663591) (lf 6912663591)) (node (lf 936861435992506508) (lf 1130507970141470742) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9445854497302812360920) (lf 8191102043237306908684) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 94561490010136) (lf 8191291228506517274698) (lf 94561490010136) (lf 94561490010136)))) (node (node (node (lf 4899020805) (lf 7527046286976412385308) (lf 4899020805) (lf 4899020805)) (node (lf 135802102669479) (lf 8486529200181396406336) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107521051) (lf 134704671359064) (lf 6107521051) (lf 6107521051)) (node (lf 3309867) (lf 7969732112650693017622) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 94563637559340) (lf 1237015) (lf 1237015)) (node (lf 141300197630113) (lf 1117012562409111636) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 882787994900283400) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 101166882258980) (lf 3457381) (lf 3457381))) (node (node (lf 2080595991) (lf 102260219002932) (lf 2080595991) (lf 2080595991)) (node (lf 12101460473106039078920) (lf 138003205521416) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 24696963152) (lf 972891874627551240) (lf 24696963152) (lf 24696963152)) (node (lf 1026922976333217803) (lf 127556637818950) (lf 1026922976333217803) (lf 1026922976333217803))) (node (node (lf 12550758563) (lf 12214501430) (lf 12550758563) (lf 12550758563)) (node (lf 5436448841) (lf 1130512368456482842) (lf 5436448841) (lf 5436448841)) (node (lf 1153058959936815292) (lf 8781541968785162420236) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 125351036878872))) (node (node (node (lf 112711552835717) (lf 10469408796) (lf 112711552835717) (lf 112711552835717)) (node (lf 16644571321) (lf 109958277021768) (lf 16644571321) (lf 16644571321)) (node (lf 794701) (lf 16443572408) (lf 794701) (lf 794701)) (node (lf 3440955) (lf 999900282413105174) (lf 3440955) (lf 3440955))) (node (node (lf 48929945346057) (lf 102266124582956) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 15033172054) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 101166075904008) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457393) (lf 7674737337554715590692) (lf 3457393) (lf 3457393))) (node (node (lf 15033704604) (lf 1008918473160097844) (lf 15033704604) (lf 15033704604)) (node (lf 1044953874766045380) (lf 1130525561656688652) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2056419) (lf 7305577262904345001996) (lf 2056419) (lf 2056419)) (node (lf 13690830859) (lf 127556503666756) (lf 13690830859) (lf 13690830859))) (node (node (lf 130304007577765) (lf 136351656640566) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 1130511269347491872) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7231844334202947633172) (lf 3227913) (lf 3227913)) (lf 918839882200645656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5772050456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958079) (lf 102261695610938) (lf 1958079) (lf 1958079)) (node (lf 53332287348809) (lf 1130507971215212582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 101166882127892) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 918820091528314908) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 1008918473160179788) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 134705745428568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408201) (lf 882806692369694746) (lf 3408201) (lf 3408201))) (node (node (lf 1286173) (lf 981879282807259180) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 1035953265735155812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 114361021104136) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 85763786211339) (lf 127555698212902) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 6778363941) (lf 1117015860944044084) (lf 6778363941) (lf 6778363941)) (node (lf 5167947789) (lf 1130534358286712852) (lf 5167947789) (lf 5167947789)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176)) (node (lf 837755296490422296) (lf 7969903274725300846660) (lf 837755296490422296) (lf 837755296490422296)))) (node (node (node (lf 4630683653) (lf 1117012562409111576) (lf 4630683653) (lf 4630683653)) (node (lf 169328347856916) (lf 8486421113790339317824) (lf 169328347856916) (lf 169328347856916)) (node (lf 103971162662587912732344344) (lf 16443179184) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326241) (lf 1044949472692011028) (lf 3326241) (lf 3326241))) (node (node (lf 46731190542357) (lf 1026906483659030556) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691421857) (lf 126457528238156) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564909216) (lf 96766955520008) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490135) (lf 7453250305681208459296) (lf 3490135) (lf 3490135))) (node (node (lf 103914654638229) (lf 125355869110316) (lf 103914654638229) (lf 103914654638229)) (node (lf 15436669122) (lf 138000118136840) (lf 15436669122) (lf 15436669122)) (node (lf 15906676941) (lf 909834881834975240) (lf 15906676941) (lf 15906676941)) (node (lf 819749693805658123) (lf 107764488994884) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 126456052375714) (lf 8043681236124437119030) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 1130522263792844822) (lf 5436465227) (lf 5436465227)) (node (lf 9445854496202495295672) (lf 101166882062348) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 94563637493784) (lf 1044957173836922968) (lf 94563637493784) (lf 94563637493784)))) (node (node (node (lf 79791760533807327459983364) (lf 94568469331996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7010591510958326464662) (lf 12885770304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 16846225584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 7674593214670058078230) (lf 3440941) (lf 3440941))) (node (node (lf 84023517438318590189256710) (lf 11543150636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9445602264933595480224) (lf 1117015860944044116) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1603336999258325028) (lf 1071939182068416520) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 936845490522816548) (lf 3408231) (lf 3408231))) (node (node (lf 6375596055) (lf 105558753935412) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013063) (lf 138004682096648) (lf 119311039013063) (lf 119311039013063)) (node (lf 811091) (lf 127558247759880) (lf 811091) (lf 811091)) (node (lf 12885426187) (lf 130857454403694) (lf 12885426187) (lf 12885426187))) (node (node (lf 164929764409380) (lf 1035927976699150390) (lf 164929764409380) (lf 164929764409380)) (node (lf 101553310987325458780586000) (lf 1130525562596212762) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303889002688) (lf 5903633724897170210836) (lf 141303889002688) (lf 141303889002688)) (lf 426008))) (node (node (node (lf 112161729912964) (lf 819740899860201500) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414164371814629402) (lf 119860189937736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 630813) (lf 1130511271360757822) (lf 630813) (lf 630813)) (node (lf 3350935) (lf 1044942875756363798) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 8043681230626878980140) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 15435874390) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 972867685371379720) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391859) (lf 7969930278730879074340) (lf 3391859) (lf 3391859))) (node (node (lf 1335331) (lf 119852807913524) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1103469879568367636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 8191020978444014092300) (lf 1859763) (lf 1859763)) (node (lf 7114227723) (lf 999907981276201030) (lf 7114227723) (lf 7114227723))) (node (node (lf 130303739076749) (lf 8486367067296275890234) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385285) (lf 138004279853088) (lf 5973385285) (lf 5973385285)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149)) (lf 12885426200)))) (node (node (node (node (lf 1335443) (lf 126450682986520) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 8486484160886587736122) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 1130534359494672422) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424537) (lf 855785094202769428) (lf 3424537) (lf 3424537))) (node (node (lf 3422773267) (lf 8486421093999130017820) (lf 3422773267) (lf 3422773267)) (node (lf 34638576148511) (lf 13690912844) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 666609712007053320) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 1044942876024799258) (lf 3195211) (lf 3195211))) (node (node (lf 1946378261) (lf 94565114232876) (lf 1946378261) (lf 1946378261)) (node (lf 1026932878649892996) (lf 15435907174) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835916005) (lf 107764488110088) (lf 136904835916005) (lf 136904835916005)) (node (lf 112155286503435) (lf 7969876236634862157862) (lf 112155286503435) (lf 112155286503435))) (node (node (lf 125905692565637) (lf 15301640244) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871749) (lf 1103472078725873686) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956300009) (lf 6051252709085342334988) (lf 141303956300009) (lf 141303956300009)) (node (lf 85767544340504) (lf 8781587035567761784900) (lf 85767544340504) (lf 85767544340504)))) (node (node (node (lf 11074183301) (lf 1035953265466703896) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 1035933474257272896) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 134703329181764) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 6051252714582900473878) (lf 3260711) (lf 3260711))) (node (node (lf 83418980732527781374738436) (lf 125354795368476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691323553) (lf 123151745466452) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 972858889278226440) (lf 7181475939) (lf 7181475939)) (node (lf 3162463) (lf 882806692772347936) (lf 3162463) (lf 3162463))) (node (node (lf 846764701413228692) (lf 864791188308672564) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 40136939708425) (lf 16845832200) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1071964470836232200) (lf 1957999) (lf 1957999)) (node (lf 981879282806915083) (lf 15570763952) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 19864518664) (lf 8265060179407863906358) (lf 19864518664) (lf 19864518664)) (node (lf 5302214727) (lf 1130491477735243802) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 882806691430170636) (lf 2056429) (lf 2056429)) (lf 11543085080))) (node (node (node (lf 614411) (lf 918820090991247388) (lf 614411) (lf 614411)) (node (lf 9076653869361651826838) (lf 9150503904843137646664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 134703329247300) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391797) (lf 101166882144278) (lf 3391797) (lf 3391797))) (node (node (lf 12215050386) (lf 8043600165833586163756) (lf 12215050386) (lf 12215050386)) (node (lf 4765294659) (lf 15301640276) (lf 4765294659) (lf 4765294659)) (node (lf 130307497681093) (lf 127553683800072) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391851) (lf 882806693040783396) (lf 3391851) (lf 3391851))) (node (node (lf 53328528777241) (lf 918844280247222324) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035269) (lf 1130491476795719692) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669)) (node (lf 1026930672914726923) (lf 972881985465417790) (lf 1026930672914726923) (lf 1026930672914726923))) (node (node (lf 97318390292645) (lf 9150566945342316298294) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027423944) (lf 1130493677161185312) (lf 14027423944) (lf 14027423944)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619)) (lf 1008906378532012056))) (node (node (node (lf 647185) (lf 7527109337371195686940) (lf 647185) (lf 647185)) (node (lf 9224227824150620029098) (lf 9150611991234194735176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105784551419033653416149022) (lf 138004280098878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473729) (lf 7969714100451206758426) (lf 3473729) (lf 3473729))) (node (node (lf 50031738724379) (lf 918828887755554860) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 123159932829786) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 891803990382395400) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375481) (lf 101166882275366) (lf 3375481) (lf 3375481))) (node (node (lf 12013838499) (lf 7114227764) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 1130494775867523092) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 6272568601973985820684) (lf 2007269) (lf 2007269)) (node (lf 704523) (lf 999913478834339920) (lf 704523) (lf 704523))) (node (node (lf 8707709976289488486540) (lf 8043681238323460374586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544182333624451366932) (lf 138000521789476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383)) (lf 1008916274136809496))))) (node (node (node (node (node (lf 548869) (lf 112155823800344) (lf 548869) (lf 548869)) (node (lf 1564849) (lf 8412634134196832010298) (lf 1564849) (lf 1564849)) (node (lf 103367511432038939215151126) (lf 134705745002532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 864776895999770652) (lf 2214731789) (lf 2214731789)) (node (lf 12953559227) (lf 981896874993287244) (lf 12953559227) (lf 12953559227)) (node (lf 15034212570) (lf 1130514570432561222) (lf 15034212570) (lf 15034212570)) (node (lf 3227973) (lf 7305676349792728727578) (lf 3227973) (lf 3227973))) (node (node (lf 102814874558611) (lf 981879282807242796) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571876035) (lf 14630600794) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 909820588183601160) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506553) (lf 855785095410728998) (lf 3506553) (lf 3506553))) (node (node (lf 12013887651) (lf 125351037157428) (lf 12013887651) (lf 12013887651)) (node (lf 14631395522) (lf 138001058529300) (lf 14631395522) (lf 14631395522)) (node (lf 7986798647) (lf 7674521151578461880332) (lf 7986798647) (lf 7986798647)) (node (lf 15301640203) (lf 7969876249829001691198) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 872488965) (lf 123151745466392) (lf 872488965) (lf 872488965)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 1130511270018580522) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 127555698065428) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 1008892084881096732) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 119860458373196) (lf 12953575607) (lf 12953575607)) (node (lf 123710025113761) (lf 909804095508938760) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211601) (lf 7453223284083444187168) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397525) (lf 9150566939844758159404) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 134700240912392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 122058139484168) (lf 128108541542600) (lf 128108541542600)) (node (lf 837755296490422283) (lf 101166882308138) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 1026915284114751620) (lf 837769593363054646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 138000521674774) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956185273) (lf 1044925282898968588) (lf 141303956185273) (lf 141303956185273)) (node (lf 85769020735512) (lf 1044949476047454278) (lf 85769020735512) (lf 85769020735512)))) (node (node (node (lf 319495) (lf 16643981336) (lf 319495) (lf 319495)) (node (lf 105015777091751) (lf 119859653066816) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007624) (lf 138002266718282) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522857) (lf 792723704437309462) (lf 3522857) (lf 3522857))) (node (node (lf 10000416900) (lf 837764092583641132) (lf 10000416900) (lf 10000416900)) (node (lf 106115288670369) (lf 704596) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 765694402843820040) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 828753601907441700) (lf 3375461) (lf 3375461))) (node (node (lf 2214846487) (lf 981884780365135924) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 138002265882632) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958118) (lf 936859778536783880) (lf 1958118) (lf 1958118)) (node (lf 425995) (lf 972885283463430212) (lf 425995) (lf 425995))) (node (node (lf 10994736881380117200906) (lf 1026920777310175286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449862223) (lf 138001058578458) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 7453367388276404027404) (lf 2007277) (lf 2007277)) (lf 5771788312))) (node (node (node (lf 81000834017446539126980612) (lf 1035913683047710748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136352328261814) (lf 1117002666804412488) (lf 136352328261814) (lf 136352328261814)) (node (lf 745549) (lf 138002669437008) (lf 745549) (lf 745549)) (node (lf 3359031) (lf 882806692101259286) (lf 3359031) (lf 3359031))) (node (node (lf 48929945346069) (lf 837764094328520748) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 1117012562409111638) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 972865486348091400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375473) (lf 7969849213937586257956) (lf 3375473) (lf 3375473))) (node (node (lf 87046201075363972785569808) (lf 13422362676) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1044949476249747652) (lf 1130514566540247052) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023651) (lf 828743704692031500) (lf 2023651) (lf 2023651)) (node (lf 981896874993221643) (lf 936856486981271620) (lf 981896874993221643) (lf 981896874993221643))) (node (node (lf 130303739125901) (lf 125356540198966) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 134702523744288) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 6051252713483388846100) (lf 3383707) (lf 3383707)) (lf 1035930175722176536)))) (node (node (node (node (lf 286739) (lf 112157300195352) (lf 286739) (lf 286739)) (node (lf 1958059) (lf 1008908577555513402) (lf 1958059) (lf 1958059)) (node (lf 48934106603593) (lf 138000521805862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 7453250299084138692628) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 900805693018800156) (lf 5436088337) (lf 5436088337)) (node (lf 12953559197) (lf 112157300260940) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1130525565817438282) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 8781415875692177211418) (lf 3260743) (lf 3260743))) (node (node (lf 119857237680274) (lf 94565114216492) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907571875973) (lf 126458870415456) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608413863) (lf 107763951239176) (lf 128108608413863) (lf 128108608413863)) (node (lf 3416479) (lf 936849888703545382) (lf 3416479) (lf 3416479))) (node (node (lf 3557072931) (lf 1008926169741606964) (lf 3557072931) (lf 3557072931)) (node (lf 42336231399437) (lf 1130514567077117972) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 792718206208000012) (lf 16577781943) (lf 16577781943)) (node (lf 774704900767711256) (lf 1044943978355015748) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 1409392645) (lf 136347495612440) (lf 1409392645) (lf 1409392645)) (node (lf 12550824083) (lf 7527172407557188288576) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 1130522265135022122) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211553) (lf 7674737328758622568468) (lf 3211553) (lf 3211553))) (node (node (lf 14161240211) (lf 1116978477548601372) (lf 14161240211) (lf 14161240211)) (node (lf 21475369022) (lf 123158993305676) (lf 21475369022) (lf 21475369022)) (node (lf 141302345441441) (lf 720657306387382280) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490133) (lf 792724804620042272) (lf 3490133) (lf 3490133))) (node (node (lf 103914386186389) (lf 123156845821996) (lf 103914386186389) (lf 103914386186389)) (node (lf 126457260597442) (lf 134701180551176) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630363545429098570) (lf 891817184522125320) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10469212167) (lf 7969876238833885413418) (lf 10469212167) (lf 10469212167))) (node (node (lf 10847144912192639614982) (lf 864791191127326774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062963875027697804) (lf 1103489670912180246) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445854497302812360888) (lf 7305676342096147333132) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 864785690750451736) (lf 1044949476315889738) (lf 864785690750451736) (lf 864785690750451736)))) (node (node (node (lf 1677860873) (lf 774704903452196892) (lf 1677860873) (lf 1677860873)) (node (lf 135802102669463) (lf 125357211287616) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 134705074012254) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 1044925283570057238) (lf 3326251) (lf 3326251))) (node (node (lf 47830433718291) (lf 94563771777068) (lf 47830433718291) (lf 47830433718291)) (node (lf 7121298999747529801888) (lf 14630469716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 55531981545509) (lf 909809593067159560) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506533) (lf 882802294994272292) (lf 3506533) (lf 3506533))) (node (node (lf 4228112411) (lf 1008908577555300404) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614661) (lf 138003608223752) (lf 114912455614661) (lf 114912455614661)) (node (lf 3014736) (lf 127557308121096) (lf 3014736) (lf 3014736)) (node (lf 12482723851) (lf 972891880533196880) (lf 12482723851) (lf 12482723851))) (node (node (lf 102266125508770) (lf 981884780365398070) (lf 102266125508770) (lf 102266125508770)) (node (lf 6510223437) (lf 1130514567479771162) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 7674755338759085572108) (lf 17249018081) (lf 17249018081)) (lf 126450682724376))) (node (node (node (lf 112711552966797) (lf 7084369465202851627036) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 1117002666804428872) (lf 1531963) (lf 1531963)) (node (lf 794653) (lf 16846225592) (lf 794653) (lf 794653)) (node (lf 3473723) (lf 7453367393773962166294) (lf 3473723) (lf 3473723))) (node (node (lf 18143619751945) (lf 864785692092792876) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 1035953265466703958) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 855774093314916360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3482023) (lf 7969885242734605287460) (lf 3482023) (lf 3482023))) (node (node (lf 123158188531868) (lf 1117004865827602484) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 7453151215494289850380) (lf 2056403) (lf 2056403)) (node (lf 5772050443) (lf 909835988728627270) (lf 5772050443) (lf 5772050443))) (node (node (lf 103915728511117) (lf 7379562422871689527354) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1130517866417356832) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 7674566191972782178324) (lf 3260681) (lf 3260681)) (lf 105558753935384)))) (node (node (node (node (lf 1204357) (lf 119852807913496) (lf 1204357) (lf 1204357)) (node (lf 1071961176731369638) (lf 1116994970223018042) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 66526963769431) (lf 1130514568285077542) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 936845489449074708) (lf 3293463) (lf 3293463))) (node (node (lf 3422724115) (lf 8043699236229295472668) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244535) (lf 1026932871938097228) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 1130534362850115672) (lf 6510288977) (lf 6510288977)) (node (lf 3424585) (lf 891813891624452122) (lf 3424585) (lf 3424585))) (node (node (lf 18143888236565) (lf 1008900880974135340) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 126459138850916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 118759067680776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 94560952975371) (lf 1071957877524906022) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 6778429477) (lf 15033172020) (lf 6778429477) (lf 6778429477)) (node (lf 114912724082885) (lf 1130488178931875862) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924214) (lf 7969687071156861091852) (lf 25233924214) (lf 25233924214)) (node (lf 864776894657298456) (lf 1044946177378304068) (lf 864776894657298456) (lf 864776894657298456)))) (node (node (node (lf 10000375941) (lf 14630469656) (lf 10000375941) (lf 10000375941)) (node (lf 1387137825643986964) (lf 918839884214009920) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103972048106303450790821912) (lf 16845832368) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162407) (lf 8781587009179482718228) (lf 3162407) (lf 3162407))) (node (node (lf 46732801155093) (lf 1035913683047989276) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691389105) (lf 13691076684) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564843680) (lf 101165002031112) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178841) (lf 8781415878990712094752) (lf 3178841) (lf 3178841))) (node (node (lf 103914654638221) (lf 126455380754476) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646665) (lf 16443113480) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 936856480001851400) (lf 15906676909) (lf 15906676909)) (node (lf 837764092583575563) (lf 108864000622662) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 2617548809) (lf 109963377180726) (lf 2617548809) (lf 2617548809)) (node (lf 5436465223) (lf 1130525562327777302) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 909823891147931660) (lf 2056411) (lf 2056411)) (lf 94563771711512))) (node (node (node (lf 106507) (lf 819740897712701468) (lf 106507) (lf 106507)) (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 134706147754094) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 792727002972241942) (lf 3457325) (lf 3457325))) (node (node (lf 84023517546408279781031942) (lf 7084369473998944649260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9445602264933327044768) (lf 15033172052) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 195719848296484) (lf 720660604922314760) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 972874287541846052) (lf 3424615) (lf 3424615))) (node (node (lf 6375858207) (lf 1026926274868150324) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035271) (lf 1103463281961631756) (lf 128107132035271) (lf 128107132035271)) (node (lf 811059) (lf 130857453862920) (lf 811059) (lf 811059)) (node (lf 918844280247222283) (lf 882809992917844030) (lf 918844280247222283) (lf 918844280247222283))) (node (node (lf 164929764409356) (lf 100062672371766) (lf 164929764409356) (lf 164929764409356)) (node (lf 123709085556937) (lf 138004279803930) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162371) (lf 6051207677487115059220) (lf 3162371) (lf 3162371)) (lf 100061195714584))) (node (node (node (lf 112161730035853) (lf 819740901202378780) (lf 112161730035853) (lf 112161730035853)) (node (lf 1414162721943142426) (lf 1008916274808094792) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1130512370872401982) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 7674755344256643710998) (lf 3375425) (lf 3375425))) (node (node (lf 10330573011789929414664) (lf 900814490588217388) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 868438) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 127554354970632) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 1044949473765752868) (lf 3506547) (lf 3506547))) (node (node (lf 2886000675) (lf 123151745450036) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1130491477332590612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 1044916486805815308) (lf 1728691) (lf 1728691)) (node (lf 688139) (lf 127556637884486) (lf 688139) (lf 688139))) (node (node (lf 6936768500368374268044) (lf 864793390150582330) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385237) (lf 1130534359092019232) (lf 5973385237) (lf 5973385237)) (node (lf 3244301) (lf 792723704303091732) (lf 3244301) (lf 3244301)) (lf 918844280247222296)))) (node (node (node (node (lf 1597587) (lf 7114227736) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 981886980462428218) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 134701986955306) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490073) (lf 882806691967041556) (lf 3490073) (lf 3490073))) (node (node (lf 10134659219) (lf 918820093004709916) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935570974) (lf 8265123241897275113548) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123710025179345) (lf 693631310173929480) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 8781541976481743814682) (lf 3244363) (lf 3244363))) (node (node (lf 1946378253) (lf 11543429164) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 136354877866086) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 108863999754248) (lf 128108608659657) (lf 128108608659657)) (node (lf 5637341195) (lf 7969885243834116915238) (lf 5637341195) (lf 5637341195))) (node (node (lf 94569074278532) (lf 15435874356) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 1130493676490096662) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456473) (lf 7231844329804901122060) (lf 136905775456473) (lf 136905775456473)) (node (lf 85767678558232) (lf 1044953873959813188) (lf 85767678558232) (lf 85767678558232)))) (node (node (node (lf 13221666949) (lf 15301640216) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578646) (lf 1116998268757901376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007624) (lf 138001864065092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309863) (lf 6125039690877872898070) (lf 3309863) (lf 3309863))) (node (node (lf 83418980840614172431630340) (lf 126454307012636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 141300197744801) (lf 125351037157460) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181492323) (lf 127553281097736) (lf 7181492323) (lf 7181492323)) (node (lf 3211615) (lf 936849888300892192) (lf 3211615) (lf 3211615))) (node (node (lf 846764701413228684) (lf 900819985864507444) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 48933703852103) (lf 138001460477960) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 936857579513495560) (lf 7449960551) (lf 7449960551)) (node (lf 1026915279751708683) (lf 130854233178222) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130493676758532122) (lf 6375989323) (lf 6375989323)) (node (lf 2056381) (lf 909828289194442764) (lf 2056381) (lf 2056381)) (lf 100059182432280))) (node (node (node (lf 1155085) (lf 85767544537116) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 138001864130628) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424565) (lf 936845489583292438) (lf 3424565) (lf 3424565))) (node (node (lf 1491095) (lf 8412535047308448284716) (lf 1491095) (lf 1491095)) (node (lf 5033730115) (lf 15435874388) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681061) (lf 738678302235164680) (lf 130307497681061) (lf 130307497681061)) (node (lf 3441003) (lf 936849888569327652) (lf 3441003) (lf 3441003))) (node (node (lf 53330676293657) (lf 109956800512052) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107668906181) (lf 1130496974353940492) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267)) (node (lf 13422362631) (lf 999903583229689918) (lf 13422362631) (lf 13422362631))) (node (node (lf 97318390292621) (lf 119858981978166) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097868) (lf 1130494776672829472) (lf 15034097868) (lf 15034097868)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163)) (lf 100062672109592))) (node (node (node (lf 253963) (lf 837755298235498524) (lf 253963) (lf 253963)) (node (lf 9224227824150620029082) (lf 125357748158536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756454942) (lf 1130534361105285182) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522881) (lf 792723704705744922) (lf 3522881) (lf 3522881))) (node (node (lf 85231410240267290920763402) (lf 8265060173910305767468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 125358956118106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 972868784883023880) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408249) (lf 891809494383247398) (lf 3408249) (lf 3408249))) (node (node (lf 15235063971) (lf 136347495596084) (lf 15235063971) (lf 15235063971)) (node (lf 119860459299010) (lf 1130496974890811412) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147495) (lf 792716007184711692) (lf 8121147495) (lf 8121147495)) (node (lf 1026940568519524363) (lf 127557308973136) (lf 1026940568519524363) (lf 1026940568519524363))) (node (node (lf 8707709974640019669132) (lf 8265042167208377647162) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 134702523777060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535)) (lf 1026930672914726936))))) (node (node (node (node (node (lf 155655) (lf 112155958018072) (lf 155655) (lf 155655)) (node (lf 1958065) (lf 918836585679126586) (lf 1958065) (lf 1958065)) (node (lf 103367511405016791359471638) (lf 1130534359360454692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178773) (lf 7674593213570546450452) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 8486367050803601473564) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 1008918473160163404) (lf 12685107373) (lf 12685107373)) (node (lf 15034212570) (lf 1130525565549002822) (lf 15034212570) (lf 15034212570)) (node (lf 3162439) (lf 7453250302382673575962) (lf 3162439) (lf 3162439))) (node (node (lf 120407060603027) (lf 1008900880974118956) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 136354072559706) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 972870983906312200) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539321) (lf 882806693175001126) (lf 3539321) (lf 3539321))) (node (node (lf 15235113123) (lf 126450683002932) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1103486372243030036) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 8781325796003048243212) (lf 7986667575) (lf 7986667575)) (node (lf 15435874315) (lf 7969885257028256448574) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1409359877) (lf 125351037157400) (lf 1409359877) (lf 1409359877)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 48933972287513) (lf 1130512369530224682) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293467) (lf 7453367392674450538516) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 1026906483659014172) (lf 12013723795) (lf 12013723795)) (node (lf 12819325111) (lf 8412724216084984234060) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490593) (lf 936825693675814920) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244369) (lf 7674584212968361459744) (lf 3244369) (lf 3244369))) (node (node (lf 88521223397517) (lf 119858310889516) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768226848774) (lf 137998775795720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 15570763784) (lf 136355080093896) (lf 136355080093896)) (node (lf 918820090991050763) (lf 936845490925469738) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 125355869642884) (lf 102266795671606) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 134702523662358) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956054201) (lf 828753600296828940) (lf 141303956054201) (lf 141303956054201)) (node (lf 1116978477548142616) (lf 1044953874094030918) (lf 1116978477548142616) (lf 1116978477548142616)))) (node (node (node (lf 581639) (lf 774704901304713244) (lf 581639) (lf 581639)) (node (lf 105015777091735) (lf 9150593972437638709312) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 134704134488144) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 828752501456273430) (lf 3162411) (lf 3162411))) (node (node (lf 85771907383428) (lf 864785690750517292) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695665) (lf 1008926169741606996) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 96767089754120) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 7674593222366639472676) (lf 3391845) (lf 3391845))) (node (node (lf 4228128799) (lf 1026920777309929524) (lf 4228128799) (lf 4228128799)) (node (lf 48933166948361) (lf 138002668584968) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696963152) (lf 972888576092618760) (lf 24696963152) (lf 24696963152)) (node (lf 918836583665713163) (lf 127556503601220) (lf 918836583665713163) (lf 918836583665713163))) (node (node (lf 12550774955) (lf 100062672355382) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 1130507970409906202) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7969885229540465754124) (lf 2007229) (lf 2007229)) (lf 119852807651352))) (node (node (node (lf 95118293049477) (lf 85769020932124) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644513974) (lf 13422461000) (lf 16644513974) (lf 16644513974)) (node (lf 745501) (lf 134704671424600) (lf 745501) (lf 745501)) (node (lf 3359035) (lf 936849887629803542) (lf 3359035) (lf 3359035))) (node (node (lf 18143619768329) (lf 8264979109117012951084) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 14630469718) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 127554086502408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408241) (lf 7969876235535350530084) (lf 3408241) (lf 3408241))) (node (node (lf 123708011454621) (lf 112155823800372) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044953874296258756) (lf 1130517865075179532) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635)) (node (lf 1026932871938015243) (lf 972885284000301124) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 103915728511141) (lf 126456051843126) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 138001058627616) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761)) (lf 102261695397912)))) (node (node (node (node (lf 548883) (lf 1117004865827602456) (lf 548883) (lf 548883)) (node (lf 1564839) (lf 1026922976333430842) (lf 1564839) (lf 1564839)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 7674611227969055965204) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 8043681221830785957916) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 1117004865827668044) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 1130534361910591562) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293511) (lf 101166882177050) (lf 3293511) (lf 3293511))) (node (node (lf 119859250954395) (lf 1116987273641623596) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907840311429) (lf 15033253984) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 108863462883336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707))) (node (node (lf 6778298403) (lf 119853881704500) (lf 6778298403) (lf 6778298403)) (node (lf 5436448837) (lf 1130517865612050452) (lf 5436448837) (lf 5436448837)) (node (lf 136356019617974) (lf 7231817308207136849932) (lf 136356019617974) (lf 136356019617974)) (node (lf 85765396856856) (lf 8781541999571487998020) (lf 85765396856856) (lf 85765396856856)))) (node (node (node (lf 2483134469) (lf 704536) (lf 2483134469) (lf 2483134469)) (node (lf 837769598262853778) (lf 109964048269376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769369) (lf 1130525563669954602) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 7674755343157132083220) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 10469670940) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 9150611993433217990732) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 738671705165299720) (lf 141302345375905) (lf 141302345375905)) (node (lf 3539285) (lf 828753601639006240) (lf 3539285) (lf 3539285))) (node (node (lf 103914386186381) (lf 1026915280154820652) (lf 103914386186381) (lf 103914386186381)) (node (lf 126457260597442) (lf 137999715434504) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630363545429098538) (lf 972881979022753800) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 10469212171) (lf 7969903260431649685546) (lf 10469212171) (lf 10469212171))) (node (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 1130514567211335702) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445854497302812229816) (lf 7453250294686092181516) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 900814488306286616) (lf 1044953874765119568) (lf 900814488306286616) (lf 900814488306286616)))) (node (node (node (lf 4899086345) (lf 8043555121041219354652) (lf 4899086345) (lf 4899086345)) (node (lf 105015642841239) (lf 1035933474525855808) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 138003608895582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375405) (lf 792724803948953622) (lf 3375405) (lf 3375405))) (node (node (lf 47832447000599) (lf 1008900880973856812) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445602264933595545776) (lf 1026943867054456916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848542276) (lf 972859988789870600) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539301) (lf 891809494249029668) (lf 3539301) (lf 3539301))) (node (node (lf 6375596059) (lf 12482723892) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125765) (lf 16443572232) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 127557845057544) (lf 974947) (lf 974947)) (node (lf 918839882200645643) (lf 127557308907600) (lf 918839882200645643) (lf 918839882200645643))) (node (node (lf 1417261) (lf 1008906378532274230) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 1130517866014703642) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 7969903243938975268876) (lf 17249018049) (lf 17249018049)) (lf 7113965592))) (node (node (node (lf 94568470126724) (lf 7527091322972686172188) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576050203) (lf 13422477384) (lf 34638576050203) (lf 34638576050203)) (node (lf 696397) (lf 134706147819630) (lf 696397) (lf 696397)) (node (lf 3162431) (lf 7674728322658879438870) (lf 3162431) (lf 3162431))) (node (node (lf 48930482233365) (lf 8412580083304722071596) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161633475) (lf 125351439925334) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 891802890870751240) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539313) (lf 1044943976207532068) (lf 3539313) (lf 3539313))) (node (node (lf 15033958561) (lf 13690830900) (lf 15033958561) (lf 15033958561)) (node (lf 58829979623499) (lf 1103464382010146836) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 7674512144379207122956) (lf 2056371) (lf 2056371)) (node (lf 119852807913483) (lf 936857586492899398) (lf 119852807913483) (lf 119852807913483))) (node (node (lf 130304007577741) (lf 7527136375461634375738) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860928987282) (lf 1103500666699710496) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326217) (lf 7969714097152671875092) (lf 3326217) (lf 3326217)) (lf 1026926274868150296)))) (node (node (node (node (lf 1335429) (lf 123151745450008) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 12482936890) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348761) (lf 1130525563401519142) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 972874286468104212) (lf 3326231) (lf 3326231))) (node (node (lf 5570207763) (lf 8265060165114212745244) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244511) (lf 1035940071327055948) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288929) (lf 1130534363252768862) (lf 6510288929) (lf 6510288929)) (node (lf 3457353) (lf 936849887898239002) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236557) (lf 1026915279752052780) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 15301689444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 15570698248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 102258473893899) (lf 7305793449980110340134) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 55528894341157) (lf 1035953265466703924) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323595) (lf 1103469879702585366) (lf 130306155323595) (lf 130306155323595)) (node (lf 206716307161176) (lf 1044919785340747788) (lf 206716307161176) (lf 206716307161176)) (node (lf 900805692213133336) (lf 7969930296323065118788) (lf 900805692213133336) (lf 900805692213133336)))) (node (node (node (lf 11074117765) (lf 1117015860944044056) (lf 11074117765) (lf 11074117765)) (node (lf 169328347742228) (lf 112163071557696) (lf 169328347742228) (lf 169328347742228)) (node (lf 103972048137830297584074776) (lf 134702926528574) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211559) (lf 1044953870738587668) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 119857237147676) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389089) (lf 136353133035596) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214162190496) (lf 891794094777597960) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227993) (lf 127555161292832) (lf 3227993) (lf 3227993))) (node (node (lf 103914386137229) (lf 11543593004) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 16845766664) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 972885277557686280) (lf 15906480301) (lf 15906480301)) (node (lf 918828887084204043) (lf 114361558761552) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 19864535076) (lf 918834385179476022) (lf 19864535076) (lf 19864535076)) (node (lf 6376005711) (lf 138004279771158) (lf 6376005711) (lf 6376005711)) (node (lf 2056379) (lf 972874285931233292) (lf 2056379) (lf 2056379)) (lf 1026915279751708696))) (node (node (node (lf 221195) (lf 864776894657495068) (lf 221195) (lf 221195)) (node (lf 9076653869361651925142) (lf 918844280784126024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 138004682637422) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522861) (lf 7969759134248457289750) (lf 3522861) (lf 3522861))) (node (node (lf 12215050386) (lf 819749695819005996) (lf 12215050386) (lf 12215050386)) (node (lf 9445602263833815416992) (lf 1035953265466703956) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474425541) (lf 765696601867108360) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457383) (lf 127555161325604) (lf 3457383) (lf 3457383))) (node (node (lf 1318945) (lf 1035933474257109044) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 1130484879725854732) (lf 128107668906183) (lf 128107668906183)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987)) (node (lf 109956800512011) (lf 891817192172601406) (lf 109956800512011) (lf 109956800512011))) (node (node (lf 1351104630041640972) (lf 12214517814) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123159329734856) (lf 1130534358689366042) (lf 123159329734856) (lf 123159329734856)) (node (lf 3187075) (lf 6124994653782087483412) (lf 3187075) (lf 3187075)) (lf 100061329932312))) (node (node (node (lf 918828892453707908) (lf 100066027552796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015911276699) (lf 9150593976835685220424) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1130514569895690302) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408193) (lf 1044953870872805398) (lf 3408193) (lf 3408193))) (node (node (lf 10330573015638421438472) (lf 109962706092076) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55530505183301) (lf 8412724223781565628506) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 101166210138120) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539315) (lf 1071984265669754916) (lf 3539315) (lf 3539315))) (node (node (lf 11208532131) (lf 125351037141044) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1103472078591655956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 8781316788803793485836) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119852807929867) (lf 936859785516154954) (lf 119852807929867) (lf 119852807929867))) (node (node (lf 8707709976289488486564) (lf 7527172404258653405242) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 1130494776941264932) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 828752501322055700) (lf 3260685) (lf 3260685)) (lf 109956800512024)))) (node (node (node (node (lf 1597603) (lf 136347495596056) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 138000521838634) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 891813891221798932) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 1432179870104207390) (lf 8412697194487219961932) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 141302345490649) (lf 720652908340805640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293515) (lf 1044949473094664218) (lf 3293515) (lf 3293515))) (node (node (lf 18143888187405) (lf 8265123224305089069100) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 16643981418) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 111063023042568) (lf 136904835915977) (lf 136904835915977)) (node (lf 125351036649483) (lf 7969930279830390702118) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 125355869642914) (lf 868404) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775456441) (lf 7453205258689818394636) (lf 136905775456441) (lf 136905775456441)) (node (lf 981870486713761816) (lf 8781623064364780814404) (lf 981870486713761816) (lf 981870486713761816)))) (node (node (node (lf 13221798021) (lf 126450951569432) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091763) (lf 12885590080) (lf 105015777091763) (lf 105015777091763)) (node (lf 15034163400) (lf 134703463399494) (lf 15034163400) (lf 15034163400)) (node (lf 3408169) (lf 828750302432985110) (lf 3408169) (lf 3408169))) (node (node (lf 85771907383428) (lf 10469851164) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171377) (lf 126450683002964) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 720658405899026440) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 999900283084193824) (lf 3277151) (lf 3277151))) (node (node (lf 846763051944411276) (lf 918834384642424884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453641) (lf 138001863180296) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960527) (lf 972886377069330440) (lf 7449960527) (lf 7449960527)) (node (lf 11543085067) (lf 936853187909517374) (lf 11543085067) (lf 11543085067))) (node (node (lf 58827831877675) (lf 100061330178102) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1130494776270176282) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 936849886958714892) (lf 2105589) (lf 2105589)) (lf 102258474123288))) (node (node (node (lf 42334217805837) (lf 85767678754844) (lf 42334217805837) (lf 42334217805837)) (node (lf 136902151184567) (lf 109956934828104) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 138001998348358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473717) (lf 972874286602321942) (lf 3473717) (lf 3473717))) (node (node (lf 12215050386) (lf 819749697295401004) (lf 12215050386) (lf 12215050386)) (node (lf 5033746499) (lf 136347495776340) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 747685501624123400) (lf 130307766132933) (lf 130307766132933)) (node (lf 3285391) (lf 972878685588357156) (lf 3285391) (lf 3285391))) (node (node (lf 87045020344130017658339344) (lf 981894675969933364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107668971721) (lf 134701986709516) (lf 128107668971721) (lf 128107668971721)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251)) (node (lf 13422362635) (lf 127556101013566) (lf 13422362635) (lf 13422362635))) (node (node (lf 130304007577771) (lf 8412724203990356328502) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034097864) (lf 1130496975696117792) (lf 15034097864) (lf 15034097864)) (node (lf 3449251) (lf 1044917586854330388) (lf 3449251) (lf 3449251)) (lf 12214255640))) (node (node (node (lf 647199) (lf 837755298369716252) (lf 647199) (lf 647199)) (node (lf 9224227824150619963546) (lf 126457259802696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393488019486) (lf 134705745264708) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 7231862351899992031258) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 9150503889449974857772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1035947768177016922) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 127554489204744) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 936845490657034278) (lf 3424633) (lf 3424633))) (node (node (lf 11476983971) (lf 688180) (lf 11476983971) (lf 11476983971)) (node (lf 13691871426) (lf 134701986775060) (lf 13691871426) (lf 13691871426)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479)) (node (lf 119853881704459) (lf 127557845844056) (lf 119853881704459) (lf 119853881704459))) (node (node (lf 8707709976289488437388) (lf 109963645616186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 138001058660388) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7969732111551181389844) (lf 3244303) (lf 3244303)) (lf 109958276907032))))) (node (node (node (node (node (lf 155659) (lf 1008918473160097816) (lf 155659) (lf 155659)) (node (lf 1400999) (lf 112162668904506) (lf 1400999) (lf 1400999)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7969741118750436147220) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 1026932871938080844) (lf 12685107357) (lf 12685107357)) (node (lf 1835231) (lf 134705745281094) (lf 1835231) (lf 1835231)) (node (lf 3211591) (lf 7674611231267590848538) (lf 3211591) (lf 3211591))) (node (node (lf 120409073885339) (lf 1026915279752036396) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840344261) (lf 9150612004428334268512) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 1071950177184858120) (lf 135805324288199) (lf 135805324288199)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))) (node (node (lf 8338730055520019054755) (lf 136347495612468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 1130507970007253012) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791)) (node (lf 868363) (lf 7674737355146901635140) (lf 868363) (lf 868363)))) (node (node (node (lf 2483101701) (lf 126450683002904) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 12483117114) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 1130514568553513002) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326235) (lf 7674728321559367811092) (lf 3326235) (lf 3326235))) (node (node (lf 14161207443) (lf 1035913683047972892) (lf 14161207443) (lf 14161207443)) (node (lf 105565935583414) (lf 1008918473831350348) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345441489) (lf 675621309442588680) (lf 141302345441489) (lf 141302345441489)) (node (lf 3342673) (lf 7969732118148251156512) (lf 3342673) (lf 3342673))) (node (node (lf 103914654638235) (lf 8412724198492798189612) (lf 103914654638235) (lf 103914654638235)) (node (lf 98531217821735768159698950) (lf 137999044263944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080077512) (lf 130854232637448) (lf 136355080077512) (lf 136355080077512)) (node (lf 85767544340491) (lf 972874287944499242) (lf 85767544340491) (lf 85767544340491))) (node (node (lf 1368103) (lf 7379562420672666271798) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 138001058545686) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835801273) (lf 7674593209172499939340) (lf 136904835801273) (lf 136904835801273)) (node (lf 10469212184) (lf 8781623065464292442182) (lf 10469212184) (lf 10469212184)))) (node (node (node (lf 1677795333) (lf 7084324429206577840156) (lf 1677795333) (lf 1677795333)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087579) (lf 138002669371472) (lf 6376087579) (lf 6376087579)) (node (lf 3195179) (lf 7674584207470803320854) (lf 3195179) (lf 3195179))) (node (node (lf 10470203524) (lf 900814488306352172) (lf 10470203524) (lf 10470203524)) (node (lf 141300197695649) (lf 1026940568519524436) (lf 141300197695649) (lf 141300197695649)) (node (lf 1035953273856082082) (lf 101165136265224) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424613) (lf 792727003911766052) (lf 3424613) (lf 3424613))) (node (node (lf 6375612447) (lf 12214255668) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852041) (lf 134704670638088) (lf 48933703852041) (lf 48933703852041)) (node (lf 3014766) (lf 127556905418760) (lf 3014766) (lf 3014766)) (node (lf 102260219002891) (lf 972886382975057990) (lf 102260219002891) (lf 102260219002891))) (node (node (lf 102815948431523) (lf 1116992771199762486) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 1130511268944838682) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 8191246158425383026700) (lf 1941693) (lf 1941693)) (lf 123151745187864))) (node (node (node (lf 112710479093893) (lf 1116978477548339228) (lf 112710479093893) (lf 112710479093893)) (node (lf 136352328261814) (lf 1008916274136924232) (lf 136352328261814) (lf 136352328261814)) (node (lf 794709) (lf 138003206307928) (lf 794709) (lf 794709)) (node (lf 3391803) (lf 972878684648833046) (lf 3391803) (lf 3391803))) (node (node (lf 48930482233367) (lf 8412553061706957799468) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 1117015860944044118) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 96768029392904) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3441009) (lf 1044942876695887908) (lf 3441009) (lf 3441009))) (node (node (lf 12886220956) (lf 112155958018100) (lf 12886220956) (lf 12886220956)) (node (lf 1044953874766045382) (lf 1103500665357533196) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603)) (node (lf 112157300195339) (lf 999906881764573252) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 97318390243469) (lf 12214681654) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1130507970812559392) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 828750302298767380) (lf 3211529) (lf 3211529)) (lf 12482723864)))) (node (node (node (node (lf 548899) (lf 13690830872) (lf 548899) (lf 548899)) (node (lf 1958055) (lf 1035930175722389562) (lf 1958055) (lf 1958055)) (node (lf 48934106603545) (lf 138001058676774) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 7969759133148945661972) (lf 3227927) (lf 3227927))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 864795044787617948) (lf 13690896460) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018337) (lf 1130525566220091472) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 936845489851727898) (lf 3342663) (lf 3342663))) (node (node (lf 119859250946194) (lf 11543412780) (lf 119859250946194) (lf 119859250946194)) (node (lf 1026932878649893058) (lf 136354475212896) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394278) (lf 111062486171656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 85763786211335) (lf 999900283486847014) (lf 85763786211335) (lf 85763786211335))) (node (node (lf 3557138469) (lf 14630469684) (lf 3557138469) (lf 3557138469)) (node (lf 44535388872717) (lf 1103500665894404116) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929)) (node (lf 819740897712504856) (lf 7674755369545411149892) (lf 819740897712504856) (lf 819740897712504856)))) (node (node (node (lf 4630618117) (lf 119853881704472) (lf 4630618117) (lf 4630618117)) (node (lf 169328347856932) (lf 918839882737614912) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426767385) (lf 1130534359763107882) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 7969930269934786052116) (lf 3277089) (lf 3277089))) (node (node (lf 29139004497941) (lf 981870486714236956) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475368992) (lf 125358016593996) (lf 21475368992) (lf 21475368992)) (node (lf 1153045214564909264) (lf 747678904554258440) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359063) (lf 7969741125347505913888) (lf 3359063) (lf 3359063))) (node (node (lf 88521223348365) (lf 9150611975841031946284) (lf 88521223348365) (lf 88521223348365)) (node (lf 15436677319) (lf 137999849668616) (lf 15436677319) (lf 15436677319)) (node (lf 1630361895557480490) (lf 891820483057057800) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94561490010123) (lf 104465954111550) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 15503646887) (lf 900819986669961270) (lf 15503646887) (lf 15503646887)) (node (lf 1062963875027648652) (lf 1103500666028621846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9187586568371679461560) (lf 8191120057635816423436) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 918828887084204056) (lf 1044957173300052048) (lf 918828887084204056) (lf 918828887084204056)))) (node (node (node (lf 4899151881) (lf 8412490002516081475612) (lf 4899151881) (lf 4899151881)) (node (lf 135802505322647) (lf 126456722931776) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 16443572400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 828753600967917590) (lf 3391789) (lf 3391789))) (node (node (lf 84022336846697872777953286) (lf 1116987273641361452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9445602264933595545760) (lf 123152416637012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 195719848542244) (lf 127553415331848) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 909823892758544420) (lf 3359079) (lf 3359079))) (node (node (lf 4228112407) (lf 918839882200645684) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147973) (lf 16846225416) (lf 128106595147973) (lf 128106595147973)) (node (lf 974899) (lf 1071975465952673800) (lf 974899) (lf 974899)) (node (lf 1026926274868150283) (lf 1071975470382039128) (lf 1026926274868150283) (lf 1026926274868150283))) (node (node (lf 24741897609229) (lf 1026920777310191670) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 1130522264061280282) (lf 5436416017) (lf 5436416017)) (node (lf 17248821441) (lf 8781650055176219508748) (lf 17248821441) (lf 17248821441)) (lf 136347495333912))) (node (node (node (lf 112160656171140) (lf 819740899725983772) (lf 112160656171140) (lf 112160656171140)) (node (lf 1414164371814629418) (lf 981894677043822664) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 696349) (lf 138004682702958) (lf 696349) (lf 696349)) (node (lf 3309887) (lf 7969876227838769135638) (lf 3309887) (lf 3309887))) (node (node (lf 48929945329673) (lf 900814489246040108) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 15301640278) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 936838887815544840) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 1044946175230820388) (lf 3359091) (lf 3359091))) (node (node (lf 123158188531868) (lf 5772050484) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979607107) (lf 1130488178797658132) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795)) (node (lf 125351037141003) (lf 972886383511928902) (lf 125351037141003) (lf 125351037141003))) (node (node (lf 103915460010125) (lf 864793388674187322) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933445) (lf 1130522264463933472) (lf 5704933445) (lf 5704933445)) (node (lf 3178765) (lf 1044923084412551188) (lf 3178765) (lf 3178765)) (lf 105560230330392)))) (node (node (node (node (lf 1597573) (lf 125351037141016) (lf 1597573) (lf 1597573)) (node (lf 12886352044) (lf 12482953274) (lf 12886352044) (lf 12886352044)) (node (lf 66526426882121) (lf 134705745018918) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408153) (lf 127555161194516) (lf 3408153) (lf 3408153))) (node (node (lf 1812127763) (lf 8412634117704157593628) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211743) (lf 112157300277324) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510223393) (lf 138004683096174) (lf 6510223393) (lf 6510223393)) (node (lf 3162443) (lf 972878684917268506) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 1035922479141011500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 136354743648356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 104465953177608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 109955994812427) (lf 7674728331454972461094) (lf 109955994812427) (lf 109955994812427))) (node (node (lf 125905692565667) (lf 1117018059967332404) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 1130491477466808342) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924184) (lf 8781343810401557757964) (lf 25233924184) (lf 25233924184)) (node (lf 918820090991050776) (lf 1044949475913236548) (lf 918820090991050776) (lf 918820090991050776)))) (node (node (node (lf 13221601413) (lf 15033171992) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1026926274868314176) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297449857048) (lf 138001461411902) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227943) (lf 6272586621870053474326) (lf 3227943) (lf 3227943))) (node (node (lf 83417800140907063963435012) (lf 123155772080156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 141300197744825) (lf 119852807929940) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 936830091722391560) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 855785095008075808) (lf 3277145) (lf 3277145))) (node (node (lf 720662262378037388) (lf 136350985551916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 16443179016) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307430383788) (lf 127556502716424) (lf 130307430383788) (lf 130307430383788)) (node (lf 94563637493771) (lf 118759605272664) (lf 94563637493771) (lf 94563637493771))) (node (node (lf 162730271342600) (lf 918834385313693750) (lf 162730271342600) (lf 162730271342600)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (node (lf 2105595) (lf 127555161128972) (lf 2105595) (lf 2105595)) (lf 94565113888792))) (node (node (node (lf 352267) (lf 900805692213329948) (lf 352267) (lf 352267)) (node (lf 9076626847213796245654) (lf 918844282260521032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 138001461477438) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375413) (lf 8781415873493153955862) (lf 3375413) (lf 3375413))) (node (node (lf 1237138) (lf 819749695953223724) (lf 1237138) (lf 1237138)) (node (lf 1597507) (lf 1117018059967332436) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 101165404733448) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359083) (lf 855785095276511268) (lf 3359083) (lf 3359083))) (node (node (lf 35736342732825) (lf 12885426228) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013061) (lf 1130488178260787212) (lf 119311039013061) (lf 119311039013061)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 981894675969933323) (lf 936853188446388286) (lf 981894675969933323) (lf 981894675969933323))) (node (node (lf 164929764360204) (lf 981884781439172662) (lf 164929764360204) (lf 164929764360204)) (node (lf 123159329734856) (lf 1103472079396962336) (lf 123159329734856) (lf 123159329734856)) (node (lf 3195139) (lf 792716007721582612) (lf 3195139) (lf 3195139)) (lf 981884780365135896))) (node (node (node (lf 253969) (lf 7379535384781250838556) (lf 253969) (lf 253969)) (node (lf 102816351084699) (lf 123158724870216) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756520526) (lf 1130525565012131902) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440961) (lf 7231844337501482516506) (lf 3440961) (lf 3440961))) (node (node (lf 1269787) (lf 918828887621337132) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 9150593986731289870426) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 882796790993436680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 126450682986548) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1130493676355878932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 6124994649384040972300) (lf 2040053) (lf 2040053)) (node (lf 126450683002891) (lf 972891881070067792) (lf 126450683002891) (lf 126450683002891))) (node (node (lf 8707655931444491223180) (lf 900822185693216826) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704818709) (lf 134701986906148) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 7010501419716539875348) (lf 3326221) (lf 3326221)) (lf 109956934729752)))) (node (node (node (node (lf 106663500726404) (lf 688152) (lf 106663500726404) (lf 106663500726404)) (node (lf 3557187603) (lf 9150593969139103825978) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 138001058709546) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 936849887495585812) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 85767679016988) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405495) (lf 981896876067078220) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179297) (lf 96766418583560) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342667) (lf 792723705108398112) (lf 3342667) (lf 3342667))) (node (node (lf 2214830101) (lf 8486484153190006341676) (lf 2214830101) (lf 2214830101)) (node (lf 56630687883331) (lf 134700106678280) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835899593) (lf 114361557975048) (lf 136904835899593) (lf 136904835899593)) (node (lf 7113736203) (lf 1044949473899970598) (lf 7113736203) (lf 7113736203))) (node (node (lf 1026915284114751620) (lf 16643981364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 1130496975025029142) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905775325369) (lf 7969714092754625363980) (lf 136905775325369) (lf 136905775325369)) (node (lf 1026906483658555416) (lf 1044957172494745668) (lf 1026906483658555416) (lf 1026906483658555416)))) (node (node (node (lf 73735) (lf 15435874328) (lf 73735) (lf 73735)) (node (lf 101717107957927) (lf 1035933474257289280) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644833497) (lf 138001998282822) (lf 16644833497) (lf 16644833497)) (node (lf 3424553) (lf 7969714098252183502870) (lf 3424553) (lf 3424553))) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171361) (lf 7114244180) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 738672804676943880) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 1044942876427452448) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413179532) (lf 100061195714612) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 48933166964745) (lf 134703462531080) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927759) (lf 127556636950536) (lf 7449927759) (lf 7449927759)) (node (lf 5637570571) (lf 891820490170613828) (lf 5637570571) (lf 5637570571))) (node (node (lf 10994520700901422022666) (lf 981884780365381686) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6375989319) (lf 1130496975293464602) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 972878683977744396) (lf 2105581) (lf 2105581)) (lf 109955995041816))) (node (node (node (lf 80999653353768227677749252) (lf 981870486713958428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886417590) (lf 1008916274136907848) (lf 12886417590) (lf 12886417590)) (node (lf 794715) (lf 138002266783818) (lf 794715) (lf 794715)) (node (lf 3506485) (lf 127555161210902) (lf 3506485) (lf 3506485))) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 868436) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 96767760924680) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309935) (lf 127555698196516) (lf 3309935) (lf 3309935))) (node (node (lf 87046200935750735069642768) (lf 1008916274136809524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8560262142083443769540) (lf 138000521592844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007219) (lf 6272559594774731063308) (lf 2007219) (lf 2007219)) (node (lf 112155823800331) (lf 891820490707484740) (lf 112155823800331) (lf 112155823800331))) (node (node (lf 95119232770189) (lf 1008906379203444790) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 134701986873376) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7231817312605183361044) (lf 3482023) (lf 3482023)) (lf 102260219002904))) (node (node (node (lf 9961593097067841011718) (lf 102265050841116) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9224218816401005428890) (lf 13422641224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913148743045081579550) (lf 138004280148036) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178821) (lf 828753601236353050) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957989897477251082) (lf 112161729380396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681115943860034904068) (lf 126458467762266) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643239) (lf 96768432095240) (lf 128108608643239) (lf 128108608643239)) (node (lf 3449251) (lf 972874287676063782) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 119852807929908) (lf 12013854883) (lf 12013854883)) (node (lf 14631403723) (lf 138000521658388) (lf 14631403723) (lf 14631403723)) (node (lf 8121147447) (lf 7305586270103599759372) (lf 8121147447) (lf 8121147447)) (node (lf 14630469643) (lf 1071975470918910040) (lf 14630469643) (lf 14630469643))) (node (node (lf 1450155) (lf 918836584202731578) (lf 1450155) (lf 1450155)) (node (lf 48934106488855) (lf 1103486373316771876) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 1044925283435839508) (lf 3260687) (lf 3260687)) (lf 1117002666804314136))))))
set_option maxRecDepth 524288 in
private def p26850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6a5fcd0a916f52f6e01c866e973705dc84d4b778b1e18942f881b316ee2f6407290a9173517c60d980470096427c5fc85f1186e0ad413445f1807e2f6c5bf80e1174606942f88bc0a1630e3c43c45f181220a442da826904ca0aa411b85f116be429484e829b214702c405789488be3052c0488055052216d408b829b213a05dc0e581cd0416017c62a85f12076428a14dc14b00aa0a6a5edc29117b51a0e37b8682a15f05dc0fc50ad83fe301a312c6250406302a809c09b202518963128c0f0b1e2f6e8548bdaa1570b4413450a98136035a347c6710d1d2f6e2b6856104b60992337c09b01851896607858f17b50a6e14d80fb0cde1afc31250a79ffe41f25edcb7901d62f6c84f8c0aa14b00d40ef81770335428e38490a18bf601fa812c26d00fe409407d509f858609a284ecc1d04da30da817c5b5205d426e2da81d903952e5e0708b96a133090c1684bb196522ec284bc03f0102017c02890958bd217ca849c20104b5424602b81bea11f06d432087008cb31c2c32c508b9ff2027409f50818cf6165c33e8704a0e716cc829cb0308c22b7a333c70b0ccd2fd681a862c972f03ac5cb4bb581ca2fd45da5001843a40025fac5a704d117de35386710bed2f3e16f8328972700e4061486583ce414a3e6cb930f9a25e4058886497272e4c05780b311512e4e40d80b50f4519962dd8b9302aa2f3c3328139117a41cc5b746658cca2f3c5c989e7034a2fd42db85bb14a24204148815505a208045ce908b173606cc5924bf58b6e16ec5289081052205541688239040205542dd85b30b6a043409f8b03133a422c5fa818f126a01ac2318ab297a71974320c6eb0c812e4e3328a5121020a442dd85b713ce2e4c1688bb9034a2e5c11c820117b52e4e5e7866514a242045e9866514a242045c981a51082423c1618b3901c24212847cba301c22cd25c9c84101b62bcc0668b92a0e7267405a8ade97a72e0c1618b7e979f41cc5e74b2996522e5c0788b24965303a40738b2897632ec45f780e516912f3e5138b9310822c9c0748bc3179e2f4c2d38264944f026c06c45e18bc21aaa332c665144d42362da82b3054d199633289e6a11716cc2da810f021a16ec00c8013013a066c0f3813ea1130d4c1ec4665844209c4332870d0cae2674420823101662b7a843c0e901c62c8237ec6ff0df91806300807ea10b2e9c0d28bc2a10708741184a518552294451350818b6a27cc528c9e70526294283fc2ab0bc7178c332507d843a08ba83dcc75077a31ea83cc5b5039641de00c8ff88c0f181c38485e6a0eb2efc2948bca96972d2c5935073813a3fe25b9cb7320e62d540898b56a0e7047408a8b6e96e72dcc5dc811716b119163838644a0e316cc6138feb184941be0b984f3035541b637b8636a0d7038406750698c5a17a637b85e8a0cf16cc5a18feb16814196020807f2066034a831c5b30802122460a50618e1a199282fc4a902d941761178fff0b25196632c822ea0b7304c2798c82a0b31c242f850578b662ef45e584f31fd62f2280ac557202a1b0a82ac53b1605414e01a806ca0a318d4827c7090c8d41360b282d4a09716d45125049877a0f0464145d98bb2411e2fe807ea08b01fc19185fd20871bdc34450418b6618ea81fc5b3091140f68168be0a07716cc1de83c12073310c7f58c3ea06f3fac6425031a06201fa81ac6f70c1d40ce30786f70bf940c62ff8fe1019d401e09790068c171c1c305500b80fe402c2f246238dba188a817c243054d40b609290208c671c1c3195029840640a2815c7090c3d40a62dd85b9204f08240fc46858e0e1a122eac3b3008a053403f85f90bfa17542ec86a10d120f4423a8320a04b187c811c7090bf518a6314815ea04316d42d9810ca03f16ec2db85b5054e407610182d4a037184436e8638a03318ac80bc7090c0d405638686ee8c770e5c1bf45db8bb618ea36cc70b0db1404e12280d4a02318ec03f85db0c0106962da85b3201906760ce80150349403e2448c94a01b028c087500b8e0e17e2804c111022604545c88b6b200f00cc03650058b660efc1dd8c891fd63232374c20318a9177e2ef86e8a007005c00e819a9ff316d42d9810e8e073fe4332418182fe06042ba45e18bc21c0a800c2311fff1bec7fec70b0cb1177637e85dd0cee0aaa339c5890aee173412e85ac8bc7178c3394ffb82ee067e01a819e8cc71c343314ff98e1a195a493c92708ce241a7d3c411063a3e9a11dc0cd0475186e2f0861a9fef013c20c8ccc9feb059425a46af8e1a1aba32dc6ff0cb5131e00c801b098d3fce009801b06213fc60bc81771fcd3fbe13d82091fcd3fb6173837a9fd70b9c1c145b18b9616c27f4c0bd0032068213fc5b5050a09fa7f3c5b504fd19b6383866c9fcb0a242e44fe3867634fa7f0c6dd0c213f7e1958fdd89fa141c2ba4fdb82f205ec2ba4fd98b52161c1984fd781420fb27eac5870b5d3f4e00d80c48d731c1c35c4fd18aee16c27e7c4a307b9289e2da8a26895b12b42e444a1894217225a5cb4308962d2a7e6c16702d2173c2e44fc585c23f127e5c34b1f930b7c1954fc7894612127e2c39306f5157629a856b0aba3f0e14685c89f830a2c2e44fbf8b26133c7dec6fb0d8b1c2c3624fbb8a6a17227dcc0a1015604e27dbc57d083616527dac57f0b293ece2ca854f045d09be110829304dd) (q (ReplayFast.packedGroup 6 0xe0238625088e16cc61b8c3f078e3fac1038c43207e31340a58055007e01fc2ff86dd0d7a17ec38486990bf21c1c2f281bf088e11ec1e683cb00060dc25bbcba70a85189602384470b6615a42b0831b037e175410686e90a2e2f8460545d58baa081c2238047078d175602381bf088e0c6c2b085690a2e16cc6058be118a906fe108811b8b66046c23f8055007e011c03f85fb0e12187c0dd8447213a04040468097037d11fe023820b18390f1e2d985b5213a2872192cc4d08022e8a0dfc0d71745011e10080468237122408d415985ba0dda05fc03b017d046e0a5814d18ed03fe1d9903f078d011e10184470b66011c08d820520f603fc5cd411b808e16cc08d848918ed046e023844700aa00fc2d9814d040a301403f85fb0e12187c34c80ff18e63fac63a81ff184214a41bb8375001a11c407e40ff980a30442d985690ac20c6c60a4047888e16cc02384890b6608143248c9507820ef45dc8c00808f40fc22385b30b6a0c940a58055007e0564102807f0bfe1b7435e85fb0e121a642fc87070bca111c2d985b501fe2f9c18d847f0c4a052c102844708f6122c0ff8c29008e0ccc1ee40478916111c02a800306e20e141ed40038b6629c401f85690ac20b5c001833100a2143c28e8047160903fe22385b30ad2158428b8c0117c217ec38486470c3e052c22380550baa09b40b980ff020206fc5f28091039a2e4408d900716d50c7e34383138e121a620acd03f078a111c02a803f0b660c7c1e3815918ee3044639814d1fd631d41028c0500fe17ec384861f0d320c4c5f843c78b660ed41d88b9682b30c7c22385b30b6a08146008159064b287413690ac82b316cc02a814b007e01fc22385b502b20c945f385ff0dba1af42fd87090d32052c2238055078d0c9619982d7065105662d984470b6a05645f385b30bfe1b7435e85fb0e121a640a5844700aa11fc23d8a71091a07fc8388c2b06e20d341c38c2282b317ec384861f0bf21c1c2f2814b088e015401f8003001a014408080fd036609b40888b77064a0562600c5b30ad21584644851720aa2bfa5f8c37713f307fc61043138b663fac63a844700aa16e416b800d05b603f463881b3022231e4600834f09c200f443283ab06250f1e23f847b078e0dc4312c1ff20e111fe0ff8c2c864b0b0c0b34159878a16cc2db84b30c4a056457c431f888e16cc2b485610636081428b831f18222f84602431f840a0cf41d9844700aa00fc2d9814b00fe17f42ff86f70dba1a2435e8325063e0e0c00d81ff01ae11fa18fc5fd0dee1a242fd87090d32158418d85690a2e0ecc2238055063e2fc44fc905b09e60ddc85649f98766111c2b0831b0ad2145c18f85fb0e121a6419e80550b6616d464a8c8d0baa0fec1b8826d19260e1c64b89f906b6320218fc5b3063e2bfa192c31b06420c9416b82dd13e6416c6464c158a2e2f862798afe96d308446024b5f80fe40cc06849f38b660e0a43bc5b307060b84242837f04da081462390411f8e0f4c2dd80f7027616d461d8b5f17c20ce443b463786860f42223d03f088d17566178207183206cc4f944478baa111c60f8c570c6e31dc1018c4c8c6f2da402a814b0c6d2da6040808916d118de62685b31fd6325464283c1007e01fc2fe86f70c6e080464a8c85007e30540b984f3035608dc11c80db1765315e2238c2d03fe313260fc4470892322a602c6e918f52fe601180628bab17541028c4c8bb30ec401f82dd0bb12fc601f85d9867a0c8a2eac5d5040a112c0a680550b662fc47f5837f20820e4c1c182d717fa150c2778c3f007e0efc2ec8bf897fb02045af4bf9807e1a24191833918752fc61028c428bab081422585b318863fac1bf8383070a0b5c6238c3f00aa022419e85d497df12a41ee4be9992a10045db4b6996d24104647436f86de0dda5f3c26d14392f965f98c7b201209b40e68101001606fa301c60300fd11fe2d985b5143a09b45cf8c2d080211fa5edc0e101a12f6601f80e501a12f0e839907517a90dde2948376977717a43524877822a21da1b7c26d001a003c080836f03852ee67f58c8a976b412464483b919192ea62fc807e974f31442818c3e97373fac6394b97a06e322a5c3cb9b03662eea5bbcc1f17362ff2378c70b0de2155a5b9c35107b92dbe16f831096b300e405e4a5185261f9a4f9cc2f17363012324c3c3200918965ee8b9b17b117c661b82391745091681a8620808f16cc2b685610b6a013c02580470c4a06cc1228bfd186631ac5cd8c1f0406081462b825318de17c45d3908501aa09b400c801300360e0c62f819b0a52085452889f28be305cc01f823901c203a40728b8318ce2f942f88bc3024640822f8c14f00ae16d404b826d13420d6c1ae835518b6318c62e82d90766004403f90230bad0a6e35f8648848b18942c785bb0b6e17c41228be101d603945bf8ba3202642aa122c58f0c4a17c40d9829b16b230045ec824516dd2d665ac80eb16de2dcc122c24521192dce5ed8b8696df03945d88ba905662ed25accbe7056609a214dc58f0c4a17c40d9804f0b7616e42da829b015a03bc0758b9717de2fc45ec81a5173604e45dc8bdd10ca09b45ac8b7310ee0d6c1ae8be9075e42c45f5429b8b1e09a45bb858f0c4a17c413282a917360a442dd856d0ac208dc12d81a517f22f6c5b7813904da219406b8b73011a) (ReplayFast.packedGroup 6 0x1b2637586c88baf1c342eb46d78e1a1b5a367c70d0d9d19c633886e08d4f19c435346bf8d7e1b7a35ec6dd0d791ade36e86b68c5f1b7431740118e120042340c7090d01155e37a85568ddf1bcc2ab45d78dde155a008c5d70021174e2e980109433050450c45b18aee16c25a1c5771fa9139e2bc84e684f716d413d45a98aee16a222bc5b308ad11662d9845888b716cc22d44558b661152272c57909c913b62bc84ec89d315e427444eb8af213aa2d5c5770b5516be2bb85ae8b5b15dc2d642818b6a0a0213ec5b504f909e62da827888bb16cc22e4b4186d6187a59ec00320cd2cee17383289673000c5a44b3580062d12598c00316812cbe0018b3c965b000c5974b2780062cb2592c00316492c860018b2095fb14c42e44a1b81e2057a50cc0550122044c07d49f98cba194e3758652923f14d414481f490ef14d40fa47778b9e0a247dd469f8a6a0e9a344cfcd0512059a332c4a902dd192601980bc8c8f04bc01980c68c73127c0b442d3893e121a165c2d30b820b2a312c6710d3d187e10181a48c3b17bc308c7070c3906960d285d488ff023c06f80ce834b08040d2437580062ce20d2c375034a15b42b0825b08fd183e0c98fbe88ff03dc3328003168608145a8852908fd17fe12380d48bfb007418b45fb82ea06822fcc003169d17c60018b4280ff17fc03f437586ea17560018b3488ff07fc598447b800608e4592444780062d421e3c003164d0dde0018b3a86eb07fc07f82051786000c2d985b516762d0c5a8826d0a52286c81f8b4a81ff2cc4001c0030b6616d41b78374800741cc07f80030412084423d4375878e03fe101800386ee30dc1bb800301fd0dbe087832580360e0a001c00313e6006c7fc8bc081ff41cc22380ff040e21dc0d2861f088e03fc10388770b6616d4087809d00360ddc2fd81a5064a00fc1b78c83175a2e2c613802501c2015c1ba807f0c9212246454375807e17e438385e506e90dbe22380ff040e21dc2d985b5021e027400d83770bf60694192803f00b20dbc03f83bb077a403a1b7d073040e175401f85f90e0e17941b78529184a2dec01280e106eb0144199832886df17e438385e5007e2e44644802501c201441998c970a160cb207fc0030b6603fc1bb832506ea111c1bb83c706de01642d985b5021e027404685fb034a00fc03f85fd0dee183c01f8ba316fe11fc6054325888e0ddc8398325040e11ea2eac5d5176d11ee6218c1d0a523152192c6250b6612242238377078e06942fd85b30b6a043c046809d06362ed401f847b00fe17f437b860f0c22111c1bb83c7034a16cc2da810f011a17ec18d8bb5064911ee2b0831b0ad2145c02c8c8d175a322c82d84010eed0c9662185f117460c9402c9064888f0ddc5bb820f088e18941bb85fb041611ec6214625800616cc07fc48901fd17ee043903d17f911ee16e83b900b216cc2da810f013a02340d2803f00fe17ec2fe87090dee175c3078c1d08f618465ce8b7920c62f6a23dc5b30b6a043c04e808d007e05cc008802516fd111e1bb83c780062f021bbc00320e616cc2da820506ee2f14602810f00360f1c294838318e90f1e4fc83778402000c2d985b506ee0f1c7f583831792006c08743c786ee08142d98647091207fc2d985b5021e027404681a5000641cc01f80ff078e111c8388c13175a2e2c0b9823901c2033c30886dd0c7214ec0d544478b6616d4087809d011a0694839803f00b20ef42948c0716f62e7c0708239019e184436e85ff00fe021c0408bdd205a2d6a1e3c00301fe16cc2da810f013a02340d2803f185e325431280570c92184436e85ff08f601fa1bbc5b30912158410285690636145c001803f0b6603fc1e3836b0706006c16b82e11ff22f1c5ea905706720f0419187850d121bdc2fe807f01020ddc8208b56878f158410285690636145c839856d176a247c0d2825b03fe0f1c02b8a190a52416c6458447175928662d985b5021e02340d2800301fe2edc5f48c190472419423dc087010211ea48fc1ff10ef000c5e1469980ae4192223c40115e10f1e2b085690636145c22383c68c8f000c8398bd5177a2e1c83a4625807e2edc5c8847f1831187e0a78bb7175a17562948b9e88ff08e4835447b97e640b45b54447985e13cc60343c7980e2e7c11c89e486ef000c043808101122fac5b2902d1799046e34285e481ff053c0a98bb3034a2f42023c6ed0cfa19ec1574003888e000c2d9804b1065000e02380ff06de046c07f804706de011c61b837701fe000c1ba83bb078d000e07f8003008e0ee41df8c4310ee31321bbc0ff008e11fc1b7d03b18a906fe1a9850b065d03fe0018047088e16cc62380ff037e31541b78c3f06ea082460e852918a20d4c537804f105d0dbe1068c0b18aa16ec2d985690ac216e42da831b09e6145c57e8a1906ee06ec29481bd1886247c82081f882370a4429c8b6881ff000c0238c47088e015401f8c370296046c62a807f0bf617fc38486dd0c3e191c34c86bd0baa30fc1ba80ff040e0dbc60e40ff986e31540a58447207e313423d848b0b662c0c2b4856107ba14ec1a9850f15fd000e07f800286eb16cc81c40038c4a011c0df80030dd230fc02a803f06ea01fc0a683c7a07e31321bac5fb0e121a641ba8377841230721bac5b31fd6310c22380550a520ddc1ba82db079230ec628834f14dd))) (q (q (ReplayFast.packedGroup 6 0x17862f08596a1bf0a1c08550dd867e0cf47d64d439faa134a652cd430716329286dc107044609ea802d00521053e967d183471f4943662c885d70df1435e32e8641036d435625e84e6a1a7149c29284bd09d543461898634a19f12dc26645159ffa08d2288c5150ac6144275cc1b31bf5398e73180e51d71433619c8f62973b04745ce50cb8a6a01ac1d7500185ba0dc2669c6590df532a60c9907c993b40042cb4c9b993632ac64c81151951326e64d8c9d022e334a64dc11d0226326a864c19509a52e760308b9d0171431e8618d1aa18b0c7469f509f850e427a861c33d06863d7a809c58904ba404a860c2c31da52e2e10d8b8aa17f3ff485ec675055d2f9616c8be4a177064c85b50b98366344a85bcc3f216b3f5411750b381de37ca71eccc501c632c217dc68105f5379e06f8cc69bb3379c07280eb1bb1379e6f380e11c7942c60d5901b01a53af60728ebca15b05b41458168982316d46084c43851a310a84fc107027142767fe8230a13738240d98cbaa12f06cc7645095897a144a842c2d9066e0c8283dc6830d3541d61cd907385c20dea838c44f021d41be036906b850e1722833c149012e034a831c2ef0ae941762288feca0b700ec18b505781ae096a623c283188d3f967f290570f3e02cc4525057815e02d440b4fe58f92218405889749bf337e46fe83ff1ba530a62da82830b911ab62e78fe48aa30cc41b244d185ee1ab41fc85510aaa13447ea82308d5b1aa435686c90cc230a282ac2f7209312e4266503da07a1b24267854d0aa6164c7ff8232a07b197438082332077153c2c946e984221ba281cc6e50a9540de2e3813b027200cc0384e6d897a39b2616c4b9185a14aa81ac28d0a6a01ac0fc503386060c2c00f502d99ea3c1419c8f06a04b1b0437350238b0e404e2e685aa9cdb146c2724d838322134a6bece6d1b060e1c6be4e6d87120e2c736500f87a612d2804c231200b198438285949fdf0a247f4c5790a6617227f1c57f1f7d3f662678fd58d9219727e9c21b015e08c27e6c21b04613eee0c78fb384364172795c4b9099d08ee2c2823a9b3f198435644fb89f615d26bfc02300a2425436f4cd1822e367a665c03700e1060e0c181850ae9325e038828d00dd2f1616f8bc4992b01641dd869687330e642e44c8f8586085a646cf6506863dda645ce1f0686386a644cf2b03fe3d0a642c2ad0cea19dc7fe86fd1f65320e2698c819f7a164a63dc4b909a12e8e01e8ba298f30e241c38d6698ef151c63ac5df0e0131ce6b780e91aa931c612f85ac98df008c1c4806098d7112c1b84c5f89e635fa07dc149012e03ea5bbc03116ed181e1a283f500a2181c05c40a98152043a62eccd10a52332a5afc04116bd316e01e801e98af130c62ac58b0ae901d627585310a6601d2628c0a301b931360f68070988f0a7c1118278988701ac09f4c3f896e133a61dc6cf0d8530de2e685c88183031c00980c0985f0b9c1954c2d899a30ae36086da985308cc18cc55309a10c3e18780170631309601b839b05c20c42611c05300ae074a610c06b020e04f236bc5cf095d193636b864c8cd319a432d9082983f05941674c1d820e115a60cc4c1003d30562bc8afc9827130425f801e98230a142e44c0b85220ab2603c21d04e5301602c8057180312e42974bfd8026066a5fcc2df069a0ca25f9c03700dd2fc61bf838305c20eba5f5c03903412fa630585ee97cf15e40d04be580520ce4191811b00a12f8629a83ac97bb0274091810880c70214017838f00c50436084810d015611525edc03301850ae615c816c8cdf0d743374bd9888a1202120c24104962f4617582e90ae92f3602b9024978f12a41ea42c9978e0b0616482c10b912f1e09984ad042e01ac1ed41f783da07da5e2c34f06552f0e270852697830af42e44bb980460d0c1c78bb780a22ed684a806097670b641904bad81ae006c1944ba982be01845d3d0590c552e8e1718314973f093c1268574973b18242f94b9b8032030a5cbc38f00c12e4600e81a0971708bc5c3cffd0cea0aaa5bfc49902bd07c627086ee83df07c40f785c896f7100406946298d2e18a25bbc3f501712dae7f8819a848b034412280fc96d30b7c1984b6589de0cc25adc5d70cad2d5e16c832296a312b40b641f7874601c20f9c1f70b8e07ca377c2df069e0c52358c6b10ddd2d3e00c80c4969713840ce4b49874201c2172c29b03810b8e17282e30ae92d1601a81f1074a01c2386c14d0d2d1c2e2e484df03e20672337c5a70a490966019866e84a309442b382588e13005c7e9470785ce3f7a31bc0890c6d056602c81588dff011483746f780a6425a37ac5771fb11bce01c8fe88dd716d47f7447f828611fa370c14317b11b7e0298bf88dbb00e40cd46d3868e3f8a028c03f00a103ee02a80fa80c7014c03141c180ae070207ec05501f9040602a810086470114191405f80a6017a1b9c05906e50c860228320864f011419341ab808606aa069c04101a5034602080d0819f0104067437180b20dc2030c05300c1070e02b81c28d8f1bfc36946938dfe1a4a31fc6ff0c7d186637f86188d831bfc363464f8e16193a35ac6f70d69182637b86088d2f1c1c5d445d38e0e174a33ec7070d2d19ee33e867a8cc319f433046558cfa1952321c67d0c851ac636086b08d571b0435546d58dd61b5234ac6eb0d29) (ReplayFast.packedGroup 6 0x40c214858d0ace14240e4d1cf0392061a2c6c579221510a62c69110883b29d420e8429103a440c5604a75a1f2461c53a47d9a1de0c1c21d914f01b246e43ec51c188be2b228dcc4672371453e2988f5921de0c1c18683051146311c08182072382162c8e78525030943e655c8ad1082e297a7acc5d1236d29d653a840b15cd1f667338f0d1a4238847ac823901c21f62877d1b70a6243bc8ac85d121f2472403391d3188e163429891c9239a019c888d1c3239d43be877853121f143be8a791b70ba214c414391c900ce474c62391cf2396006413c80c301b20adc15d9111083a43ba888c5312392019c8e791d3050e472c8db85d104f20aec15b8c4700320364061914f08764444233845f1025453e29890f9229d475e06b8250a3ab444441b514fa36e10ec29891c900ce474c8e785d1188e006406c914ea3a707248e751cd850e15cc8e683eca1f3007400b84bf21f13ee67dc83ec930312ec29d852c8f8f474c3e3841b1301474e21684130f8547468e5827a885310b420984290fed473e14391cb003e473608186eaa39708a4115801e86db20a41b68804a3930e0c1d651c78afa15fc4e65019817240640af51c585c20df28e1c5790b6a08a42608574a3830a7c1119056a37f063c11751bda31213928ddc3290a2546e622f8acaa2b314c48ac51b78af214c48354ac5958a118c54251ad8b12088c14391ac8cef0a1c328867705560abc148815504f204fc0dd805b03a545468a88650a36b07443298679055540f605681550271320e0ca8c8307ee40f28d9cb0d2363119c56f51af831e45f28d6c27b04f2040c1039056a21716d400f822922154486623829f2241279e2bf89e6a3573efc37d85530cb1320e0ca8c83219246a62a790b4a297452c2cb517f9faa30fa491c92322fe27628d3c57d15c946967de85909fb33f6411a51a384460a9413c51a19596118c54749bf937e117c4e0519f9206117c482519d831e07422eec5dd0b2532066409048953b11842368a9ca33702cc8b4506b8b6a41aa8ccc46108da2a8a8cbc03d0629436610d90d895371184236846715354656230846715f1464e2068ae8a32302c43e8518f8446311c14f858904ba081c1294c0b82aa302a60cc4ed09ce0c3460c518d9faa08d28c5c287020e44b422b8573041209ea8c4c5710dd5186633b861901e9461e206842314cd46160598794a30706548b7d16f1f69334e0ca85958436334c2ca5121840e44828c0c155055d45fe0ca917d843608ba896c2872259418e1769062a2f7198411948a38506088c14f827a912b22548bd889108d2228a8bdc46b08e22a1244ac46d08ce11bc44a5179806a01ba517ca2f08e2220a8bac21b22e945de7ea8232a2eb06241175173832630fa62bc5b50446315a8b8c2e706f945be10d8cd2a2db014c02a8d971b1e454c02a80530f0a081c2798d86a2d7161c28b5169a29616528b3c289186d459636d86c12091458e07b8c06a2c3006c00b80c2a2bf02cc118515d8aee172c2e4515b84d22fea0c2c18502ee139a8acc3071cd9455e051810aa2a7146425e9152a2ab02d411a50e38a32438a2a2c6d90dca15128a9c5870a19322e6458cb2a2a3196c11a514f95d229dc4f088371fef03347fb514d816a02cc3d3510988424422840d081055d452e28a86fa985712e46159054a29302d40598792a28f005c0d051458ab217223f2c0b30fc930de2bb8c368e07301c381907c985730ac29751438a762b6a8a0c31d09e944fe28b850f0a3a0ca289ec3d3087212ba89dc30709d544e6186819909d544de18683ae9b3f367c11a512986a6445e28b8520883b107420f840914d5442620e84090fed3e9e29d8fa6a1df43bc40e90eb88262042837c5b520dd2f360a58bcc817700c405d50e58106439250dc087143510162be8404a1bb0f1486e4b97810a2e5a610c28718412ee60428bb882b30ee40ac46f780461bda5eac17f222d2f2e1d89108979300ac8754bbf8146035a23fc04108fd1b7e04086de977b01542d9805917963fac5e48057177e081c5de820b17aa15a42b09128a26b0e740f19133a26201c20cfcff1033d44c600b837ca25f041c22c512d820e115c2b98fe6a257015402b8c069a1f3b3c0d98d0ea25313cc28b8784a24f159c13c5125832a0752891c16509651d6621c875905f21d52890c22304a5447e0c984cea23b064461f41b7836e30fc88dc6c50c7902ee1fa80baa233006400981a0a22f08fc0d8511582ea06c2889c5710a2539e62a58c750b2d364e0b981aa912711844494405881a0f84202489388de11b44494cd19b26334473c51119bb23482887c5810afa2c6a877cdd9198e37640738ce0a1bb0cf48774fa594fa14ec53f46d39f4a352c3698d4c9f4b43747d2510da04a151a838c0ab20e1442e2ba82e3098a007a884c2db070e0dc277dc50306553b367668efa890b11442425107a20e21140c9884ea20f063c0c88860a20b00dc0365103881e105420d8ad0a203049403750e58056439287fc11f02bd43f624d8bd8a1f7114408550f9833613aa87bc3dd21eb129c2e44d93823a044c6c950f387260f62878c15108020342877cf8b06863e8a876c1330b913b360d98ecca1d704740418060a1d3182431050e78b4e34fa872c11d17512e7601580831739438e25e84e4a1c31c042cb4bc1836637ca162c2c51781)) (q (ReplayFast.packedGroup 6 0x33c213ac1850b960a1c111822b0fae25fc0b28c85154209d40838c51059e06744d888f108c220ba4d8cabf121625e44e2881b032a033472485a71c9525fe3eb8adf235225762308b0291e311844c647d7830a088c11582190fae05946428aa1020e23c44be9025121d1f5e0c28223043243848a784610fad24462e5843918e11f5e4c78cd30fae2492478c4610972257448888d9202a23c24aec95d0faf06547ea89b10fae0bdc05989ca92bb12e44bf894312ba40561f08585202a4152870c22321c2243a8a0c53b228126be25c8a5d23ca26ba8d4c185229f172c14385b522ba088c2b38573020e307422d839d0276127c63850e192fa42dc4e44a598a76151a2ebc5d703922b842368ab48baf175c52c4b0195ba118458050538cee2b8252ccae123be19de2308b048baf19dc8c78a5920a6175c230890f158627241f290e08baf276c5728925159616141f085d7131d19de33b846115be11844878ac307ca453c8b4c2a52359453e4e490e18b0a175c4be503d8dca151a365c3130d4519de0c291df15ca2c0c4928acb14860f846698a7105ee415436586c10d560fe4056867699a7172c244913c98f7161c63d4c85830a059414384148baf12e40ca821b0bad31ee2e58439161b14742d44aa18b9610e48074a59850e041c150827a93cf279c23084631519279e564846d1541276617b8a5892470bdc6c1460f93b2478c49141c9850e06142da853722b906160e481851612119c0e4818515b107260e48b0d1fe116564eb9183124107262ca81c90c1e10b420f881a8c1f183c11181c90b2a279c6428467138a334c48549cb832a45dc63d4595990a183c2b991bd039212e41118595207a0f8e1f1890e8b2b117c4e591690b2932168a78b0da3da183a574d1a9099d183e8d88b0d0c1e46c47f8460f95d207248d881071146471c25c860f21c12ba68d88ff1039243848d88287020e09ec1488ae923262b4a574c92b148e2ba40ca857d190943868d88992937f43842674595832a16544df51698826107c55b503d8826107c4804c85990a40f48b450b5a16a31ea8f7c54b092e0aba5adc19504362d6a4e5c57d0afe272a1f1c92507c6234486c88dea36346c48dc51e98422083428851b188ce0a1c0838fe70376243c56f897d032a46c20e4c1c9161e119c8f451ed8ae646f28f5c64f0ce947a60e48ae08bef17dc1e851b1a3620742870c6c921c143662bf90d8a2a32e2c8a8822ea3cf15f47df51518522197413e8653037607427dec5911f7a3caa57ac46115e907268a88185161245440e48b0ca21b443479541c9839247a48c784b922a22be48f3892aa3d345440e491e9235a0a44523899309720aac33a86c5223d47a64958af90972479e4f08ae9132647960ca821b07ca2d6e2c28b5b22f9175e2eb86c31e552476230891ca3c7161410d8b5aa2bf086c8af51e188ce2b628efc287020e1baa8eec46712f9476e0c988d0a3b30bdc54751d581da08d28e9c0e11cb926fe23389bea39f117c2338902a2a307248dc41d5832a45440ea51cd83263f528d8d1b11e55470e29d899aa37b121c60e50c9832a43240ea91b18caa1b328cac39d0275462e233845f158d46260aa80469fab45f47ea8f2aa16f086c812c19517b742d47954047808e152a537c54b23120aaa2c1d0250a9513de25d85830a7606a427b482f94de20bc49080b3032a1342533c193043642da079c0cd01e5208e5e88330882b04e45ed813a8823104452e84150fe91fe64118a67081e1fe28c4c5df0cf1461e80b86869317262c8a7c46708be25c2411c40b084a208a208c411085620424c5c97308c2262a5cdc01517354446143910aa1df2bdc2f0c037027906161438185229e041c8c485e10dd615cc115845b06fa005c17090ef15ed3e9e81984e49557081c1218278830b072453a9111030a2aac8db85a10a32150c28f832f08ce2b0c56d8fa714c9453e8dc8aaaa26f0a1c083912784461baa888d1b115550c2e18584e8a21715cc37550ef972613a2555c18521de17348db8aaa8dc71b3c37150efa1de2aaa87cc53b161543be0c291b721de2c342f085190b46085c2a18b0b0a763cea2f0c531050e46f418685e0a1df041c7f8d19515a53d3e2a18f4e9f7325ac236897a9f63119c234896492d325cc23689689eb33d64233846915193d66568846d155106160c28ec19556119c2348a8e95572b4c2368aaa98ab16fc2764a9b897a13a2548c40d152129d654d8a7495ef01c409e4ac5802a00741884a75958a11a422f8a828fb315e425e8c548bc30a1c8c4853109ca139c1828ff1239d16362988067226d10ee298801700ce0c348e444298bc20fe2114c467045106160c281c9890e462a0c2d0ef0392061215bc555201108a62308af683930c3414381c90dd6040c06141c98456030a0c2cf5921de0c3418291b70a620a1c0e4818504520aec8938a74845314c48778305061a0a1c0e48185229e3d648db8429056e09e42b882290336139a214c287027231442418307087610742144185830a473a214c287027e0e848ea8fad1d8212447d841c9850e3d64877830d060a46dc26a84e108520adc2c68a750ace0722214d0ef050e453c7ac8307061a0c148db841d08520aec2c68a750ace09ec08187d894eb473c00c83ed2385163610391cb04f110a627084d5050e0c3418281391f72) (ReplayFast.packedGroup 6 0x41ca7ffc4170afa16447ff91bea3db050c072815c8217111408551e7a0420f1a8f2c02300a1478e0ff8c4704c9477e02b80551b1100b608a802d00c1471e2e584b496ff022c5bf51b9897a146427351ab85ce0cc2574c0b3213917f62fe854d15d117f68d58592834700f42fe81a2a36300f40d146bb835a066a2a2c56f08b60bbc1be447988f203f481586ba8a57151429551ad807a32128d4c5cb087216a28d0c535042d0a6e14d869c830306040d85195804a024408980871e4f03f4793805084932f541988823003a09240d8518382a20ff46405085877e42128b4c3b307fe42128a7c3b905ba0c8289ec34b179d44e6048814101f92ede1a2838b176d448e247814714352fa605190fa8c0f009430342b185760ac42e44b7b82a22dea23fcbc917d211fa138c2710ce93af60728e488807023c1f384029cd339a475e8d22a21f041c870c28704f509c63338270a1b302d47e64271843a09c20aec08702ba41a402850b386723e5a63acc750b25425e07080df19c9422e2b8856304ad41be0358be0a0ab173c89150538a6a44e2733c5331ccd40c60209030a02b06cc8594ff3868600a40284ff1a17e420a261c4c306513f8e7f989789fab00ec1884fbf838a09f24ebc9d708c227127dac21503f93c9e81585e69dbb0a2c0b2813e9d2f162c2894e8f87020692733c4c1032e139a71fc13f027602745c94de7844e043a4f4c9e914a5376e78181b31a2d1ffe88787fe950b10b4542424b849615d26ecc1bd03a133866ec8ce11bce32ca6dacf271b6a073c76948f1820a23c26dfccd30b912e5e0178b9697fb00645fe4cd3a11604ea642c2e1003d320e1c084bf05c213aa638cc711bda32e40728dda9903023c0684c71983a33340758e3e983b037c0708ce2971714a40e04b5b93e606925a4c2ed06f527a6514829313d12c061f5810506fa116a571c58b13ce15d2564c02500a106d60c781b4957f063c83e4a9fa3723fc2535c25714d3029c2ba49e7844a279a530c0371691279e113801e93b33c3476e81b31a41272e03583aa8823442420849b1906611d441649af9df2425c68449798076030a4aec5891221248604f80a10ae9246612f85aa9223089c12948f384da3a3a478c3eb08ad20c628a86e48fff15ec57847fd85262e2a07dc7fd01f61094205882c8ffb2b0c40f841914c919de8cc91a087cb23c43ff40fb94da103c400406781f60f940c284070b9e059425884b5050e122408391df0276157c03383a320dd16562a582af078a055425a43e581f60f9489b85950ffa1eb4580459581f60f9489b86770b2a20c423088f1881a2b92418c4b912fa2b0c0ca91e68cef0f943fe86768f5b1eb42068427105119de57091370ced1ffe409841b156d1ff68b483e48c3b1ff43ff460f8c3a183c212840f14d50fc65f883aa87cb0f941f880fa905f108c217881087e30fc42cac595081a109c3d945959202106c3d843f18b2a0fc425c87ad957e106c40d43f187e225bc4de81951fc51656206842710521f0c85b87d487e315f420d87c1032a3efa1f2c0fb07ca24dc1f8859508c22b821f8cb1d050e041c3758219133e2b840ca83f121690f961f280fb0f5a242c48c88f1081623ca3d6c7ad1242243a3d6c18523be159c48887ad105d0f9607d83e510621ff4478c1851222159c8ef895c90630f9441888f1043240944a1c8d912c523c61f2883123be118453888ef8816109441048d9881610943e143e595be0f9410c902512f90f964188adf23be2b2c4be84b9135e2b0c1f2841916b61f4a418c1850b96244489e856723be1222417c8c9239a23523fec82f1052102c3fe47ad90621ecc20587ac9063109420788ee905f10942078a688fff2afc40d841914c11876560881d0832298a307c7ff081620aa2cacac915c6103c41843ef9a8608ba1f1c96d08c6263a0e4c1bb03910e66083845a83930dac29740fb81f6175c1f1818501f6173c0b281c9050e16d447885950ae6157c2e4853707320fba2cac8f123be0fbe230859487c716d40c280fb0b9e0a1c30e855f0b92088c2b984b902ca072429b839907de183c1f1461d81f6477c0e485d707de24848ef85d707de183e23089db2306263a1f7c4b907de0f8a2ebc1850b9e05941438c47053e07fc16843ef9392460c4be40fb8392175c11183ef01f6165430784610c39183e230897881f7157c07d43ef905e175c11182190392183c1f7846112850fbe8128461097223642bf90d907de32024a1c4b9128615fc7da8c810df60fbc378460f8bae157c0e480fb850e16d407d860e931b0334733460f8a6e183c2e4482f905e072207dc58f01f525fe230846d153d16562ca898c91e325e430ec90b230627122ebd1df039223c430e85d71243118449245d78972175c230898e91e32b7c417c90f0972175c4be461d88c2263464189208baf06544df426385f227620e4c5d70392157c14385b504c614dc2e489e70c1f06142b98287020e307422d84a506fa04ec00b807084c7157c2b98185050e16d413181650b9e17248298399850e041c8ca845a84eb041c20a42638446267c57080fb04ea12e458e40fb844608ac2af8573030a0a1c08885b504d6041c60e845b06f203748e58263082a008403384a5093e128c6df83991eee399c74b8f65172e187407d427588c22b8c1f0860e839309d40e447d7809e)))) (q (q (q (ReplayFast.packedGroup 6 0x8441058d651abe053c11c8698801f00246ae81ab1ae22d946b4804b1aaa0ffc6b7815924ba35b46b0849b18e608140ff84811aea357c2798d9321a2003a0accb651ad2012c6aa83ff1ade06ac6b8815902860b4c6ac4159a4da012c6aa80091aba08e46b080091aba2d946b4804b1aaa010410281ff1aea357c27980572022364a007c00f1aae2d946b4844508a205646b541ab835600246ae41ab9ac22d946b481c31aea13cc5b28d690096355404681ff0406357c6b282391fba2dea007cd61001e04061028d74801f35845b28d6900123574279804b1aaa052404681ff0406357c6b2817324ae09b411c906707fe1bfc0078d711ade18d492e902b1ada43f4080400f96ca35a41e0804b1aaa052402a80410c061a3c30085db00123574279808d206206ac0078323009e32625b2c04b1aaa2d947f98d5d047249b27f9d2710a1635ca639c04b1aaa080c6b28201047235725b2c01b0652326480d8fe10bd631cc6b0807916c931ce0258d7306aa0d4c1a78c731fe635b280dd01b00fa2d946b0501b8096355404680cf1932496c6394b6580963554020801b0402080c0ff8d5d1aca357c0a7805716ca411c92e8d6d24a60ca27eed01b1b252d968368b651b25012e02587e39aea070e1028d60809749bc0518d5700aa029c0528b5516a6358410081c3009632646b987e31fba35a23f1cd5d00860f04850925d010e35b49318d588097070c6b082011aba010c0518d57040635940ff8d5f04da0294140926f00aa495485092711ad213cc64c804b0fc549c600d83308387028c6ab8d61040635940ff8d5f04da08046ae817324de023400d904f2056070c0808529088a0e0c6b5526f8146355c0a5926d9aca080c6b05267888a122292ac3c1077a495290cc3b7078a35ac91f92670a520b6c90c526b86a60ca2833c40109e6419a934c0431abe015c2f28697249f35940a78d550296493a125c227014e092a933d25d078a35ac91f83b107a1499604380f100a1498e64c8b5516a635740d98d631ab6323c1618b5183d207945a852618bb6364a7f9cff31acd497e35383d0a4bb022464c525b86aa35ca92cc33517651af61a8832e88fb0fec842847d0d7a1a2a858c351167541961ae8bee80170ec416d8372801308046b04007829e010411c8007208e4194836800b0355001e00380092161495e10082031aba35940b9823920cf06ac80d906694d3029453452559ad646ac6b4525386a635ca928c057208d316e1718c5aa49f2efc6ab524d81ba3552925c2c31ac549261c991c4a48f11447f55245967635aa921c287027d14060f38a6089f7140427d4efb869e3bea920d2411a6a0cf47ca5241866a0ce46a44a25949e289414989e494a31f7452887f09ba303a407780f11ba135ee72181cf1af521168c8881e8f171e2c920884b01662112920c0af016223223c5c7b10f1602d43d44e639cc6346263ccc791c4d48fe91f8e2d071635b291fc38f070e35aa2fdc5790bf548f621f8c64a47700540375239807a0c5a6bfc0811afd456e2bb915aa40300dc2bc9200a4331a8c1898372a4030b849004b078aee09a45c04973a41e15dc58389730812104c4bd4973960e15dc91c8972960f15e42bb921912e610340c98b06a43315e42bb84090826486291cc40d132148de2bb8269166d48d61708314801b00341904edf9dbe3c440d98d24a4671e8445380b310c546468a6919110d11e563ca879908161e6a918c9c9142a0a4c51e4a17942e27541498a40a45f0a2c060522d867a0cd469b51b1862a00748d8522b802a007418a4cd188de11c45444c7599a231d27e1c5351f8548a62b385710a1909be0de826ea22715e467fc5330d59327e67f8c9f039e339a661c5672225317662e8cc2822b04540af4c198a623062119d0d70465489e00e801b0459489629884e4a44707ec0ff81fca443006c1f4921f8212116a8d2d1a5209148562bc92148ddf15e461c86ef1879487617c90488f771eec3e980b50f1d19660448be486330c6432c521b8112311290cc19315ad485e0c988b89f6715fc7d94b91807a2e4418a520f87e6483a90ac1e70339484e2a9822e82c701448348162a41f483c4b78579157615dc2fe8ac0a42315e42bb8526a41f15e455d819312dd483634286b2a417064446449738af22b340c98972a413041c451411b8236453a903c39707b148160b284b0a407122c1ed467f8d0a19fa900c39b062d2fce1d08bf2915702247f94867915602cc43351ff884e20924d8c7c30f3602d44084837936220da0dacbd3036947f63678656a3f7095c53580d6a3f306542fe427f838e09fa774ccef067e3ba283fc1930bf941ee29984e6a0330f242a545838b06134a780c57921da0e942998cca9dab345478081b31da939de2e3813a97d705d45f54ded811e050c80c4de985b60dcc83d82fc91cf00d403848c391ce064c4614de18afe164a276c53109d9377e0a2808b0c0509be137829320fd366e6ef81170226366a6efcd8d023a39da63acd6f1bc204546f649979bbe04546f44945831e06444cb48db98ea152a460c8c1128a063c46d48c1832606444604ba7810604745e48ba702c547de01380509d7b3af407880e51cb93af68fb8cc4997f32fc0788ebca3ef039c6894cbf99e2039c65f40d1812e03427edcfdb17d547d604b80fca3e70a2c09d51f188a2) (ReplayFast.packedGroup 6 0x3906456846b15a537be6f790971c81095e2b882569fe708740c98bda950b109c5424fdd9fba21ec05987909fbb02d405787de9fb308f41534fcb95b211bc45c40a5814a03727dbc57f13a904560a08114853b054c14e4c99828232625bdc02916f53ed61bc9220805b020c01640678992019a7d0c3b92001002e1c3800a95d3156c5744f898b9e48127c3c3b324b1077e0ef8ffa9e4302048f24efb81c6460a77ac3fb21093bbe08991388fff163c3ff4eab80a6477a735cff90036394e1018b5a9bd344a42934a6b844e29aa69dc2891f6934ce2c3913e99a716ec6694c1d81c63072307c7f70c1d0456041811481a305240684d2f88a20e0a35fc6bf24820cfc19d83371a651afe35f8d2f068a0d0469d4d2f9f0e0d1c69746bf8d7e3e226f3d0c71ed92ba62b185710ad22ba26d1c53107a60c1c1d34221852608826bdc1851aeb14d48354d73899214826b8c58722a6083c84a4d6f8ca6075a5b4c36916d20d9a6b6c51d2045143625e9095041e14320c3c1ad030d08ee0668cce8443088411d4d6b8b9e0a2c80e86fe963731dc2c94a5f9c7e07f252ec5351821263620d898c8d7f1afc7d0482f8a32404a40acb1b0a762c721d6c53106f20c141d647f99586109c41647f78fee105c41747f78fee106c2138a5c8fef1fd420687f6882310443fc8a5f102a106455c4c298aee17346144d6992f213a26b3d18d187d35960c98fd884af095410682569ac73ab472780e519e9358677b826d1e05133625b84cc9abf152c2ef865c9abb06546adc6c51ffa356690984ce89031204287447f9bfe3aa46d18e4b1dde3bcc1c4847e9aaf0d741ea4d55820e12226a9c14302bd2dfe0768b7e99bf03b45bb4c9981d64652441c0af0166220a2abc4b70b02155a1f7c21d07dd325669983891a6131ce6be8e6a98d700ec8b08314969f35ec72947cb97a20ca235ac015169d1ace00c801d158a306418a4431a46610c405880b50f9510c640c80af12ed01f62e78c2880f310c435986b50d0a18b4190807d00f2057a617c6870bce0c8403c8050983f0a4c5164b7b868a448c834926496cb02443034b57877631aa5aac13b006604e25a9c039006a04f2574cbd106592b9e74f8cdf03663aaa568cc1309d12b067908ef50366354a266c2f909990c2e25e851b0615272e0ab80af1fe127061e990ca92e3013c692485fa1be09e2216c42d114202bc4b8442d816202cc42f4421a2061084213842d157126e62df85c705991086881842115cd20d61e983ae8843440c2108ac09057399470f80e11a3d201e4038835103a1024415480d8446379a403c80723262052403c41f21d51f8e4018807083e20323bbc5650ae6095237fc5cf0516307a35fd241068634f234ec53507b11a6629984ea848b025c122463584ca3df2309c9b908da2702301c21b15d21bec7db42298452470456846018a6a272a240c5710ac6094a1b9c3b502a61a5a18fc28b05a1070e24f8484835705d462d410186662cea069c49b07b9003e2548442800f35843f1800f1ada358400383b70201001e6b084810356357c0078d6d24ba326401f80d300ae411c8368d93046e001c10186131ac9034e37f8d60801f35846b9800f0402357406981ff1abe05cc1a983dd038635d48448481042e46840e6831f0c6a413c5c59244863f085c64c8b550366364c6ad823703ca358c8ae826081a735cc00781c31aea07fc6af9089070a12043018395073e35ac6b383bd0a520b6c1b9869d0d7e1502007c4811ae635a434c81c31aea034c00783d90c020e141e08c9903fe357c3018395073e35ac6b3852906720dcc18f83228c030b7416c8d6b16a2359a007c3591ace0b6464c83591ace00a41ae8d6f06660f04191868f0bda003a172c3d90eee0f72069c7e31ae61a646b48c9905ca35ac5a88d67067235a46b9869905ca35ac5a88d6705b2070c6ba83c10902326401f83232086080c3008d651ab207fc04380d296a30d6487946018d3232645aa8b530366085c5a88d5a85cb35a434c81c31aea0f042408c9905ba0b940438d590c020c8c343904f042e07fc0e68d5f02e62e2a300cc9906660cfc1ee84a91add0b9602c81c31aea35a41e08c99007e080c10b81ff039a493c6af86010a5205cc17247e38402357237fc203249d1a666b48d6d0766326492e803f000e08046ae81ff1abe08141018d751aca493c928906d0dfe08dc309c2392499180e5aa8b53058a358a240c2011aba13bc6b98481040a35d42798d690c0630bc3098d6d21123f2c5f082168c2707fc6b982051aea08046ae84f31ad213bc3018c2f1ad632646af86131f92359a309c529078a0ef40148343247e37a426485228c070ccc6b98481040a35d41a98355069e359c0ff8d5f1ade13bc8d58d6d2432122c24c816d1ab112061008d5d09de35cc64c82051aea080c0ff84f31ad22f146b380290902148c61786031ada422429883ac8c0732641a18fa4890335cc64c833306a60d546b68d6f24ba0edc934800fa4ca003a0d5c1ff1ac105661d9833516ad034e6af814524a1012e16f8efa801f492c6ac4009828e3252003cb651ad2001c1e087e2800f003c0048d5d16ca35a40258d5501a605646ba84f3000e49b2069c00f001235745b28d690096355404680771ac231cc10281ff01a635d46af861309e649820acc00f001235740258d55011a)) (q (ReplayFast.packedGroup 6 0x47968f288ed235e254a8f2cf2b118b064c0c888c4929f253c2368950a39302cc64e4acf951611a456751a588ca118c44e5141879a23ea42bc57f0b221bec7fe87ed22be254a3dfc7bf2282215a7decfbd097246940c482f103911e5e2378796931b036c4c6493d839224f25dbc081176d120610084809833203460c4ff58b9e3fd2580c01b1601203625f9204849b015440640a5849a02928b6c5bb0b72488a48cc5cb12312ede0178bb688f3053423c4d718a3235c2359c0150d652d960778b6488fb0efc23e460781de181a6bbd16d1d5528262c08d7683933a640e4906e8fc314c427344279412103421387e094131f7c20d8a08a327005c034803b2391200e17b82f5100539d60708e74956f2b642338b0893bb227c2328ab69387270c23389dc959b462c566517582ca3b7404e91f298ab16e42ba892118a943ae083909f082a027c3754cd1902e11bc3cf4a9188da2a42563c09d01852a760f380708f2f11b43cb4a8391262286450847108ca2a0a44cd24d19a2226242cca9d10b611b442c4a9d88de11c44b248a9953a22a4236889a953b11bc2388a8a9143224c45090ea8a2345d47fd441f8a2247a41038278850b0a1437544138826107c8c94a87953a2a1c2318ac6a3bf28342368a02954b48848f24a7394e6477c5525253a2e249241b2524f95b6109c41f51e5a3ca2292926ccd1114d3ec645d846f15b525a67d88968a49726ec922c46d13914906918846d137628d41498a06936b2abc2368ad88c2726d430949df93be119c4e249b588d2119c4da4a47948e119c51e523593c2107c4e4523384021442916d229115a11b444e522988de11c45474a2f945e11bc236888090d721ac23789a8a44311bc2368896a433005c036486d90da26d4238886e90db11bc236886ca4270e846698da2916f11bc23388b6a01315fc10d80b3084e40228e7c28d1fd1467e04e8e76923b473c48e919ea40b0c149124255814e095284ac035007204fa7e0c4bd212a0b7c8dd4da38b9e3f021afc30707a6368c7f5835e9ad32e4c6b451ff8b663fa2569c0a112f1143686a85bf1536143425a48678a66219a286cbf90a192a4620f8a9088272b4c2098ac2a32b46548ff8aba913311b444c4c0b9816436a8f2c471150d477e2368acca3b7187c2ea51d39cca039468f44c38a22130c28751c183ea3abc0fc48a188c622823e1c7c30f82106c4b747c3881a109c3e147f98ff2103420d881e9817302c84f51958836103440b44818b16080c1028480a10b2efc12d4a7388d2119c5434a558c02432c01e9234911322248428a5494af29cc2348a569bdb41fc4ce40df81be37b2812c28d1c0301ac09d49fb884e38024fac9fb08d227d26b5c5cf02ca0c7a60fca6508de223a4f5ca6508c229c24d3c1651ad5072e0e589a70396307c4f541cb93fa0a4c4d941838306072a71cc037189932fe65f8dbd1d4e03a471c4961831e06444b04dbd997e336a167c203059d36ee10e90249b7312dc6b24ca59b7a32941c483871b7132967b0838f1b75325664a8ca5070e0e3c6514dbd9b7a3dd41c58f62a323043c09e518d821e47ca8c2cfcd230302b44afd181188525664af846912b13a661468e98a307489c3e550118ade15cc80851418f7e4612826c06d075139be0668e6e8da31b6436847bf816a02c43df500582ae0aba3f9c2f90fe53e7e52e8066911311bc4444f9388823e227bfc53522cd3a6629a806b03f529e67cf8f9308963a62444c46d1111298e0aa909e84c7298c1318a789943048c0b34a6994d2035a64acc95194135de25d914098bf317c6bb4ebd9ede3c342798f7e9c9b173c145904c9c0302cc8024bc19c022f046584ccd999a08e46964db5a3a63852573cebd15cd327e0d98e4c969f327c6da80e9169d3ad675a811d1b6d436e14390daa2ff111407e517b8b1e09a264bc139192e04da2bdc57b0a762c6a89fc28d00d614d40fe5139851a14cc8ae407780ee0142894c14702bd43762c385ac8bc300ec2f050b3a1ba352c8598fa28a2715c42b38513041e48a286ed0dd245a34fa891cec90b4e3b4a881c307244931560558af68dc713dc371854689d3147c62a851f0b52158c27444c1836213040ba84e69f5308340d24d91876e0f0c1de8fa896930c54188853121a919fe1c7802f066a0b640ac867f05f90a062288280901b014c02c8d90889b11345a44281901a0a040874279850a09e287ec38506f9002e294800a9f6f15f47db4dad80ae014c02c8daca08b0b6482248078842201a822c04507824112739c5b30aea35f61f583e9003d31ce6be8c731b020e3c73950eb9126224286fcf3307fe3962374c6e90349155e0c9917b0aad434619883609d5f00d40d041c182e6070242fc0e91d5d0a0642f82808e1b015438650c787fa0342853c47514d9428e8538590a13b06448ed508588e211b4445506d88e2200a833c2171e6936ae02b80531b552f4e5e981b8a09f3fe400d89f2a06301ac29a91c8a03b064c8bf8ca8a037064c1f750118f96145a138c0f704e10fc62e383f0a003153c84e4ffb8a364352138c27105593f760d7825a994f039c6534fa7915a108c4474845a322211445680af12f9219e7338fa68f8b3f744a641f1807a07c2216c42d102602d43e247bda1463f743de47cf82ce12c23d2c7a510ce02c4057897a8f4b20743d280b50f9d) (ReplayFast.packedGroup 6 0x212e4248221112a173c2bf85930df63ff42bc884b051214cc6a388a0909322542bf85930df63ff442c821b044243642bc846d112646fc2d98cff109135be28d8a9a944b35bc32e41cb942e072c18e8a249097216c42591af10dd3aa6547901914c939d67c4835d20a9392e2cb87010bbe2ac452c8ab29c83165c38085df120537762e78d469bb7376c76b4d9b88e221ea0e0d051038132567668d0c98e72d4c57b4905920a11a447b431f84020c7a54ec03515392a1e7548e4b01ca33ca131cddd04c5265e6cd8997000d22de45b8e409017202c2378a869207379c2a3484d909a11bc2328902909b212c230884c941711b45054a8788c222d251cca39192a038463949ad950e26b465d47f38fea1fcc3fd4e2586b212d2696c167096934ae7128d2b1a5939c664283aa915f118423788ae9c4b3e04694833f1f0534ae1a283371a5537be6f3846721f246ca435cadd10d6284a6f3d14315bd37766ee8ad705e60bdc5564ddd85ea0bdc5464d4d8b9616b26a3c5b30b9134b669683391f0934c629d8b1299f3121c22b441d8a4e107264dc5270bf11076221841c98f339947ab82391e152bd61ec84b4959f38d473a8d4c959b01740eb4aa78896351a543cdef01d603946ee4a639d6a385a520c345193528fe0d487a0947348fc63c8e24937f26fc51c83450682352a51ccd37068e3e5a4ebc01b0629271675f8d3701ca39c24dfcf9b1f5a0d0c6a649ada12e333a4d5c3c91cf1107620e8f7c929f253c67a49a98b9a43724d1cf0d01d2393a4c6ccf9066e33da4a7cf07067a3c2a4a5c201041a0b424a4ceff21723b4a49eccf11de20cf4775493989c246c20e7cec31b4a073c77b48fb99f63c6419c8f1a91d729c48538a7691bb0094011800691a734146a785291a8923366808d390a5234c2464cb35165e0cd459848879ef634941a18f6890c7379c43190cd1a3d21ce28c902290d706f44864863a1860cd468c4857859e0b52405c8ad08ca2b2a3f5c86908de25f23edc88708de28f23dbc2231f6a279a3d1c105003d1e364e4846f10e91d6e567846d08ce2a9a387cacd23162bd237cc46f10c51abe233846d11f5180e46484671199163623489fe8a27218423789748a232524233894a89db48641d4441f88a21222206c53121a613b214bc57f1f750a163cc840d0f3508863fc8221052e26ac3ed828511ba107c4ce4285844226741108297050a268c3ed91c913890a1611082970fb626ac2cb87050cf60a148028872850b088414b87db0b2e1bec7fe899d138a02cc4eb8231020e08641424297844215fc2c886fb1ffa144428982970f6d144e11085110fde144c3d1857f0b221bec7fe881b21b22672289c99d103615fc2c887050cf61bec7fe918508da202a288c221133a15fc2c886fb1ffa08848af8ade852f46bc4ce4267832645f2110c2210fba099c1108297128e237c20fc5970e0a19ec3808641055e063c0dc80eb22950a5e49c88d3031e452c05989a884cf0a5c2cb87050cf6099c110900510e90a5e133822110d5099e13382970442165c382867b051a49144dd806b1cf20abc1e281550b1a310c563813a84cf08844f185970df61b6436284b904ce26fc824893f03120bc4236893c852f08844d642678972064c4df422184ce088420f857f0b221c1433d87010bbe1bec7fe8297055e047c7e687d0852f1c4438782af0a2639e424b808b052e48142a3441f8f2611bc3f54267844215fc2c887050cf61bec7fe851104ce401420f88688a7346bc42842678a2208843c685330afe1644382867b0e02177c36a86fb1ffa163c13384f7200a151c29c86030d5e45248af88ac8d5f146c7368f7d1e720d34919460390c610c47e642218afe164437d8ffd04421abc30187b9235e1f4232cc35506b6342479986591e61180e30187d08d5f08843f845dd89c2432a289c57f0bb908863c6857f0b221c0436a86fb1ffa163c1338221042e13dc79c8f37083e144a331c75b14ca377c236925e8a27163c42b899a883f457c202d1af121d0886288878d0afe164438085df0daa13dc2a385390c0615fc2c886f90d5e198c4cd897d0b1e099c4c48221019a2534202831b083e146c220898c883f144c20f46038afe1644382867b0df63ff48c28fcd055e177433b9241015a298a288c78d0afe164438086d50b1e099c28882170c0613dc2c789551e6e3ce442bc51b0881180e2bf85910df63ff410d91bf22be23aa288c9570b1e1e34133858f0a2211044c68a408a2315fc2c887010daa13dc30185330df63ff428846039472180c51f47c1a27e07fc74c478d929e1e34668857f0b221c1433d86fb1ffa215c7f28fcd200a21823c6c94f0afe164437d86c51e562a1c0c9878d08de1f02543c94f150e15fc2c886fb0d8a3cac0c987050cf640144344a878afe164437d86c51e56253c0c991e8929f3ef441d8fbd129e15fc2c887050cf61bec7fe8a871332457c8d79185120d2a1e7de894f0afe1644382867b150e0aac14991de950f253c2bf85911f7a1c1433d8287055e2a1c0aa8275960209d2902c53d0c513ef62bf85910df61b1479586d920fe42747de91e592fa28de236896c929f215c2bf85910df61b1482482f11e56062425c86d91ffa47940e48193129d215e42b8a36a293163c220898d10b9220e8a488830fd547ce8658c850c0147a642a846f12a1))) (q (q (ReplayFast.packedGroup 6 0x1ac14688a1193e06640cb84e120de085481a81c50f4604f42fe801b018517f6146806b193e06640cb88a109c241bc2fe8215206a07143d1813d02ca007c81880a119f11e8e1b783ad0f4517f62fe8c9f851a01ac7c148a180d614cc69d806b101a3e048ba81991cce180445083828c031804837830707b92e1e33d918084e309c40568b87210509c6035828d188604f40aa8270944b46bc0c78a2496d30e4c1874b3d810e18a20b1c08702c52b1e2bc84eb0b7215d220ad119212a2b1c20a81a089a302cc2684ac79c9606724d0cfe50ff61e924b5c4e1061d251664f894891fb25ac0c788fc925f11441bd48cf88720f4c5b448c980e22b1c09f466fa12a066a23dc47b128a064c467447b928a24ba1e3c375078e08142ea43c788f60f1c00b85b30ad2158400d801d0baa187c5a08feb190a2cf428b88c9165e0cdc2fc866f16710f1e1e3847b840217521e3c5b500362cb485a821104160ddc07f8ff9078e09b406a847b134142d62b48561088e3e9428b82e723b5425e2e58af4a07b059457a4fb58b0e3ed2774c4bd0a32161c8dd820f0652454a0dac1a9036a46ba360cd5d20791aee2c584bd101a489418691bb0d762d220e8c19303a2194432d86c1237e154c88f47e18fc20892676c18f13f337644fc8abe927b0cf44a947d7927a3ba41a3833b19d90a3e20c87d6826304c4147508d92c641f44fe4d738332065c00f4d2384be1624134495391ba0142476c04500b20ee48234683871e0bf619a85f30d06410c16c815905fa13bc6b948c5918a254c0c788ec9a3b146483d4975920e063c4ba4cd79a3a348c2258cd6a11714c489d5085851641b62e78c14a0ab460c1945015832a087485a4dd189ee47f47e644f9896e13e2365ccab0d962f2a662c921172532ae1d883870c6d329e02b8696801b182c3428401077e00348784c7183de31ca60ec0ef202a03a46ea40ed98e237446538c1d01da32f2653cdd1194e32aa64fcc9507fe390c64f8cc49cab07a410b4e0f9c1e34140708e54a0a31a7410b4a3f947e1e3a819ca7b1ade296a667ce17159e038c0778ccea047081c10081f293af004c4eb5011840609e26a6c5891a99401601f80451a350f0e1e183c11ee13fee400883f063a20b27dec3c9228129162b28a449f773c1c1df8f0e9f6b14642d54fad934e201a7cdc543088d297e1468a5e9f0b0a3429a806b1b7d3e0e29992229f03399c00f819918310b2e15182ca95d316cc7bf425584aa15d2368c5890b9616aa296c6d10a5913965748fc909c9105683b84149ed314c46df49e7860a0c344f34f578326482a78dc1ff227d3bfe0c881930c053b5e27f908a9d9b42a409f47a98322064c3d444c794d2131c06b49b9851609444dc82cb040e04940fc4ebf8b7e171c16a4ba992ba475a587cb0f08ce2b82542cbbf19f129162b7857323f526464c8846712f528ee51d846714891aae35583f8942335bc8ec492b9256119c4874803a3ba264a3fdc30904411f960418ba88bfb01ac1468e3e8207040c7f3450f8a2e0d542874515873e484a20ec13f013a25e2184c803051617f43fd8a850b1e1324132841d0fca1bec10a806b099240d489f81bb0312446475481771726007c09e830901ee40c461085148fcb165c2c9857f2469145636286671e56267428a8c070fca28426acc35b06ba432a5b3cb470dee2d9a3fdca850ff6119c6ac4eb58ac24512720c09b082935664be91f9121d2a1640181650b9e0a2c2c787c784ca215a2fece2503122a146ac85fd0f8d35662cb86fb1ffa38940c48e410d8a3562720c969150b200c2648e411c4a163c5424ea9803a451a542c1650516099471f81e71c991f8e2c78a850fc51fee3fd89929c9707bc71f4e41833a3892034c0690629200e83f87ea8ff747e449547978f2e41b43cc47f39012205c17987fa898b200c3f94187898a061a3dec1110f79389671282251369385670a8e25a0fe479270ac22515490a5e4f18297126135be17c82f514c933fe539907f12d131560d98b4c909300540d8430b8516351a112c7ad097a0c2c34c85331ff62124112828d245908962c59223006e089418881f505be08140d7851690f327fc23788788fff0a348ff430b8f5a1ffc28d830b0b1e085c4fdc2691e711ffe3fb85970df63ff438085df109219dc3ff913724591ffe754846d12da281c55f88fe84f7088c842827a8f5b1fe4720846d1c951e761348f7c885b10b43ce430b909233fc916828b0f5a12f46b7851b06163fec2c5907b0ffe08240c383030af2279c62a90328fff16e4181858b097a0a2c2bc89e718aa40cc53481ad04b51eb642482a31c4a48b4760858f0dfe478c3ff8e150f591ffe3ff85910e02177c2a391e51bce11b450389fb101d38969168d6b1d8138562bd924e99ff3b042c7922d07b2173c0b28441096908962c5831105be081c1058516830f08940c349298b16081c10590110305244664181a4921724448eb490582ca45d48c648f78f163852450cd7d020a33e244ac35b1c49212692588490af2225429988a10442320c47b8da314e923de0d28375211a1752450c8951d8216cc29985790d5a0882357c6af120922568f2857f1f7623fc236890e9127118448748599216119c494484b83522b6a424c86d044221642bf821b0b261bec7fe88950b9e21244258471114246fc2d98fef11ed) (ReplayFast.packedGroup 6 0x80c7814315818e0fac75683150c8e380a18accf501c203bc7278f0d175a0a061aa8f10818f0c5406389a319e9031e77c83151c9e01046d2808507d63ab467a80e11c06080c78180c702ce05b46508111093e39fc78780970b6d031e1408f051df20c547278cf501c2380c101803b0bee1bfc06345f79df20fac75683151c9e0a047828cf501c2380c1018f03008236940b48111024639fc04b85f68b6f0ed42db45f7810a2fe478383b30b6f2f340ff8ef6862b0a047828c0d181e42a47018cf501de16dc7868f110882035c00d801301b6166c53584d5062916de8548e0305023c140778f0d075b0d6c78843739e1a268c07783ac8503369477c82031e0616dc67a803f010a014c2fb8111172e17bc33e81ff040a1a5c1b98ef71e26053c0a58f0f0016393c73f8f0901460a0462845f787d63ab41018f030b6e33d401f838f010a014c2fb86a30d420c4c0ff82050d2e0dcc77b8f13029e052c787800b1c9e39fc5f48f088bef18dc24581688bbb035c72745b7876e081478943eb99ea05541f5458d871e17dc5cb40a5828a050c78180a51c9d15761a78f108a230ec478444c79cfe47c47844495a152393a249c03f19e9114e16590a0882713845c843eb9ac603ac1d6d0a91c050b2e0a08143058f39fc156cbbf1c9d08a611481cd116e061411491b3100633b451084671429087e0c786fb0e0a193c7fe821f03ad09ce1438223020e436c7f38291037646d2138ce731252061a114c2ad058e08a413888b704e624ac2fe84930e1d0b1e45b83ad04e209cc495806b0a6a17f414582c70abe156410a9035227e409c103911920ad0b1e45b8271125609cc29a806b075a16cc1458d47058e0fac20982ca858f0b141638a5e859714d422982150595114e2d982b105822a144dc8cf8882714d41458d470b6601ac2298e01027a0ac416390a90eed0fae495827304e222dc20985650ae60fac24a8215227d1256139892b116e41bc2d9827118b605dc10a90348827121c22a43ad84e222dc139892b0bfa0ab455b8309161d0ab6156827304e217342bb88b7051624742d98afd124e35ec1d688590c06087477f8bda855b09cc1388ae9153d09ce13886af055a184c53a85b3116e0a2c13985cd1fd229cc2db875a855b29d42d988b7051609cc2e68fe914e61d6c8c7858d1fe625a2139cf59055a1bec7fe841304e61632209ca75116e4824184861314e608940c48fb312d109c61388ec0855b3d642c985970afa1f8c548846915710a4e09e81bb22c509ce4b4907d0312089467f4271898e24ac45b828d0826119c1568229147609cc4e3899104e2284c0838495184109ce26382ad0826119c4958a3b04e6264414985dd043a09cc0c98bdb15b90ab6209892b04e6119c156907f12a1125670080ad02aa42fc7e64413898e2c3c263892b092a104c5234495916e17442ae91bd153d124e83f898a882724ac139841320fe1442209c92b116e104c4c98597193a2e1c38242ad855a125c2499080855b39e424a804684e722dc0548ab681ef420c32b9061043a0a3474c81bb04e63fc407b81551c010a4e7ac8229116e0a340838c2121b63804056829102aa0ab433a8ffd032608d2138c29304e117765098467143d131e263892a8b33169c7a344c7953e22dc76080a9051a1f047549119098e007c0b69094898f22dc76080a90f823aa40c485dd0b6615dc0bb817b02ea05e481a82030b3234cc6f786010b12131c12d4601938644344ef45dd916e3b043e088b70c0217740c48a21148e1ff4401460181520a3408387c10dd63aa45a991ca8bbb119c11b88b72462200c5238271142916ee26781890f8116de8e689688b1b16345058a008b1b119c2c64599840a082c81a43ad91c6119c472421fa37e08d410f867b0c860aac15783ad037110ee0c786e50dce1bb43278ffd0c7e19ec0eb91bf046a06e415582af043e0eb60758145173a119c87243839aba0dde33a86e523dd09de2c3844083f701d47f441db8b0e16a20e3c7bf0fea222c057895a821f043c054853321aa10c43e6853b038e08041078f50838f2b041028ed482fb426c6ff410f815203046ff8cbb0366385c1008e0880eb17e403a810f03b21752087c0750b7615b42b485610ad614cc5638305021e394c0fe410f83b6175203ac56920a616ec2d980a90a66043c0fd807510ee41d430f410f8b7616cc2b48561015214cc270810f03f22f841028feb088e2cc410091e701fe080c596851706ee13cc136904a821f02a443285d4815315e4146806b07063da41c18c43051a380404e80a917263a62054c10f0b6e0e0c621828d1c02027403585791e3635cc18283ad20de418c13b80a8821f16dc1c18c43051a380404e85fd0af215942b190530876043c60c86990b320c1c182801f038e05f42928ae3041208844f482611bb5043e1c18c43051a380404e806b1ae60eb408781c50877159c1c18c43051a380404e806b1d3240d46b983ad2022043a1c1c06b051a14cc2bc83830876007400d8017075a47cc25685b50bb910ee1c1806b051a14cc2bc843b095a40a45ad443b80d614cc1d58383051a14cc2bc8bf11a8e12944788d7324450e0e2fe860100d60a342bc83830ba235ec7e187ff13e610ec00d85dd818646421c1c6010bba203445087a30705177628f83dd0bba1f02450cd730f811e8e24388f08bfb)) (q (ReplayFast.packedGroup 6 0x28678580231c0617cc28380a11e1e122c24284611dde39fa2f9cf0b0046380c01580c71e0a2e5c2f98609058e0fdc05c42c78046380c0478091058d17d60118e030056031c79084ab070a3fb449785dd888a0ec473f434d869a2cea288c39308922f1c75645078046380c08e849101410ec60118e03022e02442f28611076203f2280c0231c0639fc08b8cf50102031c7828bb916ca3c2c24ecf0d092b12a41ed43b182960ec223cd2432019112667a80231c06021c22485eb0c5e11e4088811d1b4a11f6898806e88f30f6c063848b0936057c0a38f0e8893021c0118e03004a031c028833307b10efe0118e0302263c341df8cf4886f2f246d244338046380c3108a191df207fc1018d60877f008c701814116fe3c2c0438b651e0a44f47e28f07088a0cfc64c4391888a3f121bdc48b06f63ab4254839102a60ec21c8cf0d08fa4924782437b80a60efc02280231c06031c0a38083023a18a21b4c0231c0602441df80c707f611e42228fc51e0a3bd48c38b76855b100415641f183e20b7c2ae832883e307c4782848b1e1633d406383211e120d3e1408b3a864322ac5dd8caa83e3008c70181f11c9e023c7828f0b1e1a0d041fa848b018e33d445584330bce17ac2f68369202e1adc35380bb086e32ac78491ab0a3641fc40b41f19e0a3c2c24580c7181a303c67a88ab086617b41b486a719563c248d5850709fa29a2017c02924c900b61bd9075070a369404283d080470304114848b018e04440118da5025e04a47568e7f028200b4782802f1e16022c0af804b8c5a17a44558cf4805f00b478280231b4a04bc75681291cfe050409a82290222122c0638c0d181e33d4014808702be18b42f4805106660d1478683d9074643d2016c0231b4a04bc75681291cfe050409a8033022208a4016913d19ea3c1c24580c7181a303c043815f0c5a17a40178ec323ee0cfc77c8f0d03ee43d2017c5011df100b60118da5025e3ab40948e7f02820444114848b018e3c2c045815f0c5a18c42f486a7005a33d44a791f7005e3b0c54e8ef8805b33d40118da5025e3ab40948e7f028208a424580c702223c2c045815f0c621a9c31685e9026a303c01691f71d862d148ae802f153a3ce41a78bc2805f0e141cd851107a100b616f80231b4a04bc75681291cfe0504114848b018e0444785808b02be18bc019833307220d1c7888f0d093a3f540f8804b005a007a011c2290222122c0178f0519ea0c8475680231e160284165c333179e253a050c081018e3c8405085eb1e1e18bc8944023804639fc09583211d5a33d40178f050452303460782cb1e1a0d5c87a839f061e13742718ede85970204088848b018e44f4783833f1e4217ac31782cb02bd0ec6781811584063be2011c3211d5a33d40118081005e3c1411481110916031c08a862d0c5617a482c8f2100c20ccc1c28fe2872312d45fc894e864300bc78281110452048c73f8495018e052419084a309523c3c78690c70c1a40ac8fa844508963f14784432199ea020401f80531e163c44190824507660ec47838f09069e2cea190cf0b19ea020406385ef0bca31bc7908f0906662cec4a7424582921a5a017c02f012f020467a402f8452025c78690a91c9e00bc17881110916031c67a8bb91e1612a47568d530c5a18ac2f490591e4201848168f11070a4222068c45106fd025e24a802f022208a424580c701a20ffc1fe8f071e1e025c0918ead1aa618ac82c8061070a0e2c82e8f08812f00bc0888e7f0292025c122838500c217bc308926701f9091673f8097029200bc088839100c217bc30880fd088a3fb42248f0881a300bc08880c701a21a2c2fa832100c23c1c1c2838b1e123fb422285dd1cfe052412245dd822241740918f0f1d5a2dec67a40d1822208a424580c71fc218bc0688d531cfe048c756432185b20cdc19083c1098f3c4c1028ef889573c840408bb4890733d40638f211e723b7c4328da48143022c06380231e42179c2f590590c5e01846378115070a131a04fc08b018e1a942f48f2123ee369476188651df1012e050809f05be30346078fde805b17d4043803f00aa0e1476186b3005a012c6d28f13074230946c8807e8867031c45585ed0d4e32ac59d8f0885f722ac1c382db05f6179a1b6c36d10410fae0638483106e3c3a1b9d20d08650c5619f82b885830cfc1ff82b982363c82063ccf506e60fac75680c71e1612a415c83dc857744f478342b9818e3c2c0efc35d1e2104ce1608ef8818f04cc1f58ead02ce04cc06383eb1d5a33d40ef900700da380c00980e10bb9077e6078c0d07d63ab4063813303be173c0f7868903da26ba0efc3eb1d5a05a4099c3151e0e0ecc02280c7078a0fac7568c0d181e044409781251c0639fc0488cf5129e03840778e4f1e1a12ac0b681df0b6e3c3c09980db175210fa099c5b702660f1415c82bb01ae23c447583630e1626ba2dbc0d7014e2a1424141df99ea02246068c0f0bee0ac41608f03179a3bdc79c89af09c2077a255c0c707d63ab40978e0319ea03bc7868133181a303c25585c90b6e3c142fbc037168a0e9462689ae8b6f031c1f58ead024a39fc0978e0319ea03bc786849f1e1e12ac24585b71e12112c36545b7981e0fac75680c7181a04cc2e48cf5011204bc70181251cfe024408883151e0e0ecc022839d226a31c477b89af179a) (ReplayFast.packedGroup 6 0x2f2a020c04103e2121a020c49b16e500360118e0300f20104756804b1b4a047400290b1009636940208ead0046380c08e8005001a3c140188079018e11241c28cf5205a12aa025c0411d5a03547878147012e0e5c78580d50096044404b83971e16010475680d51e1e12441da808b070a02841e8809f19e9035606a8f0700823ab40118e031676491c1998e7f19ea32642228fea80970104756808b018e3c3c025849102bd03560208ead012e0e5c78580231c06031c06a8e7f00aa050408983b3008a022c24b862881ab107c04b83971e160034782833507660104756808b070a008c70180c71e1e012c0a3849102be0f4408986a51cfe410c1568f86812f035404b8f0b00823ab40118e03014203f47838fed20ba111473f8101993233d207eccf5012e3c2c0208ead092e031c04b8f0b0766011406a80411d5a008c70180fd083e39fa07ec0550282044c59e40d580823ab404b8f0b0116008c70180c71e1e051c24890ff0097003478280c7009502860068f0506660cd459d8f06812f0104756844900f1010603c80411b4a025c1cb8494812f01e47858097069e3c1a04bc0c7001a3c1467a88ab0bd2022401f8079012e393c5df8e7f00aa02840a682d31e1d02861d99046812f0ecc03c82c7018e00347828cf51156179430585e9011200fc8788f0f093e121473f80550292411a020c00d00820ccc59d902c8083008c0068e03008239fc08b8cf51e0a00c406384ab070a1402020c05300f2008c70180c7177e393c04781c31e1e054402080a11e0e3eec200809716bd010603c8bbf1c9e070c78781510046380c047804100a6003478280c71e160014042811101aa0ed47838b3b06660d54805848281ab0cd41d980bba1e2100430a868f1765003603c80231c06031c05d8da5069a3c1c06a8f0b000a021408e81171d5a39fc67a894f12a617945df8e4f001a070c78740d580f20d5c28840bb80f20eb4612407981763c3c03c8e7f02023694786836b19ea046c7858ef9072e028454e8f07067e0354088920306d103561fd80231c06031c5f98e151e0a0fd41b98ef48177008c70180791cfe02440808da51e1a303460780d5072e0e6c1ce8f0b1e0a02ec0358cf50112181c08986891d5902ee01181011b4a03541cd8f051c0601e473f8091070a0e5c78580bb00da04440b58ead073a303460790ed094a08a205dc0231c063c341fa80310682031c01a8cf51d8622ac2f38681202e0bfc0c980ba81ab44c48e28f05089a008c70180791cfe02440808da51e1a031c6068c0f00de04445bb86050c220dfc5808545088a03f40a4814b1c9e3c0c5cf80d482d7008c7018f0d00f239fc04880c716ee1824219415389460f6a03cc1531e1e01e408890fb003634ba03cc0791e163c340808da502a63c3c22890751e0a008c70180c702d6393c0478b770c0a1a148b492471e0d05ae0a98f0f08a2028c80680dd054a475a0a9c36b00f23c2c08dccf50112046a03cc1011b4a0e5c03c811108f901e60808da5072e11f40808da502a63c3c1cb8f0d024a3ab41be848f0046380c06382d705c20b9c7828f0707ea0cdc1fd807882a7114431d41019e1a008c701805b005604047568083023a05ac0028f0f02a639fc2288fc51e0a0fd40d18e4f01be122c24241a388a211e45f4415382023ab40118e03023a00147868091028210cc3048cdf077e3c143158fc5205645fa080cf0d0046380c0638cf501020404783833f1e42054c73f811716ca0ec400283911e09054e1b581531e1e11447e381a282030dac0a98f0f19ea04049238e7e82030b9c0118e03022e04042fa41a38046380c090800482d70dac0a9ccf50102046a099c3531e21046e7868f090046380c67a8025018e046c7858347091a0ed402885e50bda1a1435383d1070a04cc7828ef522e23c1a099cf0d02363c2c2468cf5068e0ed406380231c06009402885ed0d4e0f441c285e50c163bec72785eb0d6e00fc83984450e1a39fc0518133061e2b1459d91ad1e0e08941fd8434826733d47868f0b068e008c70180c7004a01442f286b9091a0ed42ae8f0707f611da08dcf0d19ea046c1ed80231c0600940638c0d181e0e141cb8393072a369478283450956044408e8ead026605aa08dcf0d0046380c67a80c702360f4c1c98f05068a0fd43fa411b99ea046c5a890f31e723b7c1a58a9d1e0e0dec6d2411b9e1a008c7018025018e3c141a280510bca1a1477a8f0701430b9c9358f10805b046c02840059df217cc1658cf50be6028401e80231c0600b40488e7f000a023478580850056031c2558f21070a0e242f48f0905c2321449781771e1e3bdc1da82031e06054c92840a1839e33d42f980c705961bda016c5f31e16008c701802b018e00b478680a105c20f2c67a84ab0dee0e140e68507039e00f40d1831109c20d9a283c0231c0600ac0638f0b005a3c3405083cb19ea12ac1c29170839f016c4d781ff039d0f2e19d81011e0d02860168f0d1e16008c701802b018e3c241c48cf5068e12aa016c5f31e16008c701802b018e33d40168f0907120b2c255402d99ea17cc78580850046380c015805b018e0d34783894f127a12ac2f285e7070a182c30890170172028475683cb005a3c3c8788e4f01ae2efc053845720e500b601180c7010a016c1a68f07127a17b435383b305c2127c01684850bb9))))) (q (q (q (ReplayFast.packedGroup 6 0xb40888005001a3c2478382dd008a00247568059018e303460782b9185e369480b81251cfe024400880b71df2062c1648ec3006a07da017c94f1e1601040068f09000a3c1c8a7868f0bda00ba016c0051e0e003478480231c06031c0188f0b19ea253c0128089005900c601580db00123ab401884a9005630346078076806300240b48eac800b00c4002802b181a303c06d8077948a008c78680091d5a003470180c702ce036c5df88a30ce639fc22d87a5050a0f9407c8426806300140048ead0056003478480231c06031c06b8bbf014e18e473f8f0f08ba112c216400580123ab4015800d1e12008c70180c7022233d4012800501ae0b1c5df80a71cfe00c424f84a91e1e3c2c4a7814d0896022479340058056001400980d6800b3c34015800500ee036c6a6860e80ef104478640059e0e3c341fd8f0f00563034607800501b62efc522803199f20faa002c11100123ab40158c0d181e128c25280d7000a0d8400d8da51e0243b41d283168057393c783800d1e12008c70180c719ea0094015803100ee453a018ccf51e0e0024756894f067e3c348328f10805700c467a802b1c9e3c1c0048ead08020ffc7878f0d00fe0ccc7e7894e80ff0024756849f0046380c012800d1e123c1c063807f1e16022402885e50cfa2f647d0407f9e0e0024756800d1e12031c7e3807f088a0e847d08da50d3617a479040318046380c67a8e4f011e00347848f070772002475680c71e0a40b405d80311e1e0ffc1698f0c80ff0024756849f07b500ae0118e031c9e023c0068f091e0e0ee40048ead018e0e140158f0b00fe3c1481680bb02a63c3a018c031176601de345868f1fc217b403b8c8080ff393c0158f0b070a3c1c03f8da519ea003478480c701060b0478640838012020c756407f9c9e00ac78580091d5a3034607807f1df1020e1ab8bc680ff2fcc01b81f7059100ae1c2800d1e1200247568389070e36947828037220239fc0158041811233d2015c3c50046380c0068f091e0e0ee40228059018e33d44a7802500a209142f24009892600ac0048f0b0922022c0068f090776051c02c80231c06031c08f8628805f008c70180c7159233d2004c02b028e003478480231c06031c0208f05006200bc004833306a233d4783808700a217a4476400980823c14015800d1e12008c701807f1b4a020c1c58bc90bde124c004407f808201fc783902d013d01fe03f8097005d027e0118e0300823c14018802b028e003478480c7013e23b42f4805119e9025e6068c0f0652005c00d809521ee17040968109182201b204ac3a30d3a01c203fc07f001a3c240208f0505b600ac0118e031cfe112c77786270c4a2d5c179810080ff008c70180411e0a00c4015800d1e12031c04a8e7f0122044c225807f0171025604f83dd012a393c24580231c0601047828031001a3c2401583bb028e11cc02c80c719ea00fc59e9047022217a48ab805108aa40b41f48328812b00bc1ee84a70916008c70180411e0a00c40068f0900560eec0a38059018e303404780df012a2d7c0888da508023c1c194801b002e04240378a5d00d900be786800d1e1201640208f0500560eec0a3802e80ff43a4777404180560104727807f0046380c047800d1e120eec0a38059018e027c5af407f88020aea020c097066601040068f0900560eec0a38059018e303467a803f010e01fc73f8f1101463c3489e80a11e0e111416e9157201a2cf4476848b08ea410c19384ef0a4a16846bd83d4814700fc0068f0900560eec0a38059018e123c59e40a1a27a3c1c0068f09012e33d4043803f0666010401583bb028e01640638b3d2142122c1898fa1070a0f5203fccf5010e008c701803f001a3c2401583bb028e01642258eef0c4601fa04bccf5001a3c2401580231c06031c01f8025010e014400485e48127009403cd26520d2286a020c0231c06044408e8bf31b4900ae0068f0900560ef4263402b822a3c0c0a280411e1a003478480590046380c0498da50056020c03c8cf5007e028a03cc0971e0a0104786833319ea0cfc03c4093812e3c140208f0f181a303c052833301263c2c5308bf307420282052c1151e0605140208f0d001a3c2402c80231c0633d401f8025010e028e805926481430a3434e84a107ad025e08a8f03028a0104786800d1e120164017c02f19e902561c58b9c805f00fc1a28087201600ba049cf0d06660d0419d8f0500f32f3c78340419e1e0104049894f1e1e01e406940939e1e01e40118e03018e025c67a8025010e01442f390590126126c1eb8385074210da049c0c70046380c7878cf5004a021c02885e5001a3c240208f070772011402c80931c9e050c34b40939e1e025c0508da5006e01e453680411e0e003478483b905ba031c0118e0319ea009404380510bca1a141918581008a101c02c8c0d181e03540a080a5028a39fc78180a318a208441278f1305c613c400f81710ba6024c04a86b1080503560068f090772011402c86968143008c701811d0009027e0438cf4812f027c03c809707b9027e0068f0900823c1c1dc82dd00f23c1404b809f008a0164785808b08a5027e189800d1e12012c78583d7070a2f641b8404b8626012a03cc3ad00f20eb404bcf05001a3c24063848b09363c2c1908cf480f3077c782800d1e12031c7858cf51156179433e804b97b2) (q (ReplayFast.packedGroup 6 0x52e0b28aa080ef01dc0a581d10a3a2bc20e8c14b0b9a16a42c38af08307086c08b4181952a11b455e4077829617343398a6d00ee16a42c38985104e2744171821b009e045c48b407780ee08a2018c1530062260a0a9c193057101de022828b0ce601dc8ae83c70baa0acc5ad407782a605942bb8ff50a2a17347c48673008a0a2c06d859d14da16e429a853100ee0e8c1ca819d0a463b748ba8489089e041c0619055030600544a5822d059a13ec0c082b31a5607440278dbd118208e46668c5d0c3907463e887d50f66209485b8828830329b4166819d12922b9c68782cb0c3a14a40e8415384520f647fa414b8aee13bc0a58a6d03020b8c29180a90a66054c6d1822885c717342bb85a90ac23f0c1ec82338da63f244df4181829613bc14585cd030215942b585a90a46305481e81810ad60a2c2e6814b09de15942d48523182a29b433989890592013c1ea823312263ef41714233831e08cc0d490d7235d08ce4db8469139906060a58a6d0ce601144c482c9009e08cc0c082e1016606d44de418194da13bc2bb88d7120206a421280b3167238d4703859d030108ce0a58a6d0ce62624164804f0516173405682e111ae086c0d482330326245417d8c151672109448042fb8b9a40f453688f90792244c1ea82e388563522170c18f17a608d216ec20d063d052e0a589890ce6246c0da89d485b7235c5338914859f081c5a7891a85931f540da87b2858345842a8905b12f2467c273414b8296147c4c486730581052e4c48673029614cc160c9d515de2bcc25b911f187613da0a5c5cd0b5215840a54153808a19cc2d983c702a62ce41c080db056a17c4594836c857711b44b74045859e19cc4a382c9057626a433985cd008a0b040d882db05161ad216dc2011c210b5e88c8b92859f0b242e68fd105b6147c15d82cf05ad0b6e11482bb134e03ec0608e2085af17347e8867313aa0b7428f89b305b60b242e6867313aa3f4428f89b3063a26a416b42dd8ce6278c16482bb1b710b6e20589c885af0cbc7b742d38ac23fba167c21b035206d400282c10512374485d892c859b23ec4c68345067e3c52165c2cb1f1a0cfc69c42cb866e0d146a042c98452269c4d48fb0858f11bc45d42c1841a080416642bb8452269c42241d18f661f440e888248573063c48a42b1958611b454c42ad915e2772149c29312910a96118899c853b39740708d128527307471e412382460302011c0231c750a16795899c8503161c586427b8baa01d410b424f8f7215dc2e58a5d100209ec7e180f9049e406c65483431abd09ee00180f884b314d48b385690bf22c9c2918ea916b608441068d3284af1b0c36784f8849f1f7c2378790848b41fc53d41fb8cb61bf481d822e83e300b48dc41df805a062a0edc6c503260c620e7cfe506660bd417b84c5112202bc4b241a38a3e068a0e1c5632205068e63d88ce8087010c653419ba22a408a0c6c56304ad062e25e8d1c82d70b9c4f9870682a31d740a84169807a24e20afc5191535054e2d983c71d1d00b628c8ee9101a00b480141518116198a0a6c0a90449052e1458c36829303047114147809e33f20a0c3031cd904ce555827a825b38c41a18e28823b397c68a80e11c2d046e5e9907c822f063c5e991be822b064c8bb84d28227387c2d38e2e820334242d38d1481fb013c07cc1930372356c31e40df85ea064c6a1826681ab470c2a340d3969a321c19c8c7c810b02142c640cb9b3e0fe2063c12502cd02f67d987d48177210429d883e817316d4143915d030902de28c81da814b10e411440a398f608a2050c1c708620c744d8409fa39e066a04ecbf51aa502660f281fa812f12ec29684f4812312fc2754083a13a24c40c78998805f1ea4017407f816202bc49f407782762d5404a406185060714150827c809714c42d98579015206146d19137044100ce019809d025202f2022c1a900090106146806b05263a62016c53321c646e46b8803d16dd00ae29d86e28047217c66e401180460044016819300610046016802b042e01040228333005600b42be88db16360edc2c986fb042e09a43d48f390a420d6c1aa84ef1a123cc47999005004e132c16c83230d0e064c0c8818d0e5e004406583e71cb21bc45df80991d19011610b852713f5010613487a908363cda018c191119500b610b802d033a09a4764802f1a1203a40778e5921523842017c7b5031e1f22016c217005a14844fd402d8056165c382867b00462314157821709de09a479c8f370a4e0d6c1aa835d1e623ccc79a8d090cfe0ecc6d8865901d6039470882591cb1008e0ce80228057067423d8023842e09a4764400d8b8e16fc1678ebe8013212c4e4400580120014006855d1e0900360158f0d00120ccc0118e0319ea0094002800d1e12031c1fa82fb02663c2a015c00905020012004c02f005a3c2c0158f0519ea0024756834517de3c32017c0c7100100b60068f0900563c1467a80c7068622ac19085e50bce122c33e804b1796429c787402b979e0016017802d02220024756802b1e0e008c7018c0d181e33d4012800506660cfc8168f0d1e2212a482f90ad055200c40208da5008a0e141cf80610b6e04f415885ef1e1e3144781866d046e0a72022c0091d5a00bc67a80051e0e0cfc24e404189520e846ab4031810236941d083d4800b008c7018025005e) (ReplayFast.packedGroup 6 0x95c61f40df98f60cc206cc165008a0b0c33985cd0032036c63d87090d6a1bcc0d88181128901de02282b50ce6036c63d857700ee46ac0d2824906620114754834e80ef059402282c30ce6006406d8c7b00da01dc8bc806f1092251203bcc7b008a19cc03b819b0586006406d8945014319cc02282b50586006406d8c7b0212459c0f08543042501de0b28045058619cc00c80db18f6067403b8df900fe10c47f280cd035206dc0778e4880ef230406681831bad01b60a586730b9a011400c822901b603643e880ed057e01b405b81a3182a0cbc084406d8296011406c87d10ce6006411480db01da0b0c06f80a1069e081c03b81bf18f606c4468801500da2d3a0dfc1bf03860a3c49d414b829603020e1c0cd1c85052e33980190452036c06f80a101b21f44145814b02ca2ec465f906d037f23047fb8961118d060e3c581911fc9037e1148ae90a6a0a2400c867322ba036c06f40d9803219cc11480db01b22ba47bf80df81be0f4c08483c70651037e24486d681b319cc00c822901b6028406c80df030631ec1e981bf038646ac1988017060241320e1c0c1038637e20c1c18301be036411480a10ce6006406d80c10386020c6fc41bf8326441c23789748307037c59d818306522f3c2764183808a037c06c8229014219cc2e680db0aee0cbc19485870e120f1c5e885a9043206fc1a7802f19a208bc32e86c910021ee45ed89231035037e11486730aee052c7fa80df06520f1c8b08da307463b7206fc5cd0ce6006411480db014203640a581650aee04246d180df197e200441d81831f3e1ee430e8dbb0fcd036633985cd003208a406d8577016e068c298832f0212368c02282290142030429885cd0346006405b832f0aee042416280fb03a23b4a050c0190b9a19cc2bb819d17fa02dc0d1853101b20cbc0848da30141042659c8b2507fe2cc2050c04516b219cc06c80a109c214c461481a30b9a02dc197911520da0afc08480ed0626200414e82cc814301140d185310b9a02dc19785770b5215840738da3058a02820e8c18f11ed02867a48e17199e02820e1cfe500fe47343e6418399e21f5c775839f06723b920c0c3310a3a1bd206fc0df005d039e0608b9317fa446403a8fc281bf063c4608ff711e902c677280450ce6289c7248111055233c401491ed21823a9a03bc67301b605940764073819a230200cc0190b9a161c2d4851d0ce629b403980b1032601dc02787d5043608bc32e86c909a60bdc408407780e602c417180190b9a161c2d4851900ee19cc06f819d032632b403f81830f15037e03980b1032600642e685870b52146428e82590ce601dc00c85cd0b0e16a403980b10a3a29b406f84b9239a359417d87d481bf274c06f8a9681630b8c03980190b9a161c2d4851d14da146403b88251162013c05785cd0b0e16a428c88250a3a29b465c8425157501ce03b80c100e600642e685870b52147453687d1009e25bc46c8cb880e701dc42e80b10fa1006600c8673008a01dc0e180730312039c0d4911901b24454379818103a203b417f82c3063107460e186730695060600c867300ee070c039818901ce06a488c80d9222a1bcc6578e071baa03a41a540e792821f5417d8d67139d006600c818080e701dc0608673008a01dc039801903860d2c07382c3057e074442e8967057202c6058896e85732174003805d063e232a0e8c673008a01dc03980190386036c1a580e7056a074415f82bb1162273c54980af03523f4c003865d00ba1b5448a819b16f20ae215dc2bb14ce21c215dc4b7015e35920e8c8b3130a274454a8aeb015e064c0038dd31bee017411c8917033637c2073c67300ee070c1a580db01ce22cc4c28aeb015e064c16540e78032039c15d896681cf19cc03b807303860d2c06d80e705f602bc53388b081cf0b2c0a981930336273c0d48de51c0e039c6ea41c38ce6036c0e885cd0a3e16a42b181c30ce6011483d82c900ee030403982d305860b3c1a742d383a2173428f85a90ac6070c339907b059201dc06080ec838719cc02281c305922ff406c807703a2030428f801900e60b4c16180ec85931f44164882685a7030470b8db7199e1e2c3cd805d1009070e2e681d10a3e0b4c2d4401983a2173400c851f038616a200cc019033a01dc379817b908a0c8200cc67301b619cc0398351040e06c488a8201033600641a580d9169e245c16d88ca80e7074403b85cd0ce601cc0bd820703624454100801500de247c03640738a3e16a42b1910300e645e483d417b80ee0d34379819d22323aa44328035034205e40bd9179008a19cc06c80770aee2ba41f6834b199e16744228b210ae90d361a6835180ee011433980c1069e1f443ea879b104e209440881a9032602d46f8434f81da0b0c149434d8ce6036a1a5c7d10faa209c5338824864f1f440c9880886432c847bf431f9782081c0d8819b10ee48ea18cc0ef1b690c4e01a916700d901fe3dd807f10de02cc429431189be148a14ec0ed10020a7451f42cb9bc637f40738dd2853b265c5208c7483a320b453681d100ee19cc02782cb05f606a433982ff0362080400c80d9053a02b471e42ff99f6038c06d8cc085f72504057887085c701dc06042cb94da013c03b80c101f632e215cc5cd1fd213dc57641d194da01dc413804f130a209c45980af14da030455e84251971))) (q (q (ReplayFast.packedGroup 6 0x172c25785c718f601e40688af7002e4342068c053018e001c068905d06c1034602c80531b9a372c6e183f3071a1d7a03cc5c70872016402990ef199647c40038dcd07e61c6c0718bbf1b01000606c8097018600040aa816308da1dca000c4390b96122c08884b1206e037c094833301a2000403d805900a637346ce80791945037e21c85c7027e298447384e90a6d0366061809718f610e48ae828701b2037c08d812b177e04c208dc439050e31ec08d813500e2004c06b813181da066c3e8411b8f0a015402980571b12081c1058d871b2e13cc6c783531b29037e8ae85cb0aee0154029805721da049c6c481ff1b1503668ae87850b9615dc02a805300ae471c87681271b12093410582071b2e361c27991ab1b1d030e3a183850b9615dc06185c70a6203640d1811a81b3171c06c873681871d0c2e580970872403c2bb805322ba41ac87681310336001c0598772812f1d0c06f80c30b9615dc0a5809702ea067c0d1cf9f0f05067e02980570eca1d7c39a875305ee43220bac05500a60e142368463061e1cdc3b787550eda065417a81071cfa067c6c640978b96015460a80b70f0a05d423680970ed61d543b88107065e0c7429d85431d3505d602980570e6a1d9c0e9864d1301025e02b84630eae1dd43be831d0b0214ec04b414b8186172c0a540c3850e030c143817481bf037c14380c302ea1cfa061c743033602cc061874a8337014c02b87130e2a44ac335865303a5037e2e5874301be052e0ba846d0237046c3898719182a052a08dc0b301861ccc3a28c15023505d602a80570e6e1d1c0c78702829705d408dc05300ae02cc0ea80c30e91037e2e5857700a6015c06f8155093e046c2368163182a3e7c3a7814b0e75058e02980570e9a1cd40a5c1d323d60aba08dd15d0e86172c39b80d90ebe118c3b68107225e44b429b9171041644d46bb40df8e86037c39b80d90ebe118c13a876c81bf09ac236846101be30547cf814a81ff08a42e787890aee006421c80ff02c6066c39b872f0e2602cc23080c30e6611b439a8f9f0235066e02c817d0b662ef42f88183864a3fe20bec57722723f0c0be87550ee21dbc3af8c0505ea45920bec05900ae11b43a9876518561d9a0b1c2290f12058c0c080ff03063dfc236817c830711bc3904181a0422ef20bec46f0e49058e114878901fe1cfc38d87370e4e02bc06187470b6a11c47bf875e81ff03fc3b940d9982a1dc406c876e81ff1d0c23781cd0b9e058c388828b01fe11b438c8c1502eb1c7c06c871c82c711bc0e6805300ae02cc0ea80b308c2030c236811b0e461ca439285b5050641b208dc28b02ca03fc08d8749029743ac3bd411b82ca0a2c2e78c1501bd03fe02b8bbd20f203fa06fc74521d61d8a06cc05300ae30143269124819b10f400c40c38cd244aa058c97b081e261a03fce111cb203846844077a15e07f200fc01f239609fa037c2151d7d01b684c82d4808b2e045c185c8806f1a0c031402382ea3aba00cc229004600640228ff4803319cc06d802300da00642e68673006e02dc187879700de071c03f81cf083239ba037c06d00461e5c060888900de006201bc023065e01b401b889880df013c20c8cb8806f008c01b804580da0f6201bc0450182008c03680190b9a19cc01b8ac5036201bc4008233063a25ac64a82c315e901be022806d01da0d3c161896b199d00de011806d0d7e2222011cc7b00da00642e686730aee036c03784b1207e037c0a580230312067488c828922ce0df40f482d10542122420a8b93243e211407683df0fa21f9c10e80b11075008e0a580df00ee173403784b1003219cc06d8c7b0666122c01b889502fa030c4a280d9042a008a058c55717b620f2011c045057a01b415484890182044409d8107119224bc0108023010632fc3e887e702c6046a011c0190ce602c401788c1004603340d98cbc8163044465f8d9901623a8466d8bb71d45030e2e68673018603620bec5cd00de31ec036867302fa0b7491d81b082fb01140a580770b9a01bc2588019207e19cc06d806d0aee251416281ed0a6d00de0a580df00ee01bc63d80370aa1030e16e86b5036100de33980db00da0c5c82d80370185052e2e6806f096240fc889851f01be19cc02280db18f601b42bb85511996052c5fe8b9309c603b476e82c514c61e9a0a5c06d0b9a01bc258903f2226147c06f8c7b0aa2332c2d485630ce6036c0a582c10181052e03680ed1dba1e5a084cac104023d4206fc07701be147c181836481bf005c2e6806f096a011400c867301b601dc63d801d03623aa44a28577096240fc16281f722c2036633980db018703b476e8019018621146fc40c38fa202860c9883a80ef173403784b5096240fc0228c7b00da15dc06f82492112006c00b80c300ee3aa476a82c503ee3b74422817c80ef173403784b5227a037c258903f2226400c274406f98f601142e6857705860afc037851f0b5215847f4807701be09248018ed480ef1734022806f00da147c2d48565058631ec1b384a324a611542a1851f00da3d448cc8de680df059402282bf0ce6006406d8c7b00da01dc08480a122ba06c400a806f033614da050c673008a006406d82c300ee2514050819c80ef011406c80770fa2059416182b518f600643398577063646ac0d2824901be3aa45e0807f08623f942c281a90326) (ReplayFast.packedGroup 6 0x21347ff888c829b162c13841418a6212f4055818909d60bc4237887d07c21f1421440ab8186015437d8ffd20fa1f1411a40598156068c25e8059029a146c8ac80c30b1605042da82230fb204cc8018bfd07da065c3758107145d065e06180ab097a01640a6858b22b2146c0d1814102660a1c517413384460a7c14181328283015437d8ffd031241f40cb84270281065e83e89ef08da27b20a0c0550df63ff40c4907d17fa08bc5c987e70a9e466c0c4907d0fce08d43de822910f60a2c0b28c73177e26b2055c7f90a3614cc2fc84bd028201640cb81990186015437d8ffd031241f40a6857915c6219c6be8fd7049602ac2fc858f04d2228c3f38acf222610fa0d1c14d055245ea0cfc8d11bb22532061c22923ca067c14880c30a6215e402a87050cf6068a061c5b30185068e4be846f055621a46d18956833f4794061819f015212f40cc85790b161edc73985b32226162c2c781ad04d2094a0cfc0c3033e088c88787ea833f23448ac80c30b6614c42c78579133a24a43f5894d1b4606f410b82691e45030e061897c83330664829822481871184061419b855e0aac0eb81450fc9060e83e8181846a02cc3f3417d82ca0a2c6d1813920ee19ba0bac18903f61944049919d08c606ec5598c4719da281a000c0010c51058e000904482b700046ef414d8a36120479c414b8b1612f411185b50af247ea0a3c1af1d2d04c610d9150825714cc03a89108253063c566411f8b4e218a07fc5991e91037e8738d3c81a3013c1a481db0d21010602085e312bd025e05280188127034458280df012e29c4565809315f6147c114835f0ced037e0688b05012e029453840c3818603445828589012e29c428f80d9a35208a2068c98f01b203440c7892481b3469c2c986fb1ffa2b2c11a80b31065034683f8afb1596037c33b409781b22c14068809715f503464c78833009e036458280d10b2e1c0432080ff031206e207fc0d9160a03442cb86fb066608942068acb05e202cc2149001056d037e054846f1169036606f8833009e036408f80ff105e263c4ed821b025214cc08b892482530ccc06f81f101b1047e06c80df0a3225c441940ff81b2037c4c7883301a22b2c12f80b315ca0f8407f818b0a66062487182f1019503fe06c80df0a320ccc35d867681bf2bec41980d1131e064c2688aca8187030c57d40d981b2013c41940d981b22bec07c898e81b32bfc06c853115462c0c1e4853b0a921b9c3638a0915c9036606f80d90032169c419804f15fe150c581853b1a4d037e4c78a431066013c2bb80d101be2be42e580ff078a0f24551827b0b92046c10b81eb07e1046e0808d1281ff03444198a4301be2be402780470a96055c37388b50c7e1a4c0dc83490312063c17889250d3215a489c40e3850e457206fc3cd02b6011a06cc833009e037c4ed901301b22bfc2998b030a86085c29d8f5081bf20cc57f80df0a6624940da898e81bf06a411b84c1028d036657f833315ca139486240d191de2b2a061cacb0127024c5828097a0fe263a049c98f0126064c04b822907ee31ec6b38afe812729c417b809303120654492880b233214d41468e99227e06ec2338af922ba2c0c5a08c2a812715dc1f78092812f15dc80d8093943a08a440586770b963e7a03dc2e705de145a02cd08b0449015e0358edc80a702b4020404b8b8e0e9420e8e768003012c000878700a63012025c7870002012c029c6db0dfa0152025c0010096016402980570f0614bc2a685530b261bec382864f1ffa19ec0e9873d0e8608c4157822f023e06240a6872c80f308fc555404b8002012c2c980010afa1de2025c75100f2012c144800106121e0c03d85cf0f0211a43b480a908d61cb203dc0931fd1012e00083090df6199c03d873b0e62025c112872f0e6e44ac23784610e661c840258738812f1bec7fe818922fa1cba03cc0790ea1024e04b818080f301e437d407b8df6193c61140798cce1d0c895874b053e1dcc23784610e5a436c3bf40558ff2165a000c0010e5a11bc3b940018f1208a42bb811100f6015402c80570916172c000828d012e3f0c8ae80c303c603647428129024a382c75880d100f23cb419980931a05036604b85770b963f0c1bf85770b96025c7e19171051a45740f1913900aa015c58080d908a2471406b8e371d06015c02a8e8101be31ec21c85431d123a2c1ff8de708da1d8206fc05500ae481c743833519aa1c5c3a980e90eb23a2206cc5cb012e15dc7e180df024a036206fc5cb096212cc21c9206818715dc2e580971f86014c02b80c31d5636b48b88dab01be11446d78bbf1af210043bc40df86fe36b2061c05300b2030c146809722ba07746d940c3851a025c8ae81dd00aa014c0618d8a81b30dfc1be83e908ad03462e5809701a1030e04b85770b963f0c061810706fd030e1b78451177e15dc2e580971f86082c10391390185034621c817c818745c402991c506fa0bbc8b587850186034406c8c5f1b09036602983fd080237146e08dc90872379c7d282f70f0503463b0846d0ed5030e6d48dcf09e6371a04bc05900a616cc5de809703062d8a04bc5b300d6025c104837f0349025e5de805900ae025a000c05900ae00045de9079012f413c613400181fe000203cc125212d000604b84390186036400091c700f23284323824d22c20df203cc439238e)) (q (ReplayFast.packedGroup 6 0x9419f8c3c816302c42bc857706a6149a058c025189d0216012808116b901de0128c4f0af215dc290404580ee0214012804506a6313a022c0250162313c02280250af217142de85770a42034c064826504d2057415182d082bb15642af82b51fb9034e2bc82d701a600945be40d38af24464042835d01ae15dc5d78bab07ea03bc3fc881c816302142bc8b3f169a0d7488c8b470162035c59140b18af20ffc90782d7163d0216016921101a615e4754832880ef00f401285790b8a170c0ce8ea917ce0c5c1d08076808b30c4012c1b5242217142de85c3004a02140608167058621140224085804a06d405881110aee09a491b816d040a31b40428b61242a456c05cc1b304020012042c57704d20ccc2bc808518ca02e442187d10dee47e48ca408589160ccc1aa835d06b6127c1e18c61010a316205cc5c50b7a170c07480ef037a2e92058c577058606da012c0b902c2044419985590abe15dc0c3826904ca0aa415980b117ae2cac5ff8145035a068c0ae81a7004a096c0df8b74835b06b45eb40b1836a02e42bb81610382071c0e181cf03a2064c05841c3836a02e42bb81610af2071c23d81c1038615dc0e881931f7107462bc8577155a11b456b41cf8b7a15dc203900f0841071e0b08e25038215e40e787c3038d073e2bc8193232a071e04181c39ab2310c5f68b47037e03945d741c182220ccc2bc857710861f440178e250326063c6ac806b232a2d9a0c3c579030e1f440508bfa82c3171490a8e3e817302e40608845163d02e606083330af215dc0b081a701721f440e08fe50326068a0e0c7d10aee069c2bc85c50b7a170c5b88045160e099412382a903462db40c9802723da11bc40b40b9818217142de85770b8602e45b8804501ca09941238b6c817315e42bb89a101c203ac05c8be282c303040da83330b8a16f42bb85c30382070c2458895108a2dc40228b89010e00a402882690bd60aa4159862f02c205145c241c38aee030421f8807108a2e3a0e0c0c10aee070421f880717da03ac5c741c1836a16f40e084b506aa08142bc855b0ab215dc88b41c1836a15e42ad85590aee08146f441bf8b8a2efc720418797c617142de85c3166e061c07581bda15201120dbc1651f5a48f20dacc690aee15642af826904ca0acc849857704ca15e412380d7182e446462a8c02835b06b407590a916e906b62bc80eb01ca2db416b8b98830f061c5d241a39086423c02a4187966e03945f141838a762c52071cd31162102e61238b94805b02e453e8a6d12c600b453d81830452172c2bb8a6508da11bc0c38a5b111e024c7cf85b313fa3f0c07188f4805b060c114880112c6172c01691b921c602dc0c482f1080e299405983e1019506666ad8376808302b402041318b4e37d205cc0b9030617340168577030e024c1858c1e817302e409889ea830f11845324131805a060c2d9822922ba0a3460f40b9945a04c44fe896311ea00b40c180b914fe222452c8385087504c647a896301c733b453f405d8b6a038a016c96300ba29ec298802d026228ac2368a3c8263171c2dc805d14f616fc7f488f5031e061c2e385b900ba29ec2df8fe911ea14c452d8a7f13f211c44fe888f0262118c0cbc1070125061e2e385b900ba29ec2df8fe911ea14c452d89b3031e061c238888f04e60546231809280bb017447a802d145a0e0c6ae86c10cea1b9415782ab0a960edc0a8405d8a6a296c2368a64805b29fc0cc85310b8e16fc2dc8fe9032e060c4b189b311ea296c51281b5031e11a402e8a7d14ee223c28c816501b600b454388008333065c53d8963239a26ca0cbc1970a6629ec2e381830a6a463c12e8889033239340b28801061e07b476690331cc5066652b89f51fe625620cbc183231e061e53f896313fa33b447a418392c62a041228c1f150208a44b1848b14fe060c51680550e021c142ef867b055e0aac2a3854b0a7a05420c1c0550df63ff40c18189031e089405488f4830705942e78235211a02b48db909f0ced04ae03a85cf0ffe473c6b58a9d0255060610b8ec8829b37d42d38dfe829711043ce411f823e42ca0a0c58f0c6904ce0e08d928233147c8d440c38a32161c48c40ab844201662c580590156163c13481af029502ae099912080b31fe406180550df63ff40a0907d031e02ac08c80a9112602ac08c80a900b216cc4924059823214c425e80c300aa1bec7fe814120fa062427589e701560164054830d0af2162c49481871ce624920a0c119015602a44748141031e030a0a0c0c3015604640548055029a0504471414d80aa1bec7fe8182828308a41c287010c82087c0dc89ef0006421208cc1190186015437d8ffd044a062483e818113fd046606180550df63ff4112818920fa016423689ab13ed02ae06180550df63ff40558225031241f443c846d1b3502ae02c87f7018602ac0a0811880eb01d488941198a6212f40c484eb13ce0c342bc8a15115a11942c580550df6199c7fe9083023202bc60381bb030e39cc409414180aa0164061846f028211840a684670df63ff484180b308de1c1433d87db0e56223c15582af1cf20a5463b83cf076e00020a6c531097a02ac0c484eb061a01642bc80c3043a06644f38229032e444c0a682ac833316cc0018075022e21320cbc531097a02ac0c484eb13ce08a4061821d061a01642bc9113029a) (ReplayFast.packedGroup 6 0x1154049412ba42e21a204fc99919da24c203ec22900af015c889853300fa173c3ff890502560dd415985d480af015c10a806d1ad63934037c2a304c901b621c801880af01b403781630032169c2fc806d003205940168057061e06dc04f406d851601bc0b181650b9e09940d0806d193605742938ed4834301bc0f68c9b03a5058e726837503da058a037c5cf02ca0a2c4a5828b0b9e05940d0806f051607dc00c85cf02ca07ac2d382151da907de02b828b02ca173c0f58e25061e45d4421852704c6035c4e241c7881600b20c5d09f012505f62da8229025b14d40b140d189fe142407e4025887200b42e5802501ee0bcc4078aaf009e02cc91686770ffe0b8447f4025804a032e236880e804b101c06880b30aaa032c059840701a215541fc86a90d2a0874914818f0049034620380d1146e02cc158823107c21aac32f40d1887200b420385cb12fa2a3c02783c9022e0d24068890f0d222b647fe8533045e08c40c4884503160a348ae87ff1bce320c3744025887200b4203804f004a0d241e48aaf11fe2274503853300b9047e7b38f6108963a4204fc5cb09660ccc0be811f110e42cc2cf8b3b06520ba48b0812d013e17e40f181f71089027e199817d023e221c859832922c226b43e88017003a0bac1748b3b065e167c809818703f2071c0d2881f013e3aa441d819305ee3b9a04fc5cb013e14320e3cfd9038e12220fcc33321660ca48b08845025905f619980d7003605f208fc5a7066607e408f832f065214643848ce119163aa43e88fe503263b6467483431db507e62cd85a70666047c1978b3b0652146428582e906ea06f40fb922712163aa410189ae83ef0e6424441f58f6211b43d741f18d7e0d84016403d861e00f44eb85351ce104b60968cba83df10e4016801702fb0ca408f4053a0fa420c0c48052801f003c0be40e7801e039a0b5c00f02d507ae007841483d3003c7c241e3801e41520eec00f04a9076e0078ba283ab003c49441d3801e368a0e8c00f14d1073e0078f9e838f003c73941c3801e35ea0e0c00f1ae906fe0078240837b003c3e5407d801e01f20dbc00f05c906ae00781aa836b003c7ed41ad801e3f0a0d3c00f21d9068e0078a6a8343003c6df4199801e24820c8c00f1045061e0078c5682ef003c8354171801e43d20b1c00f0d5905860078bd082bb003c0f74159801e12b20a0c00f0b9103f6007857481cb08fc66140d39a0e3acc0728e56817b03f4069858f005a08841328375017a05740ac816102c6050422181710a62138c1ec888682e306240b8416382c6163c06980fd005a099405e815d02b205841ba82210312137c270817108860f746464171801e11bc6d18fb30f1d058e007858f01a603f413280bd02ba05640b0846f06ea08840c48d251a42137c2218da322de1e3a0b0c00f06ea00b402780b31a4a348465984d70a4a09dc6624159817a163c13281590059057605e858f04ca00b40ae815982b21f420aec58f005a02f407e8265031205740acc04f02b105767d987d282b3110469040bd81fa00b421784170fa2062405e40fd81a603f4114800f04420a2c11285311b4605946ee856b0ac215a42b68093158e334c28a846120ea3fd40d286e917f208446f38fa90a2d03f63c680d3005a03f411482250846165c37d8ffd044201d4237814f8a7221a207ec9c901a608942bf85930df63ff4110897d080a01d411440f7942200b2069c22101a60c244f1883b20122b6202bc00f02ca173c144853500ae3f0c03590251bba464c83b81a1244503762308ad881a7163c293802d0b1e09944b887d0819300b4027825f198d031680c802c8163218c016409b878a0216014903880ef064c0cc406381fa00b2020c04101ed01161e4802c80870bdc01640398a3e16248d44037801e2972014c1931ab500960c984d0804706440dc4021868200b2007c0210b8600942e28579004600dc0ce91c102e200540fc8ea9223201dc277800f0aee31145998c1b181230c490d8c4f0a4e0ccc0148c390dde0d6c90092391892310403580390bb203143478b7d0bda2b22014c4ef004a15dc0148043187a056434685db04ca08dc6c94043866615e40ce81cd223213bc01285770a060d546298c49076e00e402885e50c8a18cc02190911b260a6411b80dd186a09845d082b502862f7a01cc0250af203bc16b8b7c8043003c01285790aee01140ce8177214a07345f38021007a00e46228b3316ba30e45be8063071e0d0c62782fd005a35fc61e80ef06aa3122022c023006f009404d8b32804700942bc8577004614846274023801e00942e285c3189e31142858c3d004600dc10381f4806f00940078c4f0a1630f4622802317ee15e40414023804a15e42bb80450bf6008c0ce8c3900422d740e68036808b00f42fd400f810a0114007802501372fdc01281b31811003e106800e810b0094599400f810a0094007835d189d003e042921118d200942e285bd0aee42ac2bb800e810b01140128bf7004a2ccc0588025187a0324012808506b2313a042c07701620324069802506ca30e4013833309de009416c8c35036630c4604850518a60f04191868f0bda49945ef809b010a191c5be8973241e128c1fd8c4a81370f04012816317ca053c0778ba116fa026c2ff40d3804a3122064c0b10af215dc0648527192103260128b33005a)))) (q (q (q (ReplayFast.packedGroup 6 0x386a06ece9d1f5e112c7d540d39cca3ddc0748d1e80f708546734071842a346a00fcf631a3e09047b6400d80c2019c03d8287224e018400f81a1001a085c033826102523b22006c01f030a175c006406180c201c2033c5bf003e019a03ad00300e901c60cb8287020a034c2da82870282007c888805b094a04ec5aa80dd1fce472c0fd807081bb0a1c89981fb04124742069c01f030901ee0698196803f007c0cb806188c2037200fc0610b6a007c007828700f614d4035902502b204f41d783ab05e225e41b58103037602f48b28c0080f7034c14380ed00f6041688581fc81db0a1c7df407b86d6007c03d800f050e0df410880bd22e20bbc25c86eb041a159c083851702c614ac1c68c2c80f703b4030c183038605f42e8401f803e02a4069401f80c20a1c2da8197020a3fa42e884a516aa07148d181031fce09f400f85730ace0844101820d03fa01ec0b182611e750186084819700c1042602b81088273094c7ba41098152053a082c197050e041402c805b0ade0bb4299801f1ae617842754105832e024a076c1c10b6a01ac1468535032e04f481284a502b2016c56990ca81a7118c230815080df07dc3f940359966090470e4015908a02b42e78edd02ca005425980352082476a01ac0ad002a173c0b28edd0966074c1d1803500da0f6201ac165002a02b414581391f2639d45df89ad033d003614581650b9e099437f901f001900560568165051604e400a8035177e067c0378ce0806b0a2c0b285cf10ae03b402b8edd0566169c2ea81d3006a083476a4035833a00d42988070802b02b40768165051604e402b85cf0dfe0b445df8e6b040208140e980d304ba169c2cf806d09863554933832f20e2041400a814b135a04220a5c4db033904262d3849b021200bc60984d903dd04266798ef304663bb200ac06d015a015c0b280fd045a00540bc86b315a204244d68de700aa1f4401787e700860fba069c05702ca173c14582d1015a04e4102820103fe03b437f8bbf033e478c220814b02ea162c069417585161f1a0a5c28b05a207fc3e3819f04b615c428780d382c6024406980b302e904a60c5846d0296063c09440ed82ca0a2c09c8019033e2efc076400d801a050212acd51154e3362129cf7908963a52126c2331ef5092e22082770b55053e22f8463029d092619983d080a30ccc028402d866a00b2122c33b0059090619c802c84670cf4016422f867e00b2115c34300590126024802c809b01340164225868a00b2027c04f00590886212802c843f0cdc0164215868e00b2109c4190059082e18e802c8127116404941fd88b6024a0fdc379012507e62d9809282070a1c08141dd844e07720fbc4c90989014e25e858b00a5035606a846f01b907ae4aa8a4913e23fcc52641038456040a0e4c10708da0372082c1050125003e0078b16833f003c421418b801e23f20c1c00f1eb105d6007886a82c7003c40a4151801e2a320a7c00f1551052e007897a8253003c4864121801e294a083c00f1569038e0078a2881bb003c57040d5801e22fa05ec00f1639019e0078067236e2c5a055c00f126d0246007899e80eb14c4182809080b7115c049405991e2024a02ac18301c5014e2da822301f9004605684610315003e114801100a614c40078307106a016c8ac807500aa1bec380864f0bbe035406e818f03ad003e05e800f00ea004402985310b1e016429287f901562ff43f0856903a6052a007c58f002201d402c80550e02177c06a80530a4a1bec7fe85310ff202ac60c8189046a02b4007814a81ab03544ce40ab802201d402980ab0df60152055c64f1ffa02ac237890f013e1faa055cffd0c9e0e1442888bd0af63ec48ac8fa70fd6053c2cb8abf233a21d410f887f0376311c3ed407580a6004405480550e02177c03a8fb1120611bc2bd88bc80eb014c00880750155014e008805300b21eb206ec9350af624ca029c011044a062402989bb1f6625b2029c053002216cc1109113044a062406e81070ff23edc2c886fb0c9e3ff48be88750252237a083c053002216cc1109113044a062408387f91f6e428c7d989a481bb014c00885b30442444c1128189128e26742388de110d21bec083864f033d014e049805301ba088402b91a481bb004402c8151156615ec55840538126014c06e846311fd014e5418011044a08841458165212a01c48ba805281bb004411280550126118c1f1821f02ea28d204fc18f046a04840eb405380e22e4c76e40118022058c7e540118022058c04f805700a62c2204fc16313322c54008809f052e175c511405382c64782008c58f002207240b1805301ba024a029c22100aa1c1433d86fb0cce3ff40b18a4b13320aac029829121b6288a0e4c163136906de58a8931144633b44cc4107820e06861438b5316d5058e3fd81a108c2024c02a86fb0d8a058c0db81c903d6133c0c48e1508da44dc50341eb88da058c02a87050cf61bec7fe855309722814519846f113625fc60580ad054907260d0846d02c638940b180550df61b140d081b703123cac502846101264824237889a836f058c0d081b708da2aca0dbc16300aa1bec36281a11ffa412490e83f7210625b20d0d07f12f901a629a83ab00d20e9a0b1d07f00aa1bec362899d20920bc414281890db2058c25c81c90fd5058e02a86fb0d8a37b484e8f2a82bb) (ReplayFast.packedGroup 6 0x5040328c4c8277003400a8139003e08a469191a8827300347188113027238ac1178cb6827304e47e4800d1c62142c7028519027232dc16f91971d7104e60068e310226389c1128cb681d700540b340d3802a003451e80eb01a6003440b801f0b4e10e40a540eb802a003400f80470262055410b80eb238d04c600685cb166a473a091c06d113d045600a825e821701b4452410380da1e6207ec01502d903ce78f81b31a9503be07880ef1bd503ae2d38f4c81a746248e340cd801a007c6a585a71a9102f600a825f003d02be00a846f10a9029e036885a803f007c0578228814b0e940d3405b92f202f4635401f98c6029402d882b01a6029c59d801f12f231ac08180bd801a166c26a8198814f02f475d805b1056034c053849f024604e404940a7814a016c21e80d280b7347c5df90a901ae036c70f80a701de3ddc006858918c6089c07e80bd1d76029421e86d1093e016c09c8b3b003e13544eb40bd817a347a052cd1f014a3aec05ec0eb23a642a470f40a5801a00540528d1f2152387c0778f77087205b2052c00d1a3e399407480a51eed02be00680cd017a387c0578d4d1e6a080406d820318f21f72066c01520cd02f600680c122c2172c63191cf035a416c7b1806f087231ec00740af801a005421c85cb18c63cd410b80af017a06b40b340af802a02b421e8217015e02f600685cb166a1e5c8e7830f019902be6218844813f00540c04097836e33cc02787d10f721f9c80a884080fb00540ce8083042e3b4a036c229005700644be800d002a27240368ad901862b6c0158ade80db003410d8267032600a485d80f90cba1b9456d86c90a9631ec11584d280af2f3c59d832905d2042c0ae401992fa005402b8a3d103e055c0368019154901b60068015147a055c11485cb13960abc33a864f1ffa00a404f8907006e283202bc00d045200e440f8015158628f40ab80af0426013c30c82ae8083003402780751966169c65c4031802a28f44be8019805242f200ac2290082207c006806d002a006403e85a70062015c0608074806300340368015008201f412e8031009e025c17088d4812f003400a806d009e00640208031080e086c7e681170cbe240430d80f280830104236846f012e0454006822900da006403e85a7027606740178dff22c231ac679832901790456006807d003200c404b822900da169c237846d04ba013c09d819d0262054c08a88c082770034114801900fa169c2fc825d00623dfc02b889710da47344544131801a006403e85a704ba37fc0608a2702ca2a1a04bc00d045200642378031012e14c4012411581b608ea04bc00d003201f42d385f900da45740e9922f027501f6020800d00fa030404b814d04520034098807d0182045400c806d027a32cc0a88e1d041611bc3d0414d801a04c403e80c1022a00640a68819045201b409e820b196638740a8cbc50d7a386c1158e1e829b003403e80c1012f025c02541319586003404b807d018208a4237801500961e6a08ac041001a00c408a819310e635b403e81310182012c40b41318062063c0c9846f001a21cc03e884f02622a9208ac115001a01044398d6d00fa0304659804f10750456006804110e635b403e80311aca154c25c80c1022a37d46b78043033a04c45454149895208a209ec07d002a0522055c0ab012504b6021901a819b01bc7b1407d801a025c00689a7019900c60068097006101d60278cba806300343e8804f003201d42d38031018210f400a8cba80eb003401880c1003210f400a87d10097013c6594031801a1f4400c843d00620a2c0b280751c9a0dd48ae83d900fa02c47f1804a80fb0ca45d6916119c101d60068019087a097406d85a702ca1f4401889ad22c23f5419483d9005900c600680190b9a01d4145807d025a1f4421e8165134e169c12e85f901b630540ce8a8700622304027823a825b025c0064075801a025c006813d025a053428980751dd1053609e812d0a26077c006413d827a25bc4bb820b045200543e880c1065e013c65a413d827a1f4402786f9001a006421e80150182082c1978cb4827b11bc42e412d801a025c0964131801a03040bd412d801a006421e8015018213240a6846f08c207e4096819d220e04c409e414d801a006421e80150182132442d846503f204b40ce8f570299053e65982331c3900ee01d8b488297013c6a5413d899206748838dfe827732ec02787a6823f3f24081410b96760ca406e801b021500b601681291f2d00b608f8d37005a34fa094cfa30482352a06ec25514f208ac06e411f845608cc7c540ab8156047a081c1031ee5012e09f804b1c7104860cb90e0821306644bc4105801a447436286e50d9a19ec2e5859481c741440b840d59bb6080479740bd9dda090477340ab99ae090408240919a1208947984067801a067400c8217192a25244a280311d9e368418a8ce680c306440f8400f866207c2006c0d5001a01f4007400d801a02ac03380e280830054114400f81aa072403080bd02120244054821d001e2f6c0c480410241042603080ab00cf02f4676809080c3038c033806081c333a472280e11be9041e2d38b390ad2146428e85871662091459a8b69034a40bc108851680d30c3c59d913d05be01a2082cf711d26112c7b54103849a3492076c0ed1a3208cc7af40ed805a08ac68d4035806a)) (q (ReplayFast.packedGroup 6 0x13c4074073800a060407b8d1880e30074143805d000a060425481ef00e20ca400b9161012a04fa038c005030201366848f3304823cc200ec0050222060400e849b0952013403881c90366013c6708e69198e458420083291a3501c60a98375000a060468b8f5304823d540388f5c809b0014254849b02a60dd40c0848b227a002467081b31a2e39847ad8e191eaa3adc026808f08020274370401d82a600140c0801f003a01dc04684130122030c06a830f039206cc3e080c900e60382048c153000a06047e480911a36072c68b409182a600140c0804f046606cc7aa408d800a06040bc824b023d01de00f8005030205e4076807704960cba03bc0050302007c076837500e305d40f1401d800a0dd40c0916100120ca40764009800a2e6c0c081791fc631ac02d80e703a606c476f400580ee01c400e8109011a033c0c281710402001404881a913aa2784204800881232c2c57889e50812212a046c22900e203a403b801d021207641008005011a06a44a389e30326359c1f9800880ef01c47be80e9021208a40ec8077011b2c4c4f28b19239a266a03bc01d00e20424100820501fe3af2038c07118ce00741148179030a02fc0b7820101de0814291832f239e3af47d84071803a01dc114817903b202fc1008561000a01c400f83d903de03bc1018189006e079400480d11bb501c6114818500ee01c200ec01d00ef05bc03680be803b007479b807702623cca03bc22f1a110076048801d133602340748b130052021433a8077078a0abc585809f82aa068200ec01d01230614114401d812200742a1812881230244074801d022626ba048c01d0a463cdc4d784e101210076106820f01c606c400e8f3b013e148c19580f31e65027e7978f37036205fc00e820701d2027c13c833101b6437c0e441319f920242094c0051e7613cc799409f833a020c04f41098256060a079c0e9041603ca07fc32f066203a475489d880e3042407f8bc500e23dba084c1090042085468c41099eca08ac69040ff848a08cc69040f38a762bca071c1d9045103460e381c880db05e4114405180a201b408d824101fd01b610f82251a1901466858f3f045e3d0a01dc06d114d003e11f80d0800f08a400f800f000e014406c80c122c200ec19681291f2e3f8c63580a901de3d3201dc01f001e014406c800702f2038c8b08fe301ce00ea071c00717360304071815f02621b72071c01f001e014406c800701820b5c7798f97029601bc865802e80a3003c0038051003e2cd40f980e303e2458419540e382f205f405bcc6b09aa0422028c179016e31ac0f891610651009e07b8ad8801f038c0038027166a014400f82d70182458467780f302f6344407781ad20b6007c09580d9001d07ae0178ed081c7009c1008d10802b00540714107802a07aa006c015020e003201cc03900190096012800c8233046400640c9802a03220e5c0150395017602e800c8187003400a80c28237046c00640df81be00320fec0150cc903fe07f800c816f02dc00641fb85020032063c015018d07de127800c82bf057c0064101820200320f9c0151a4507be00a905083cf005472a41df8da200320eccd4d0019074e7da800c8393005450b41c5802a34b20e1c01511050706891800c837744e400641b7802a1f3a0dac015123200320d9c01514a1069e00a88c4834b46e400641a1a38e00320cfd1a90019066600a91a0832f257400641919a6600320c5d16b001906268ae800c830b16c40064183968600320c0c439001905f62d4800c82f7168c00641798b9600320bac59b001905c62c4800c82df161c006416d802a22120b3c01513d9059600a8a3c82c70054440415d802a28c20acc015108d054e00a82a6829b00540b74143802a1fa20a0c0150f2504f600a87ee827700543f84139802a255a09ac519001904ae28e800c81df005410b40e98a3e003206cc5a70019033e2d7800c817f16b400640bd802a1eaa051c0151495023600a8a4e810f16940064061802a238202fc01513e10146006851f1a95009e0068027014602f2019c0a30019009e0068007003e169c28f851d01de02f40138beb040e2f54123824304023b447928f3d00a200bc13c81f30fce00cc47940519e9603a472d4027801a007c28e859d0b4e014406c802680a3000c2b98ad300c1009e0068015003e02f43e88efd046e147c2ce8003036a3b140c987ed008e42a400a800d1ca2000c00f859d0a3e06d47628027042e021c0a180510bca179c3059059019e02340068087003e168c001805f0c9204d40f6814080bf00340e6851d003e169c6d3805f02221c2405f800e81df001c09580150366007c077825e82273aa419840ef801a005428f801f0b4e1f4416b811302da03ba095c1b31062152a089c00d087200e416b8ef101d242a472340ef9de203c475240d99e3a03a48548e508147162406c408181460032003ce13196e0054006812b027a079c00381e5027204ec72a8113171a2374040814d00a203bc8ae816c829b003409c813b0a3e04ac75482051c660804702813d03b238340b981e7000e07342f285e70c8a41645c586df21fa38b2095cdfb001a384c09e81390276147428f814d032625f44cd84b70a961b94362846f099a04ac2dd896c829b003409c813b0a3a0814719851f00a904f600a82171c25019614681ad027e) (ReplayFast.packedGroup 6 0x8e406d8cc8801708547cc8f291f1e05cc5c58529077a002a010cd0b042a3d0200ecf17042a33da007c005000e004c06c812b026a00341878f43000a004c095800d026a0c3c025800701b23e7401881f10a163c647ca83b709de03bc64481cd02e645c47c88b8b0a52002e32586710a81001e002801301b204ac0188135001a0c3c0f8850b0096001c007822b1a2633ec6a780ef03fe0734682917102e63514005829b1715003e0038013026a04ac0068031019a013c0374007802604d4095800d0062008400383f5004d0036009812b001e15ac2b6800d02d6476a007c00500260364007822902f600c40e2400f805a0014009812b026a00744eb817b035a05a401880d902de02dc01580d7001d00ae077802f03d601ec0e0401d800a004c06c812b006207c40bd81ad026a2cec00e83a9025e049408a8005002604ac06c803103e203bc09a816f007a0ba40df8161030e003c11e81d5005e1f9c73d8ec704da00aa01ec01302560ca2018c013025600c41ec4039814e02140854031807a00e4018403d800a004c647812b078a04d406c8155007a06740238ed3044a339a01ec005002604d40ce812b191e00f41e28155008e2f3c7654047808e069a01ec005002604ac006816f006200e4647804d016e00f2026c005002604ac0188039191e03640288005002604ac0188039022a003409a817b01b22d4402689d701ae003c0d78066807b001409580d900a10036002812b01b22ce40068b2f043e2cc201cc005002604d40bd81ad0f82476c75489f280630014009812b07ba3f3c0bd80d9036d004e0098149006100de1b18008806308a401b801302de05540cf849f00722cec02980690d3e01945df80c7007a2f7401880250fa228e44b6403d82de067c01c85f90079014e009803917f2004c0b7819f00722cec24f80370bf2019406383a900a6043409385370311014e0cf803d836a088c0de4039800a05bc009819f006e021c00480eb007a03bc2fc81b501ca076c0b7819f05e206d476a80390106025a01ed22b061e06b4035803d22d900de114800500ae12f4009816f02aa06d40cf849f006e0a1c03c80531d2e0ba48dd4037800a021c0b7819f00b603bc0da840700b201fc00d87e70baa0abc01b86751ffa2afc0fa401b81de006a03fc16500e2013c05980f50c2e3ff4841846108da07e401b816680e31f9c05e8ced027900de25e816f0a6248944f381a5006e3f0202dc5f9239d016625e816f0fa225f423081f900b2473c0e88d6901de047202bc4bd002605bc0a681fd036a067c24f8057028d004e0b78012806f2ff40d5400f801e15cc01b4039800a0a1c03c4037800a00dc09a819d01de00e41218292807305c47ee400f800a00e401b8135033a03bc0078292809b02948824037800a04ac0bd804d006e03aa026c039035a0124422804f197101261108213024500e659c9087164900de114812b026a0c3c02581cd02aa00e40d7803709fa0122025c12b0a0601261ec8008806f062c8b8803680730a340b881ff0412081c12d856d0312078414940378256013c095813509de08dc01b8221006300c456c40379c1e234c0998cfa805b0454002402b99d63b841128ee28033001408a846f0031007e00280c103e60734422801f045203bc01b802b005900de08c804f196100b60ce91071be5007e11480050fa2063c42281cd01820454016848b0fa20734422801f018203bc6588049006e00ae237802a806f063c11a8ffd0cea19742ef8653018a066a00fc165003e00d62378140803f08a400280c1108a059405781cd022a063c00f802d807203bc0ce8df2803f059411080408037013c080401380da05f2004c00503e2036401640058026002411481df000a060400d852301ae007c76b8008803f007c0028229030200240ef801b0a4606bc004818b0422094200fc0050452060400481df0036148c1ba81710a1613f428181911d5226bc1018070803708a4002818102f2074c197822902f20dd401a801b239e211200dc22902f2074c002818101de01fc0778229000a06047fd8f32802700d405680090452077c002818102f2004c00d83750096074c196804d031a00dc26a8bbf003e211424d8bef026e02ac1cb8c96809b00240b881a3041a0772025c0092232012c4d78203032d012e00480050302077c0d78522806b08a4002804b006a45840c08329000a08a4025805b006a03040c08375051a31ac0588015009900d600281810012077c01a8df5196602e4708404b80b6002411481df000a06040bc81d306ea473c0608cb3009605447fd8e1c80b7016c114407f809e342203bc1ad061d01ce01588ac80b700240ef8005030203bc6198e1100b645846848f3104820ca4799407183a20942032c0dd0125002606d8008806f148c26a80ec803b29540ce401780ca03ba004c229000a05e40c080090182005c0e9824b003a00dc3e88035014237d201acea908260ca401a40378012030400e80050302012a00ec0091089005e0028009018206044228e23196605440028009108a03040c08e1d029e007c2548ce11ff50026002818106ea007402e8017001200dc04681ef1e7100de02e8005030205e4203841309ba0c3c01b8199038201fc0174017803a0174002818102f201c40588b3b06520cbc00b80c30496142c75489af033231346528aaf00e6))) (q (q (ReplayFast.packedGroup 5 0xaba00ec00d003a13bc8b986c50dca240a00ec00d003a02cc8a6806d203a1f9c0e780ca803b36e4006c01d0042003400d8081132900360108005001a04d44cd400d8452008400e8995000e001400581a10fa20014005801f167204e400e8021132a001c006804f005e338c07783d902ae06b44304021800a00840748025000a002c277801f0a463d3c0128005001608a400f80ef040a324c0dd87ea804b14ec4ce40238a46001200fc005004203a400f4021803a266200fc94312f9007609c80050016007c00e812b11a2266c0828228803b25f4021801f000a002c264807d010623442c182150039007e0108005003e04ac09c897d0e82266c86786cd0d8a19ec37285470a9614fc15582af0116056c353846d08ce0922010c01f05e225f417c896d045227043f5401f803e010c4be401f8fa225f4002800d0016132402782210fd62ce403b8d34803b360c88d8022803703a4002401780160012009c00b001e08d41f983f71da62d2c7a1400f8452002c32e8ffd0bbe19d42a582af078a027a004c46d02b9001600287d10012003c1148179103e005c00987dd02e205f401280a9021e039c42280991c2d005e40f81790f72005c3ee884104de1f9c237846d0f4e46dc40740178f72207c0bc87d102e205f400f8025031e14c40bb801b0fcd003e00780050012059411485f9037600d2007c22902f200140b2846f028200242368143236e01c43e840098452003c00480050fa205e441d81cf002e1f9c3dc8195003727e4420401782f20734146853503ee3ad40cf400f845200b411b8005001e00240cf830f00de31fc7a280ef07b20a3401b8f9703120cbc19482e7175a01140f381ed000e4584193847e80130014081846f0f4e00161148009000a02cc016884502e200ac0cf80fb00c62b640548030800b08a40098179001202b44a38845003605c40cf804f000a001c01785f9002d00164c4899b04160cbc002401b92fa103c4c44015837608a2004c00f00420024027801501fa339200ac00f02f205f4013801b008200bc060916104060a345ad8329009631ac00a80368013003c114817902fa101c0aa801b008200748b0804b061e0f641948008803700b40b88033045205e400d817c809b118c0fc404b80ea17e4023c1bb018100f6110802e806303bc017c04f023500ae547817100e6067c031804507b2034a013c0fb0043067c114401d809e345403a80ef03d20302009c2370059001606f8004801f07cc002400d82f60012005c0d90009001e002800d0062004c095813501b213bc187804b03e2142c003800f003a0084077820303fe07348b8800b1a5234044668133046e) (ReplayFast.packedGroup 4 0x8c0368229000a002c0068007096a0f1401c81930086160a004c06d000a028c004816500260044021812b0032073c0834019800a028c0b28011008604ac009846f02d90046036800d0146064c002800902ca004c80d84d30d9a1984008812b00be073c8aa816c8023003405180090326134c36686610046001c0088193046a02b462181c2802301b40118007014600340c984d30d9a198432a901b00120e140b280ef033a08d405a80b3002201840e78158802300140b281d703823a7c8848ba68013028c0b280090086003400e8193025a001c00c816708de058c26986cd0cc2004411a401d804600260028165002604ac004401988da0592009c01f0032004c00e88b909de150c02a89b500da111c0d6401f8032004c00f80210452006c3ca84ef0376150c05d84468043007c009801b09de088411480210376379c7cd40218036012200fc0050016004c00d8019003e013c1148b39037603044228cb8803f08a4002800b167206ec3d3401982220062009c01d01de004c498890f0f72006c01e401381de001400e800d031e004c0ce883b15b2028c059801e802700340c780ef0036008432e8679046a004c0598165055e47540174013801a03bc002881f002604ea010c01b0c82177c0dc804f14b2210200fc23503823ff4673867501e2)) (q (ReplayFast.packedGroup 3 0x81402a8d4e801f006c003c007000a04d4009883f000e00340278229000a04d4009800f007600440778909022e063c10e8ce7141e0c4402e4011800e001409a8013007602a400a804d1511003e1108031044200340598229000e00140058b39008e0102003c02100460014005801f000e0044006822908c211b40d083c5004a07e4006800914de003c2a58291210608c411a843b04320484461801914050096059883a803f007c0064021800a002c0068023000e08a404d81a0803f2b64031881e803b01b40fd401980da06b2008c011003200747f2879f0182010200ec0190022042c110879e80330044237810a8023) (ReplayFast.packedGroup 2 0x1c040801315b60b1c007800115b600440018005001601f400c846d156100060078b130022003c0068adb001200fc01480850cea1b9404482ab055e151c0a2849901e20edc237800080230044003800f001a004c203801d002a03e456a840f15e1005600780f91071004600b800d01f2001c007801d1a26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26850 : (runProg 6 (evenMask 217) (s26850,get4 s26850 0) p26850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h84 h87 h90 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s26850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5535,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2207,Z6368,Z2207,Z2207⟩,⟨Z3388,(R Z7096 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),Z4980,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1499,(R (R Z5707 u63 63) u127 127),Z1499,Z1499⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6628,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3633,Z7335,Z3633,Z3633⟩⟩,⟨⟨Z625,(R (R Z5268 u106 106) u107 107),Z625,Z625⟩,⟨Z1739,(R Z5833 u117 117),Z1739,Z1739⟩,⟨Z2644,(R Z6821 u68 68),Z2644,Z2644⟩,⟨Z3862,(R (R Z7586 u24 24) u52 52),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5383 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6130 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3032 57),Z6911,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4671 u63 63) u127 127),Z7769,(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4868 u76 76) u107 107),Z35,Z35⟩,⟨(R u57 Z1248 57),(R (R Z5571 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6460,Z2255,Z2255⟩,⟨Z3445,(R Z7133 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R Z5013 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1581 87),Z5730,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2488,(R Z6723 u68 68),Z2488,Z2488⟩,⟨Z3689,Z7403,Z3689,Z3689⟩⟩,⟨⟨(R u46 Z670 46),(R Z5288 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1787,(R Z5960 u68 68),Z1787,Z1787⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6844 u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4055,(R Z7632 u52 52),Z4055,Z4055⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5419,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,(R Z6190 u24 24),Z1963,Z1963⟩,⟨Z3114,(R Z6948 u24 24),Z3114,Z3114⟩,⟨(R Z4746 u76 76),Z7823,(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1370,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6510 u24 24),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3512,(R Z7200 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5193 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1646,(R (R Z5759 u106 106) u107 107),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z6751 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7484 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5318 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,(R Z6004 u68 68),Z1829,Z1829⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6868 u68 68),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7707 u24 24),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5466 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1996 7),(R Z6252 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),Z7009,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4789 u76 76) u90 90) u106 106)⟩⟩,⟨⟨⟨Z269,(R Z4946 u90 90),Z269,Z269⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5668 u106 106) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6550 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3570,(R Z7248 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z548,Z5222,Z548,Z548⟩,⟨(R u65 Z1692 65),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R (R Z6783 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3825,Z7531,Z3825,Z3825⟩⟩,⟨⟨Z783,(R Z5357 u90 90),Z783,Z783⟩,⟨(R Z1866 u68 68),(R Z6062 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2954 121),(R Z6890 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4519 u107 107),(R Z7742 u28 28),(R Z4519 u107 107),(R Z4519 u107 107)⟩⟩,⟨⟨Z1109,(R (R Z5493 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R Z6308 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z7064,Z3337,Z3337⟩,(R (R Z4817 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4853 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5542 u106 106) u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2243,(R Z6406 u24 24),Z2243,Z2243⟩,⟨Z3415,(R Z7105 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),Z4991,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R Z5712 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6652,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3645,Z7339,Z3645,Z3645⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5272 u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1751,(R (R Z5842 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2648,(R (R (R Z6829 u24 24) u28 28) u68 68),Z2648,Z2648⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z864,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z864,Z864⟩,⟨Z1928,Z6138,Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4731 u63 63) u127 127),Z7799,(R (R Z4731 u63 63) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1279 121),(R (R Z5586 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z6476,Z2259,Z2259⟩,⟨Z3469,(R Z7150 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5017 u106 106) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨Z2498,(R Z6732 u68 68),Z2498,Z2498⟩,⟨Z3712,(R Z7409 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z683,(R Z5294 u117 117),Z683,Z683⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5972 u68 68),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2735,(R Z6848 u68 68),Z2735,Z2735⟩,⟨Z4099,Z7662,Z4099,Z4099⟩⟩,⟨⟨(R u20 Z926 20),(R Z5433 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1972 u110 110),Z6200,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3118,Z6968,Z3118,Z3118⟩,⟨(R (R Z4768 u76 76) u90 90),Z7834,(R (R Z4768 u76 76) u90 90),(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4926,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1376,Z5638,Z1376,Z1376⟩,⟨(R u46 Z2304 46),(R Z6518 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3524,Z7211,Z3524,Z3524⟩⟩,⟨⟨Z493,(R (R Z5198 u90 90) u106 106),Z493,Z493⟩,⟨Z1652,(R Z5766 u106 106),Z1652,Z1652⟩,⟨Z2560,(R Z6756 u68 68),Z2560,Z2560⟩,⟨Z3780,(R (R Z7512 u24 24) u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5330 u90 90) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u52 52),(R Z6016 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z6874 u68 68),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨Z4399,(R (R Z7716 u24 24) u52 52),Z4399,Z4399⟩⟩,⟨⟨(R u87 Z1060 87),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u56 Z2042 56),Z6268,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7021,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R (R Z4951 u63 63) u90 90) u127 127),Z292,Z292⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5676 u107 107) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6562 u28 28) u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3593,(R Z7254 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z555,(R (R Z5234 u63 63) u127 127),Z555,Z555⟩,⟨(R u65 Z1700 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R (R Z6796 u28 28) u68 68),Z2610,Z2610⟩,⟨Z3829,Z7547,Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5366 u90 90),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R Z1870 u68 68),Z6092,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u121 Z2958 121),Z6894,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4551 u63 63) u127 127),(R (R Z7746 u28 28) u52 52),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨Z1115,(R (R Z5508 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z6320,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7074,Z3353,Z3353⟩,(R Z4827 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5547 u106 106) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3427,(R (R Z7118 u24 24) u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z5002 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5718 u107 107),Z1553,Z1553⟩,⟨Z2463,(R Z6694 u52 52),Z2463,Z2463⟩,⟨Z3653,(R Z7354 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z652,(R Z5277 u107 107),Z652,Z652⟩,⟨(R Z1760 u106 106),(R Z5853 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,(R (R Z6834 u24 24) u68 68),Z2662,Z2662⟩,⟨(R Z3975 u76 76),(R (R Z7595 u28 28) u52 52),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u20 Z877 20),(R Z5401 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u46 Z1942 46),Z6168,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6926,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4737 u76 76),Z7804,(R Z4737 u76 76),(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4881 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5603,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2264,(R (R Z6494 u24 24) u28 28),Z2264,Z2264⟩,⟨Z3475,(R Z7165 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z453,(R Z5023 u107 107),Z453,Z453⟩,⟨Z1635,(R (R Z5746 u63 63) u127 127),Z1635,Z1635⟩,⟨(R Z2503 u110 110),(R (R Z6737 u24 24) u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3722,Z7428,Z3722,Z3722⟩⟩,⟨⟨Z690,(R (R Z5302 u63 63) u127 127),Z690,Z690⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5984 u68 68),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u126 Z2815 126),(R Z6857 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4195,(R (R Z7689 u24 24) u28 28),Z4195,Z4195⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5446,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z6220,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3123,(R (R Z6982 u24 24) u28 28),Z3123,Z3123⟩,⟨(R (R Z4774 u76 76) u106 106),(R Z7849 u52 52),(R (R Z4774 u76 76) u106 106),(R (R Z4774 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4936 u63 63) u127 127),Z163,Z163⟩,⟨Z1388,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨Z2336,(R (R Z6528 u24 24) u52 52),Z2336,Z2336⟩,⟨Z3530,Z7222,Z3530,Z3530⟩⟩,⟨⟨Z515,(R (R (R Z5207 u63 63) u90 90) u127 127),Z515,Z515⟩,⟨Z1656,(R Z5772 u106 106),Z1656,Z1656⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6763 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R Z7517 u24 24),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5342 u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1849,(R Z6028 u68 68),Z1849,Z1849⟩,⟨(R u57 Z2945 57),(R (R Z6881 u52 52) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4467 u63 63) u127 127),(R (R Z7732 u24 24) u52 52),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5476 u107 107),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2052,Z6284,Z2052,Z2052⟩,⟨(R (R Z3315 u120 120) u127 127),Z7038,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4957 u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5686 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6572,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3613,(R Z7270 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z564,Z5250,Z564,Z564⟩,⟨Z1712,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨Z2625,(R Z6802 u68 68),Z2625,Z2625⟩,⟨Z3835,Z7557,Z3835,Z3835⟩⟩,⟨⟨Z811,(R (R Z5374 u90 90) u106 106),Z811,Z811⟩,⟨Z1893,Z6110,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6898,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4575 u106 106) u117 117),(R Z7751 u28 28),(R (R Z4575 u106 106) u117 117),(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨Z1121,Z5516,Z1121,Z1121⟩,⟨(R u46 Z2147 46),(R Z6344 u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3373,Z7082,Z3373,Z3373⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4863 u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z5561,Z1235,Z1235⟩,⟨Z2251,Z6448,Z2251,Z2251⟩,⟨Z3434,(R Z7128 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z404 1),Z5007,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1565,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1565,Z1565⟩,⟨Z2472,(R Z6713 u68 68),Z2472,Z2472⟩,⟨Z3663,(R Z7375 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5281 u107 107) u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1764 u106 106),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2694,(R (R Z6840 u28 28) u68 68),Z2694,Z2694⟩,⟨(R Z4007 u76 76),Z7608,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩,⟨⟨Z909,(R (R (R Z5407 u63 63) u90 90) u127 127),Z909,Z909⟩,⟨Z1956,Z6178,Z1956,Z1956⟩,⟨Z3102,Z6932,Z3102,Z3102⟩,⟨(R (R Z4741 u76 76) u106 106),Z7811,(R (R Z4741 u76 76) u106 106),(R (R Z4741 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4889 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R Z5612 u106 106),Z1358,Z1358⟩,⟨Z2285,(R Z6502 u24 24),Z2285,Z2285⟩,⟨Z3503,Z7188,Z3503,Z3503⟩⟩,⟨⟨Z462,(R (R Z5046 u63 63) u127 127),Z462,Z462⟩,⟨Z1640,(R (R Z5754 u106 106) u107 107),Z1640,Z1640⟩,⟨(R u57 Z2512 57),(R Z6744 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3750,(R Z7445 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R Z701 u110 110),(R Z5314 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1822,(R (R Z5992 u28 28) u68 68),Z1822,Z1822⟩,⟨Z2825,(R Z6862 u68 68),Z2825,Z2825⟩,⟨Z4223,(R (R (R Z7695 u24 24) u28 28) u52 52),Z4223,Z4223⟩⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5457,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z6236,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R Z6993 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4941 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R Z2345 u110 110),(R Z6538 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3564,(R (R Z7238 u24 24) u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5214,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2592,(R (R Z6777 u52 52) u68 68),Z2592,Z2592⟩,⟨Z3803,(R Z7523 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z771,(R Z5352 u90 90),Z771,Z771⟩,⟨Z1856,Z6044,Z1856,Z1856⟩,⟨(R u121 Z2949 121),Z6886,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4491,(R Z7737 u28 28),Z4491,Z4491⟩⟩,⟨⟨Z1103,Z5486,Z1103,Z1103⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6296,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3322,(R Z7043 u28 28),Z3322,Z3322⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4968,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1495,Z5696,Z1495,Z1495⟩,⟨Z2423,(R Z6596 u52 52),Z2423,Z2423⟩,⟨Z3617,Z7303,Z3617,Z3617⟩⟩,⟨⟨Z609,(R Z5259 u107 107),Z609,Z609⟩,⟨Z1729,(R (R Z5822 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2637 u52 52),(R Z6811 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3858,(R (R Z7578 u24 24) u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6120,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6905,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7760 u28 28),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨Z1126,Z5524,Z1126,Z1126⟩,⟨(R Z2160 u58 58),(R Z6360 u24 24),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,Z7088,Z3382,Z3382⟩,(R Z4842 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4849 u76 76) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5536,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2212,(R Z6394 u52 52),Z2212,Z2212⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),(R Z4981 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1530 126),(R Z5709 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6632,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3635,Z7336,Z3635,Z3635⟩⟩,⟨⟨Z631,(R Z5269 u106 106),Z631,Z631⟩,⟨Z1741,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1741,Z1741⟩,⟨Z2645,(R Z6823 u68 68),Z2645,Z2645⟩,⟨Z3863,(R Z7588 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5384 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6132 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3033 57),Z6912,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4691 u63 63) u127 127),Z7772,(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4869 u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1274 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,Z6464,Z2256,Z2256⟩,⟨Z3446,(R (R Z7135 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R Z5014 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1584 87),(R (R Z5731 u63 63) u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2489,(R Z6725 u68 68),Z2489,Z2489⟩,⟨Z3690,Z7405,Z3690,Z3690⟩⟩,⟨⟨Z679,Z5290,Z679,Z679⟩,⟨Z1788,(R Z5962 u68 68),Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6845 u28 28) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4067,(R (R Z7633 u24 24) u28 28),Z4067,Z4067⟩⟩,⟨⟨(R Z915 u90 90),(R Z5427 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1966,(R Z6192 u24 24),Z1966,Z1966⟩,⟨Z3115,(R Z6957 u52 52),Z3115,Z3115⟩,⟨(R (R Z4747 u76 76) u117 117),(R Z7825 u52 52),(R (R Z4747 u76 76) u117 117),(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1372,(R (R Z5631 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6512 u24 24),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3515,(R Z7204 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5194 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1649,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R Z6752 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R Z7491 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z710 7),(R Z5319 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,(R Z6008 u68 68),Z1831,Z1831⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6869 u68 68),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7708 u24 24),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5467 u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1997 7),(R Z6256 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z7010,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨Z270,(R Z4947 u90 90),Z270,Z270⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5670 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6552 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3572,(R Z7249 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z550,(R Z5225 u106 106),Z550,Z550⟩,⟨(R u65 Z1694 65),(R Z5794 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z6789 u68 68),Z2605,Z2605⟩,⟨Z3826,Z7535,Z3826,Z3826⟩⟩,⟨⟨Z784,(R (R (R Z5362 u63 63) u90 90) u127 127),Z784,Z784⟩,⟨(R Z1867 u68 68),Z6080,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u121 Z2955 121),(R Z6891 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4523,(R Z7743 u28 28),Z4523,Z4523⟩⟩,⟨⟨Z1112,(R (R Z5498 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R Z6310 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7068,Z3341,Z3341⟩,(R Z4821 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4855 u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5544 u106 106),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2244,(R Z6408 u24 24),Z2244,Z2244⟩,⟨Z3422,Z7112,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R Z4992 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1542 126),(R (R Z5713 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,⟨Z3647,Z7342,Z3647,Z3647⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5273 u106 106) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1754,(R (R Z5846 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2649,(R (R Z6831 u24 24) u68 68),Z2649,Z2649⟩,⟨Z3875,(R Z7592 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u20 Z866 20),(R Z5390 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z6921 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4734 u76 76),(R Z7801 u52 52),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4874 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1280 121),Z5587,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,Z6480,Z2260,Z2260⟩,⟨Z3470,Z7153,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z431 65),(R Z5019 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5737 u63 63) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2499,(R Z6733 u68 68),Z2499,Z2499⟩,⟨Z3713,(R Z7412 u24 24),Z3713,Z3713⟩⟩,⟨⟨Z684,(R (R Z5297 u63 63) u127 127),Z684,Z684⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5974 u68 68),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6849 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4117 u63 63) u127 127),Z7663,(R (R Z4117 u63 63) u127 127),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨(R Z943 u23 23),(R Z5439 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1974 u110 110),Z6202,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3119,Z6975,Z3119,Z3119⟩,⟨(R Z4771 u76 76),(R Z7835 u52 52),(R Z4771 u76 76),(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4927 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1377,(R (R Z5642 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2310,(R Z6522 u24 24),Z2310,Z2310⟩,⟨Z3525,(R Z7213 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z497,(R (R Z5199 u90 90) u107 107),Z497,Z497⟩,⟨Z1653,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1653,Z1653⟩,⟨Z2570,(R Z6758 u68 68),Z2570,Z2570⟩,⟨Z3782,(R Z7514 u24 24),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z719 7),(R Z5333 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1845,(R Z6020 u68 68),Z1845,Z1845⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z6876 u52 52) u68 68),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7723 u24 24),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5473 u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 Z2044 56),Z6272,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),Z7022,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨Z293,Z4953,Z293,Z293⟩,⟨Z1447,(R Z5678 u107 107),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6564 u28 28) u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3594,Z7266,Z3594,Z3594⟩⟩,⟨⟨Z557,(R Z5237 u106 106),Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5802 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6797 u68 68),Z2611,Z2611⟩,⟨Z3830,Z7548,Z3830,Z3830⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5371 u90 90),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6895,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4555 u106 106) u107 107),(R Z7748 u28 28),(R (R Z4555 u106 106) u107 107),(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨Z1116,Z5509,Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z6332,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7077,Z3355,Z3355⟩,(R (R Z4828 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4860 u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1177 87),(R Z5549 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2248,Z6428,Z2248,Z2248⟩,⟨Z3428,(R Z7123 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z395 1),Z5004,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1554,(R Z5719 u107 107),Z1554,Z1554⟩,⟨(R u46 Z2465 46),Z6700,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3654,(R Z7355 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z653,(R Z5278 u107 107),Z653,Z653⟩,⟨Z1761,(R (R Z5856 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2663,(R (R Z6835 u24 24) u68 68),Z2663,Z2663⟩,⟨(R Z3983 u76 76),(R Z7596 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1951,Z6172,Z1951,Z1951⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6928,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4738 u76 76),(R Z7806 u52 52),(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5604 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2266,(R (R Z6496 u24 24) u28 28),Z2266,Z2266⟩,⟨Z3498,Z7166,Z3498,Z3498⟩⟩,⟨⟨Z456,(R Z5024 u107 107),Z456,Z456⟩,⟨Z1637,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1637,Z1637⟩,⟨(R Z2504 u110 110),(R (R Z6738 u28 28) u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3725,Z7433,Z3725,Z3725⟩⟩,⟨⟨Z692,(R (R Z5306 u63 63) u127 127),Z692,Z692⟩,⟨Z1818,(R (R Z5986 u24 24) u68 68),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6858 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4199,(R (R Z7690 u24 24) u28 28),Z4199,Z4199⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5453 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1984 7),Z6224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6986 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1389,(R (R Z5652 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2339,(R Z6530 u24 24),Z2339,Z2339⟩,⟨Z3531,(R Z7227 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z519,Z5209,Z519,Z519⟩,⟨Z1657,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1657,Z1657⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6764 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R Z7518 u24 24),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z725 7),(R Z5346 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,⟨(R u57 Z2946 57),(R (R Z6883 u52 52) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4471,(R Z7733 u28 28),Z4471,Z4471⟩⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5477 u107 107) u117 117),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2067,(R Z6288 u52 52),Z2067,Z2067⟩,⟨Z3317,Z7039,Z3317,Z3317⟩,(R (R Z4803 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4962 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5689 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,⟨Z3614,Z7278,Z3614,Z3614⟩⟩,⟨⟨(R Z570 u28 28),(R Z5254 u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1723,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1723,Z1723⟩,⟨Z2632,(R (R Z6804 u52 52) u68 68),Z2632,Z2632⟩,⟨Z3840,(R Z7559 u52 52),Z3840,Z3840⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5375 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z6112,Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z6899 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R Z7752 u28 28) u52 52),(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R (R Z4587 u63 63) u106 106) u127 127)⟩⟩,⟨⟨Z1123,(R Z5517 u117 117),Z1123,Z1123⟩,⟨(R u46 Z2149 46),Z6348,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3375,(R Z7084 u24 24),Z3375,Z3375⟩,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R Z5562 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,(R Z6450 u24 24),Z2252,Z2252⟩,⟨Z3437,(R Z7129 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z415 65),(R Z5008 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u23 23),Z5725,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2485,(R Z6715 u68 68),Z2485,Z2485⟩,⟨Z3665,Z7382,Z3665,Z3665⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1765,(R (R Z5868 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2695,(R (R Z6841 u28 28) u68 68),Z2695,Z2695⟩,⟨(R (R Z4011 u76 76) u106 106),Z7614,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z6180,Z1957,Z1957⟩,⟨Z3105,Z6938,Z3105,Z3105⟩,⟨(R (R Z4742 u76 76) u107 107),(R Z7813 u52 52),(R (R Z4742 u76 76) u107 107),(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1364 u28 28),(R Z5615 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6504 u24 24),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3505,Z7189,Z3505,Z3505⟩⟩,⟨⟨Z464,(R (R Z5050 u63 63) u127 127),Z464,Z464⟩,⟨Z1642,(R (R Z5755 u106 106) u107 107),Z1642,Z1642⟩,⟨(R u57 Z2518 57),(R (R Z6746 u52 52) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3752,(R Z7448 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R Z702 u110 110),(R Z5315 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1823,(R Z5996 u68 68),Z1823,Z1823⟩,⟨(R u56 Z2826 56),(R Z6864 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4231,(R (R Z7696 u24 24) u28 28),Z4231,Z4231⟩⟩,⟨⟨Z1023,(R (R Z5463 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6240,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3199 126),(R Z6995 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4942 u90 90) u106 106),Z247,Z247⟩,⟨Z1393,(R (R Z5662 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2346 u110 110),(R Z6540 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3566,(R Z7243 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5216,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2593,(R Z6779 u68 68),Z2593,Z2593⟩,⟨Z3805,(R Z7526 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z777,(R (R Z5353 u90 90) u106 106),Z777,Z777⟩,⟨Z1858,Z6056,Z1858,Z1858⟩,⟨(R u121 Z2951 121),Z6887,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4509 u63 63) u127 127),(R Z7738 u28 28),(R (R Z4509 u63 63) u127 127),(R (R Z4509 u63 63) u127 127)⟩⟩,⟨⟨Z1105,(R (R Z5487 u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6300,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3326,Z7049,Z3326,Z3326⟩,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4969 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1496,(R (R Z5697 u63 63) u127 127),Z1496,Z1496⟩,⟨(R Z2425 u63 63),Z6600,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3619,(R Z7309 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z620,Z5261,Z620,Z620⟩,⟨Z1734,(R (R Z5827 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2640,(R Z6814 u68 68),Z2640,Z2640⟩,⟨Z3859,(R Z7581 u24 24),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5380 u90 90) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6124,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3020 57),(R Z6906 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4627,(R (R Z7761 u28 28) u52 52),Z4627,Z4627⟩⟩,⟨⟨Z1127,Z5525,Z1127,Z1127⟩,⟨Z2194,(R Z6362 u28 28),Z2194,Z2194⟩,⟨Z3384,Z7090,Z3384,Z3384⟩,(R Z4843 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4850 u76 76) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5538 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2213,Z6400,Z2213,Z2213⟩,⟨Z3412,Z7102,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),Z4986,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),(R Z5710 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6644,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3642,Z7337,Z3642,Z3642⟩⟩,⟨⟨Z632,(R Z5270 u106 106),Z632,Z632⟩,⟨Z1744,(R (R Z5837 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2646,(R Z6825 u68 68),Z2646,Z2646⟩,⟨Z3864,(R Z7589 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5385 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z6916,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4707 u63 63) u127 127),Z7778,(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4870 u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1276 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2257,Z6468,Z2257,Z2257⟩,⟨Z3447,Z7146,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),(R Z5015 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1590 87),Z5732,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2490,(R Z6726 u68 68),Z2490,Z2490⟩,⟨Z3691,Z7406,Z3691,Z3691⟩⟩,⟨⟨Z680,(R (R Z5291 u63 63) u127 127),Z680,Z680⟩,⟨Z1790,(R Z5964 u68 68),Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4079,(R Z7638 u24 24),Z4079,Z4079⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5430 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,(R Z6194 u28 28),Z1969,Z1969⟩,⟨Z3116,(R Z6961 u28 28),Z3116,Z3116⟩,⟨(R Z4749 u76 76),(R Z7828 u52 52),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1373,Z5636,Z1373,Z1373⟩,⟨Z2295,(R Z6514 u24 24),Z2295,Z2295⟩,⟨Z3517,(R Z7205 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5195 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1650,(R Z5761 u106 106),Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R (R Z6753 u24 24) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,Z7496,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z713 7),(R Z5321 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1833,(R Z6012 u68 68),Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6870 u68 68),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4379,(R (R Z7710 u24 24) u52 52),Z4379,Z4379⟩⟩,⟨⟨(R u87 Z1051 87),(R (R Z5469 u106 106) u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2030,Z6260,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7018,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z4948 u90 90) u117 117),Z290,Z290⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5671 u63 63) u106 106) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6554 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3589,(R Z7252 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z551,Z5228,Z551,Z551⟩,⟨(R u65 Z1695 65),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,(R (R Z6791 u52 52) u68 68),Z2607,Z2607⟩,⟨Z3827,Z7542,Z3827,Z3827⟩⟩,⟨⟨Z800,(R (R Z5363 u90 90) u106 106),Z800,Z800⟩,⟨(R Z1868 u68 68),Z6084,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u121 Z2956 121),Z6892,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4531,(R Z7744 u28 28),Z4531,Z4531⟩⟩,⟨⟨Z1113,(R (R Z5502 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R Z6312 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z7069,Z3351,Z3351⟩,(R (R Z4822 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4857 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5545 u106 106),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨Z3424,Z7113,Z3424,Z3424⟩⟩,⟨⟨Z387,Z4994,Z387,Z387⟩,⟨(R u126 Z1546 126),(R Z5715 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6672,Z2459,Z2459⟩,⟨Z3649,(R (R Z7343 u24 24) u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5275 u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1757,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1757,Z1757⟩,⟨Z2660,(R (R Z6832 u24 24) u68 68),Z2660,Z2660⟩,⟨Z3881,(R Z7593 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5393 u90 90) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u46 Z1935 46),Z6152,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6924,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R (R Z4735 u76 76) u90 90),Z7802,(R (R Z4735 u76 76) u90 90),(R (R Z4735 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1282 u90 90),(R (R Z5597 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2261,Z6484,Z2261,Z2261⟩,⟨Z3471,Z7158,Z3471,Z3471⟩⟩,⟨⟨Z440,(R (R (R Z5020 u63 63) u106 106) u127 127),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z6734 u68 68),Z2500,Z2500⟩,⟨Z3715,(R Z7413 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z686,(R Z5299 u117 117),Z686,Z686⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5976 u68 68),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6852 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7674,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨Z958,(R (R Z5442 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1975 u110 110),Z6212,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3120,Z6976,Z3120,Z3120⟩,⟨(R Z4772 u76 76),(R Z7844 u52 52),(R Z4772 u76 76),(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4929,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1379,(R Z5643 u117 117),Z1379,Z1379⟩,⟨Z2332,(R Z6524 u24 24),Z2332,Z2332⟩,⟨Z3527,(R Z7216 u24 24),Z3527,Z3527⟩⟩,⟨⟨Z503,(R Z5201 u90 90),Z503,Z503⟩,⟨Z1654,(R Z5768 u106 106),Z1654,Z1654⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6760 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z7515 u24 24),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1846,(R (R Z6022 u52 52) u68 68),Z1846,Z1846⟩,⟨(R u57 Z2939 57),(R (R Z6879 u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4427,(R (R Z7725 u24 24) u52 52),Z4427,Z4427⟩⟩,⟨⟨Z1076,(R Z5474 u107 107),Z1076,Z1076⟩,⟨(R u56 Z2047 56),Z6276,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),Z7023,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4955,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1461,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6566 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3606,Z7267,Z3606,Z3606⟩⟩,⟨⟨Z559,Z5241,Z559,Z559⟩,⟨(R u65 Z1703 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,(R Z6799 u68 68),Z2612,Z2612⟩,⟨Z3832,(R Z7550 u52 52),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1879,Z6102,Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z6896,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4559 u106 106),(R Z7749 u28 28),(R Z4559 u106 106),(R Z4559 u106 106)⟩⟩,⟨⟨Z1118,Z5510,Z1118,Z1118⟩,⟨(R (R Z2131 u106 106) u107 107),Z6334,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3359,Z7078,Z3359,Z3359⟩,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4861 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1210 87),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2249,Z6440,Z2249,Z2249⟩,⟨Z3430,(R Z7124 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z396 1),Z5005,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1556,(R Z5720 u107 107),Z1556,Z1556⟩,⟨(R u46 Z2467 46),Z6708,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3656,(R Z7357 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z654,(R Z5279 u107 107),Z654,Z654⟩,⟨(R Z1762 u106 106),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,(R (R (R Z6837 u24 24) u52 52) u68 68),Z2664,Z2664⟩,⟨(R Z3995 u76 76),Z7605,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z882,(R Z5403 u90 90),Z882,Z882⟩,⟨Z1953,Z6174,Z1953,Z1953⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6930 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4739 u76 76),Z7808,(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4887 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5607 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2267,(R Z6498 u24 24),Z2267,Z2267⟩,⟨Z3500,(R Z7168 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z459,(R (R Z5035 u63 63) u127 127),Z459,Z459⟩,⟨Z1638,(R (R Z5752 u63 63) u127 127),Z1638,Z1638⟩,⟨(R Z2506 u110 110),(R Z6741 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3727,(R (R Z7442 u24 24) u52 52),Z3727,Z3727⟩⟩,⟨⟨Z695,(R (R (R Z5309 u63 63) u117 117) u127 127),Z695,Z695⟩,⟨Z1819,(R (R Z5988 u24 24) u68 68),Z1819,Z1819⟩,⟨(R u126 Z2818 126),(R Z6859 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4211,(R (R Z7692 u24 24) u28 28),Z4211,Z4211⟩⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5454 u106 106),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z6228 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6988 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1390,(R Z5653 u106 106),Z1390,Z1390⟩,⟨(R Z2342 u110 110),(R Z6532 u24 24),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3534,Z7234,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5212 u106 106),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1658,(R Z5774 u106 106),Z1658,Z1658⟩,⟨Z2589,(R Z6767 u68 68),Z2589,Z2589⟩,⟨Z3789,(R (R Z7520 u24 24) u52 52),Z3789,Z3789⟩⟩,⟨⟨Z758,(R Z5347 u90 90),Z758,Z758⟩,⟨Z1852,Z6032,Z1852,Z1852⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4475 u106 106),(R Z7734 u28 28),(R Z4475 u106 106),(R Z4475 u106 106)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6292,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3318,Z7040,Z3318,Z3318⟩,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4965 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1485,Z5691,Z1485,Z1485⟩,⟨Z2402,Z6580,Z2402,Z2402⟩,⟨Z3615,(R Z7288 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5257 u63 63) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1724,Z5817,Z1724,Z1724⟩,⟨(R Z2634 u52 52),(R (R Z6808 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3841,(R Z7566 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5376 u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,Z6114,Z1895,Z1895⟩,⟨(R u121 Z2964 121),Z6900,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4591 u107 107),(R Z7754 u28 28),(R Z4591 u107 107),(R Z4591 u107 107)⟩⟩,⟨⟨Z1124,Z5521,Z1124,Z1124⟩,⟨Z2151,Z6352,Z2151,Z2151⟩,⟨Z3376,(R Z7085 u28 28),Z3376,Z3376⟩,(R (R Z4839 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4866 u76 76) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R Z6452 u24 24),Z2253,Z2253⟩,⟨Z3441,(R Z7130 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5011 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1578 u23 23) u63 63),Z5726,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2486,(R Z6716 u68 68),Z2486,Z2486⟩,⟨Z3668,(R Z7390 u52 52),Z3668,Z3668⟩⟩,⟨⟨Z663,Z5285,Z663,Z663⟩,⟨Z1773,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1773,Z1773⟩,⟨Z2700,(R (R Z6842 u28 28) u68 68),Z2700,Z2700⟩,⟨(R Z4027 u76 76),Z7623,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1960,Z6184,Z1960,Z1960⟩,⟨Z3106,Z6940,Z3106,Z3106⟩,⟨(R Z4743 u76 76),Z7814,(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4894 u76 76) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6506 u24 24),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3509,(R Z7192 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1643,(R (R Z5756 u106 106) u107 107),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6749 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,(R Z7450 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z703 u110 110),(R Z5316 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1825,(R Z6000 u68 68),Z1825,Z1825⟩,⟨(R u56 Z2828 56),(R Z6865 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7700 u24 24),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨Z1032,(R (R Z5464 u106 106) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6244,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R Z6996 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4785 u76 76) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z4943 u90 90) u107 107),Z267,Z267⟩,⟨Z1427,(R (R Z5663 u106 106) u107 107),Z1427,Z1427⟩,⟨Z2347,(R Z6544 u28 28),Z2347,Z2347⟩,⟨Z3568,(R Z7244 u24 24),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5218 u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5784 u106 106) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,(R Z6780 u68 68),Z2598,Z2598⟩,⟨Z3823,(R Z7527 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z779,(R Z5355 u90 90),Z779,Z779⟩,⟨Z1861,(R Z6058 u24 24),Z1861,Z1861⟩,⟨(R u121 Z2952 121),Z6888,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4511 u63 63) u127 127),(R (R Z7739 u28 28) u52 52),(R (R Z4511 u63 63) u127 127),(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨Z1106,Z5488,Z1106,Z1106⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6304,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3333,(R Z7051 u52 52),Z3333,Z3333⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4970 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1497,(R (R Z5701 u63 63) u127 127),Z1497,Z1497⟩,⟨(R Z2426 u63 63),(R Z6622 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3620,Z7312,Z3620,Z3620⟩⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨Z1735,(R Z5828 u117 117),Z1735,Z1735⟩,⟨Z2642,(R (R Z6816 u52 52) u68 68),Z2642,Z2642⟩,⟨Z3860,(R Z7583 u24 24),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6126 u24 24),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4635 u117 117),(R (R Z7764 u28 28) u52 52),(R Z4635 u117 117),(R Z4635 u117 117)⟩⟩,⟨⟨Z1128,(R (R Z5531 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2196,(R Z6364 u28 28),Z2196,Z2196⟩,⟨Z3385,Z7091,Z3385,Z3385⟩,(R (R Z4845 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4852 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5541 u63 63) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3413,Z7103,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4990 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1536 126),(R Z5711 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z6646 u52 52),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3644,Z7338,Z3644,Z3644⟩⟩,⟨⟨Z635,(R Z5271 u106 106),Z635,Z635⟩,⟨Z1750,Z5841,Z1750,Z1750⟩,⟨Z2647,(R Z6828 u68 68),Z2647,Z2647⟩,⟨Z3866,(R Z7590 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z859,(R (R Z5388 u90 90) u107 107),Z859,Z859⟩,⟨Z1925,Z6136,Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4719 u63 63) u117 117) u127 127),Z7798,(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4871 u76 76) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z6472,Z2258,Z2258⟩,⟨Z3449,Z7147,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z428 65),(R Z5016 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5734 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2497,(R Z6731 u68 68),Z2497,Z2497⟩,⟨Z3696,Z7407,Z3696,Z3696⟩⟩,⟨⟨Z681,Z5292,Z681,Z681⟩,⟨Z1791,(R Z5968 u68 68),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6847 u28 28) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4083 u106 106),(R Z7639 u24 24),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩,⟨⟨Z917,Z5431,Z917,Z917⟩,⟨(R Z1971 u110 110),(R Z6196 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3117,Z6966,Z3117,Z3117⟩,⟨(R (R (R Z4750 u63 63) u76 76) u127 127),Z7829,(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4924,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1375,(R (R Z5637 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u46 Z2299 46),(R Z6516 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3519,Z7210,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5196 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1651,(R Z5762 u106 106),Z1651,Z1651⟩,⟨(R Z2556 u117 117),(R (R Z6754 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3778,(R Z7501 u24 24),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1836,(R Z6014 u68 68),Z1836,Z1836⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z6872 u52 52) u68 68),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4383 u106 106),(R Z7714 u24 24),(R Z4383 u106 106),(R Z4383 u106 106)⟩⟩,⟨⟨Z1054,(R Z5471 u106 106),Z1054,Z1054⟩,⟨Z2041,Z6264,Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z7019,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨Z291,(R Z4950 u90 90),Z291,Z291⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5673 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6556 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3591,(R Z7253 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z553,Z5229,Z553,Z553⟩,⟨(R u65 Z1698 65),(R Z5800 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R (R Z6795 u24 24) u68 68),Z2608,Z2608⟩,⟨Z3828,(R Z7544 u52 52),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5364 u90 90) u107 107),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R Z1869 u68 68),Z6086,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u121 Z2957 121),Z6893,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4539 u117 117),(R Z7745 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨Z1114,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2099 57),Z6316,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,(R Z7072 u28 28),Z3352,Z3352⟩,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5546 u106 106),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2246,(R Z6412 u28 28),Z2246,Z2246⟩,⟨Z3425,Z7114,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5001 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1547 u90 90),(R (R (R Z5716 u63 63) u106 106) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2461,Z6680,Z2461,Z2461⟩,⟨Z3651,(R Z7348 u24 24),Z3651,Z3651⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5276 u63 63) u106 106) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1759 u106 106),(R (R Z5852 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,(R (R Z6833 u24 24) u68 68),Z2661,Z2661⟩,⟨(R Z3973 u76 76),(R Z7594 u28 28),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z3071,Z6925,Z3071,Z3071⟩,⟨(R Z4736 u76 76),Z7803,(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4879 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5598 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2262,Z6492,Z2262,Z2262⟩,⟨Z3472,Z7163,Z3472,Z3472⟩⟩,⟨⟨Z452,(R Z5021 u107 107),Z452,Z452⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5742 u63 63) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R Z6735 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3716,Z7419,Z3716,Z3716⟩⟩,⟨⟨Z689,Z5301,Z689,Z689⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5980 u68 68),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6856 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4191 u90 90),(R (R Z7688 u24 24) u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u87 Z961 87),(R Z5444 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1976 u110 110),Z6218,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3121,Z6979,Z3121,Z3121⟩,⟨(R Z4773 u76 76),(R Z7846 u52 52),(R Z4773 u76 76),(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4931,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1386,(R (R Z5646 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2334,(R (R Z6526 u24 24) u52 52),Z2334,Z2334⟩,⟨Z3528,(R Z7217 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z514,(R Z5206 u90 90),Z514,Z514⟩,⟨Z1655,(R (R Z5770 u106 106) u117 117),Z1655,Z1655⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6762 u52 52) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7516 u24 24),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z722 7),(R Z5341 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1847,(R (R Z6024 u52 52) u68 68),Z1847,Z1847⟩,⟨(R u57 Z2941 57),(R Z6880 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4447,(R Z7729 u24 24),Z4447,Z4447⟩⟩,⟨⟨Z1082,(R Z5475 u107 107),Z1082,Z1082⟩,⟨(R u56 Z2049 56),Z6280,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3306 126),Z7035,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4956 u106 106),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5683 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6568 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3611,Z7268,Z3611,Z3611⟩⟩,⟨⟨Z561,(R Z5249 u107 107),Z561,Z561⟩,⟨(R u65 Z1704 65),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6801 u68 68),Z2613,Z2613⟩,⟨Z3833,(R Z7555 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1888,Z6108,Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z6897,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4567 u106 106),(R Z7750 u28 28),(R Z4567 u106 106),(R Z4567 u106 106)⟩⟩,⟨⟨Z1119,(R Z5511 u106 106),Z1119,Z1119⟩,⟨(R u46 Z2141 46),Z6336,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3372,(R Z7080 u52 52),Z3372,Z3372⟩,(R (R Z4834 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4862 u76 76) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2250,(R Z6442 u52 52),Z2250,Z2250⟩,⟨Z3433,(R (R Z7126 u24 24) u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z398 1),Z5006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1559,(R (R Z5721 u107 107) u117 117),Z1559,Z1559⟩,⟨(R u46 Z2469 46),(R Z6712 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3661,(R Z7358 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z657,(R Z5280 u107 107),Z657,Z657⟩,⟨(R Z1763 u106 106),(R (R Z5862 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R (R Z6839 u28 28) u68 68),Z2665,Z2665⟩,⟨(R Z4003 u76 76),Z7607,(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩,⟨⟨Z897,(R Z5406 u90 90),Z897,Z897⟩,⟨Z1954,Z6176,Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6931,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4740 u76 76),(R Z7810 u52 52),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5611 u106 106),Z1341,Z1341⟩,⟨Z2268,(R Z6500 u24 24),Z2268,Z2268⟩,⟨Z3501,Z7176,Z3501,Z3501⟩⟩,⟨⟨Z461,(R (R Z5041 u63 63) u127 127),Z461,Z461⟩,⟨Z1639,(R (R Z5753 u106 106) u107 107),Z1639,Z1639⟩,⟨(R u57 Z2509 57),(R Z6743 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,(R Z7444 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5312 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1820,(R (R Z5990 u28 28) u68 68),Z1820,Z1820⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6861 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4215 u106 106),(R (R Z7693 u24 24) u28 28),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5455 u107 107),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3195 126),(R (R Z6990 u24 24) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4940 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1391,(R Z5659 u117 117),Z1391,Z1391⟩,⟨(R Z2344 u110 110),(R Z6536 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3563,Z7237,Z3563,Z3563⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z5213 u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1659,(R Z5777 u106 106),Z1659,Z1659⟩,⟨Z2590,(R (R Z6769 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3801,(R Z7522 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z770,(R (R (R Z5351 u63 63) u90 90) u127 127),Z770,Z770⟩,⟨Z1855,Z6040,Z1855,Z1855⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4483,(R Z7736 u28 28),Z4483,Z4483⟩⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5484 u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6294,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3319,(R Z7042 u24 24),Z3319,Z3319⟩,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4967,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1490,(R (R Z5692 u63 63) u127 127),Z1490,Z1490⟩,⟨(R Z2422 u63 63),Z6592,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3616,Z7299,Z3616,Z3616⟩⟩,⟨⟨Z599,(R Z5258 u106 106),Z599,Z599⟩,⟨Z1726,Z5821,Z1726,Z1726⟩,⟨(R Z2635 u52 52),(R Z6810 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5377 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z6116,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6904,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4603 u107 107),(R Z7759 u28 28),(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩,⟨⟨Z1125,(R Z5522 u106 106),Z1125,Z1125⟩,⟨(R u46 Z2154 46),(R Z6358 u24 24),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3380,Z7086,Z3380,Z3380⟩,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1245 57),Z5570,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,(R Z6456 u28 28),Z2254,Z2254⟩,⟨Z3443,(R Z7132 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5012 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1580,(R Z5728 u117 117),Z1580,Z1580⟩,⟨Z2487,(R (R Z6720 u24 24) u68 68),Z2487,Z2487⟩,⟨Z3670,(R Z7400 u24 24),Z3670,Z3670⟩⟩,⟨⟨(R u46 Z665 46),Z5287,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1779,(R Z5958 u68 68),Z1779,Z1779⟩,⟨Z2706,(R (R Z6843 u28 28) u68 68),Z2706,Z2706⟩,⟨(R (R Z4035 u76 76) u117 117),(R Z7625 u52 52),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1962,Z6188,Z1962,Z1962⟩,⟨Z3107,Z6942,Z3107,Z3107⟩,⟨(R Z4745 u76 76),(R Z7815 u52 52),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1369,(R Z5620 u107 107),Z1369,Z1369⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6508 u24 24),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3510,Z7198,Z3510,Z3510⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5056 u63 63) u127 127),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1644,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R Z6750 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z7466 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5317 u90 90) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1827,(R Z6002 u68 68),Z1827,Z1827⟩,⟨(R u56 Z2831 56),(R (R Z6867 u52 52) u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R Z4275 u90 90) u106 106),(R Z7705 u24 24),(R (R Z4275 u90 90) u106 106),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5465 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1995 7),Z6248,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z6997 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨Z268,(R Z4944 u90 90),Z268,Z268⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5665 u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6548 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3569,(R (R Z7246 u24 24) u52 52),Z3569,Z3569⟩⟩,⟨⟨Z547,(R (R Z5221 u63 63) u127 127),Z547,Z547⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,(R (R Z6782 u24 24) u68 68),Z2599,Z2599⟩,⟨Z3824,(R (R Z7529 u28 28) u52 52),Z3824,Z3824⟩⟩,⟨⟨Z780,(R Z5356 u90 90),Z780,Z780⟩,⟨Z1865,(R Z6060 u24 24),Z1865,Z1865⟩,⟨(R u121 Z2953 121),Z6889,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4515 u106 106),(R Z7741 u28 28),(R Z4515 u106 106),(R Z4515 u106 106)⟩⟩,⟨⟨Z1108,(R Z5490 u117 117),Z1108,Z1108⟩,⟨Z2083,(R Z6306 u24 24),Z2083,Z2083⟩,⟨Z3335,Z7060,Z3335,Z3335⟩,(R (R Z4816 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4978 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1498,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1498,Z1498⟩,⟨(R Z2427 u63 63),(R Z6624 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3632,(R Z7322 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z623,(R (R Z5267 u63 63) u127 127),Z623,Z623⟩,⟨Z1738,(R (R Z5831 u63 63) u127 127),Z1738,Z1738⟩,⟨Z2643,(R (R Z6818 u24 24) u68 68),Z2643,Z2643⟩,⟨Z3861,(R Z7584 u24 24),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5382 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6128 u24 24),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3022 57),Z6910,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4647 u63 63) u127 127),(R Z7765 u28 28),(R (R Z4647 u63 63) u127 127),(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5532 u106 106),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨Z3386,(R Z7093 u52 52),Z3386,Z3386⟩,(R Z4847 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26850 ok26850)
