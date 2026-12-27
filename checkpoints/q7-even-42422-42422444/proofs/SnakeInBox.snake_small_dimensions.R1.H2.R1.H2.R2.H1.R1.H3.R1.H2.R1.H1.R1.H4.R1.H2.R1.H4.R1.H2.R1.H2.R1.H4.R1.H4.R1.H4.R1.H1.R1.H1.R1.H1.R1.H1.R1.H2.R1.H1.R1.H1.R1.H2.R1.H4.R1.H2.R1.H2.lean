import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s13870 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 999903583229689918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 112713432342661) (lf 17249067231) (lf 119859653066816)) (node (lf 1433739) (lf 6107619411) (lf 3490139) (lf 1008900880974135340)) (node (lf 11476967587) (lf 141302345490641) (lf 16643981319) (lf 7379562422871689527354)) (node (lf 1387172460461703204) (lf 1007715) (lf 119856096297046) (lf 1144050653250650198))) (node (node (lf 11074084997) (lf 128107132035209) (lf 3383707) (lf 13691027532)) (node (lf 10403111059) (lf 8120967253) (lf 3375481) (lf 1144016568389681204)) (node (lf 10994520702000933650442) (lf 56631493189671) (lf 112155286732811) (lf 9372062984415078187066)) (node (lf 103916399648923) (lf 1108019663920054450) (lf 136349911810076) (lf 101166881923120))) (node (node (lf 106507) (lf 112713566560397) (lf 3506477) (lf 14630551642)) (node (lf 120407060603027) (lf 999920078253867162) (lf 3383707) (lf 139646433148980)) (node (lf 8707655931444491223180) (lf 1941675) (lf 6711328779) (lf 1144024264971288648)) (node (lf 69823350956091) (lf 7986667575) (lf 13422362676) (lf 7453340366678639755276))) (node (node (lf 112711552835717) (lf 1712209) (lf 3408193) (lf 1144008871808237612)) (node (lf 990895282651873428) (lf 140202833862875) (lf 425995) (lf 109956934729782)) (node (lf 4362477613) (lf 2089191) (lf 1008911876090232843) (lf 123151745466452)) (node (lf 1144019321196232862) (lf 2105589) (lf 14630469686) (lf 8191120065332397817882)))) (node (node (node (node (lf 1597573) (lf 1044943977549987910) (lf 1597573) (lf 1597573)) (lf 1035941177349128326) (lf 17114587327) (lf 136352327729216)) (node (lf 1433759) (lf 1531287650685304900) (lf 3391845) (lf 105557411676212)) (node (lf 15235113123) (lf 1153045214564942032) (lf 94561624227851) (lf 9150503897146556252218)) (node (lf 1396180759832092722) (lf 679987) (lf 9328951382) (lf 134705744666728))) (node (node (lf 11074183301) (lf 120410416455883) (lf 3391773) (lf 14630469716)) (node (lf 10470203538) (lf 991317) (lf 3473785) (lf 109956934729780)) (node (lf 12550774955) (lf 7047274597) (lf 119852807651339) (lf 981890277923520576)) (node (lf 855787295844221098) (lf 958517) (lf 11543167020) (lf 101166210940966))) (node (node (lf 1155211) (lf 8707854109071898083468) (lf 3391797) (lf 15033204832)) (node (lf 6862900449933387776138) (lf 14832853197) (lf 10469212171) (lf 1144037459110920244)) (node (lf 3154468903) (lf 1663147) (lf 918836583665713163) (lf 1117002666804543560)) (node (lf 106115691405487) (lf 1693419988264583272) (lf 14630469684) (lf 101165405732890))) (node (node (lf 7527046280383705464964) (lf 123709085573321) (lf 3375437) (lf 9150422824656682041388)) (node (lf 6375858207) (lf 140202699612367) (lf 12885426187) (lf 6711574582)) (node (lf 864788446912544912) (lf 2089135) (lf 112155958018059) (lf 123152013983828)) (node (lf 106115691421873) (lf 2007277) (lf 16643981366) (lf 7674701303260138422298)))) (node (node (node (node (lf 1335435) (lf 8560181070686570725444) (lf 1335435) (lf 1335435)) (lf 7047028807) (lf 17249067201) (lf 119860189937736)) (node (lf 9731940489) (lf 5839167561) (lf 3424615) (lf 123151745204276)) (node (lf 55528894275589) (lf 6913040483) (lf 94563637493771) (lf 1008908577555513402)) (node (lf 2031801) (lf 2007251) (lf 119853479051275) (lf 10067542139))) (node (node (lf 581639) (lf 14698504387) (lf 3522845) (lf 16643981396)) (node (lf 10134634630) (lf 12765696389844703002698) (lf 3375485) (lf 1035940071326974004)) (node (lf 1417261) (lf 8121032805) (lf 102258474139659) (lf 1008911876090413120)) (node (lf 12953559227) (lf 8121147495) (lf 11543429164) (lf 114361558433872))) (node (node (lf 1155085) (lf 14027448519) (lf 3522869) (lf 16643981412)) (node (lf 1946378253) (lf 14832738461) (lf 864776894657298443) (lf 1117019159478976564)) (node (lf 12819243183) (lf 893005) (lf 981886979388424203) (lf 1008918473160163404)) (node (lf 140200686117023) (lf 1153058410315284664) (lf 16643981364) (lf 101166882144304))) (node (node (lf 385035) (lf 123709085524113) (lf 3539277) (lf 8265060173910305767468)) (node (lf 14966579351) (lf 1144037465621381278) (lf 1138772) (lf 6711590966)) (node (lf 105564995944592) (lf 202317388120144) (lf 1144026463994478603) (lf 139646433263700)) (node (lf 13624713411) (lf 1941693) (lf 119859250413626) (lf 891813892698193962)))) (node (node (node (lf 1597603) (lf 110514274869385) (lf 1157564758855778496) (lf 139651399532616)) (node (lf 14026940553) (lf 794711) (lf 3457393) (lf 102260219002932)) (node (lf 10847144907794593103878) (lf 107598678076773038304280644) (lf 94564711235595) (lf 102261292974138)) (node (lf 11585104751532957909034) (lf 2023603) (lf 139646433263627) (lf 765696607303057434))) (node (node (lf 1630343) (lf 12249124497688531386380) (lf 3375405) (lf 819286)) (node (lf 50031738724379) (lf 122610245066907) (lf 3473789) (lf 126450682986548)) (node (lf 95119232770189) (lf 136355080093896) (lf 5771804683) (lf 9371954901322555981888)) (node (lf 12953559197) (lf 8523800663) (lf 139649520484396) (lf 909809597496770572))) (node (node (lf 112710479126669) (lf 14966972619) (lf 3391803) (lf 94563637559340)) (node (lf 121506572230797) (lf 69825498701911) (lf 1008892084880637963) (lf 1008908577555300406)) (node (lf 1433767) (lf 7315497005) (lf 918839882200645643) (lf 1008918473428697164)) (node (lf 1144019871287689390) (lf 1007707) (lf 13422362678) (lf 999903580947988542))) (node (node (lf 1302673) (lf 1008921229322158224) (lf 3359067) (lf 1008900880974118956)) (node (lf 6510092317) (lf 794719) (lf 14630469643) (lf 1117015860944044086)) (node (lf 3557187603) (lf 1007735) (lf 123151745449995) (lf 123152013983830)) (node (lf 55530505150531) (lf 1720444884832141406) (lf 139650460008506) (lf 7674755355251759988778))))) (node (node (node (node (node (lf 1138821) (lf 891820490707484740) (lf 1138821) (lf 1138821)) (lf 109964384813188) (lf 17249067199) (lf 123158187999296)) (node (lf 1695883) (lf 14698569923) (lf 3539291) (lf 9150593961442522431532)) (node (lf 12013838499) (lf 1153045214564942032) (lf 16643981323) (lf 8265006138411358617658)) (node (lf 169332575739954) (lf 1007699) (lf 123151745466379) (lf 9372063005305799114848))) (node (node (lf 13221568645) (lf 1044949476249747652) (lf 3162383) (lf 136353133035596)) (node (lf 12013756563) (lf 794709) (lf 3408249) (lf 981890277923356724)) (node (lf 11745468587) (lf 13208400238713586335782) (lf 5637570571) (lf 9371846814931498893376)) (node (lf 105015911276699) (lf 991349) (lf 85765531271196) (lf 134705745166440))) (node (node (lf 221195) (lf 8707854109071898132676) (lf 3522861) (lf 126458467762266)) (node (lf 120409073885339) (lf 999920078253801626) (lf 3408255) (lf 1008926169741606964)) (node (lf 8707709976289488486540) (lf 15906463915) (lf 139646432886795) (lf 1008916274136924232)) (node (lf 69823350956087) (lf 17114800375) (lf 13690830900) (lf 84672462880794))) (node (node (lf 112711552966797) (lf 6510223437) (lf 3440961) (lf 94563771793452)) (node (lf 990895282651873420) (lf 123710025195679) (lf 442379) (lf 1144024264971190326)) (node (lf 1369129474381430828) (lf 1892559) (lf 105559827677195) (lf 6711590996)) (node (lf 1581121) (lf 2105581) (lf 15033172022) (lf 7453277323980437848090)))) (node (node (node (node (lf 1138823) (lf 999910180299456586) (lf 1138823) (lf 1138823)) (lf 1646665) (lf 1153061708849987774) (lf 139650862661696)) (node (lf 1695903) (lf 6376054855) (lf 3424613) (lf 5637586996)) (node (lf 1351717) (lf 140752589668560) (lf 837764092583575563) (lf 9371864826031473524794)) (node (lf 1396180759362289702) (lf 111830139851395718072385586) (lf 139646433148939) (lf 16443179144))) (node (node (lf 13221666949) (lf 13758980291) (lf 3440925) (lf 15033172052)) (node (lf 10000416900) (lf 794697) (lf 3539321) (lf 112155823800372)) (node (lf 12550791339) (lf 66527500755045) (lf 119856096297012) (lf 1008911876090396736)) (node (lf 855787295844221082) (lf 2040053) (lf 102266124582956) (lf 101166882029616))) (node (node (lf 1269899) (lf 5436465223) (lf 3424565) (lf 136354475212896)) (node (lf 8043492070650799079562) (lf 14832853149) (lf 10470121500) (lf 126450683117620)) (node (lf 4228243499) (lf 129757540335786) (lf 102260219002891) (lf 9150620998433449492552)) (node (lf 106115691405471) (lf 141303956300009) (lf 15033172020) (lf 101166882127920))) (node (node (lf 7527046286980976582794) (lf 123709085556937) (lf 3391821) (lf 900814489111822380)) (node (lf 10671579287) (lf 140202699612319) (lf 13690830859) (lf 136347495596086)) (node (lf 105564995961004) (lf 139653413453998) (lf 981896874993221643) (lf 1117015860944044116)) (node (lf 141300197744817) (lf 2007261) (lf 17046683702) (lf 7674755346455666966554)))) (node (node (node (node (lf 1597579) (lf 8560226106682844512324) (lf 1597579) (lf 1597579)) (lf 5436416069) (lf 17249018081) (lf 123158724870216)) (node (lf 11879456909) (lf 8120885333) (lf 3375473) (lf 6711328820)) (node (lf 11544076450) (lf 1892579) (lf 94563771711499) (lf 102261292957754)) (node (lf 16644571321) (lf 2007219) (lf 1144034160575987723) (lf 16443179156))) (node (node (lf 1122439) (lf 8043708269824413548682) (lf 3211559) (lf 17046683732)) (node (lf 10604437638) (lf 12765696389844703002650) (lf 3391869) (lf 5772050484)) (node (lf 11068532859376786292748) (lf 7047258185) (lf 105557411676171) (lf 105559827857472)) (node (lf 12685107373) (lf 8121147479) (lf 119858310889516) (lf 127555697967208))) (node (node (lf 42334217805837) (lf 14966989007) (lf 3359031) (lf 17046683748)) (node (lf 156132597514252) (lf 1826911) (lf 918820090991050763) (lf 1144050653250650164)) (node (lf 1450159) (lf 892973) (lf 102261292744715) (lf 112156897607756)) (node (lf 140200551866543) (lf 1121531563521933496) (lf 17046683700) (lf 114361558548560))) (node (node (lf 9961593105864873558022) (lf 1008921229322191048) (lf 3424597) (lf 918828888695078956)) (node (lf 14966841503) (lf 1144036915530023070) (lf 704519) (lf 136347495612470)) (node (lf 1466419) (lf 202317388120112) (lf 5772050443) (lf 1117019159478976596)) (node (lf 13624729795) (lf 1810621) (lf 123157785346106) (lf 999900283755282474)))) (node (node (node (lf 7158066364012550996100) (lf 114912455614601) (lf 3227907) (lf 13690896460)) (node (lf 14027202705) (lf 8120885321) (lf 3482023) (lf 981886979388424244)) (node (lf 126455515504774) (lf 107598678076773038304280612) (lf 1144008871808172043) (lf 981886980059775034)) (node (lf 11585104751532957909018) (lf 1859795) (lf 105563585773596) (lf 909811795379175450))) (node (node (lf 79174032212100) (lf 12249124496039062568972) (lf 3391789) (lf 15435874390)) (node (lf 102815008792731) (lf 122610245001371) (lf 3506557) (lf 136347495596084)) (node (lf 97318390243469) (lf 16644907238) (lf 9328836662) (lf 109956934828104)) (node (lf 12684992669) (lf 8523800631) (lf 442420) (lf 6272586616372495335436))) (node (node (lf 112711552868493) (lf 1695947) (lf 3473723) (lf 981879282806980652)) (node (lf 103914386137229) (lf 69825364451415) (lf 85768618082315) (lf 1144016568389681206)) (node (lf 1564847) (lf 1941709) (lf 105558753935371) (lf 9150593979034708475980)) (node (lf 1144019871287689374) (lf 1007675) (lf 13690830902) (lf 6494019610548032061466))) (node (node (lf 1433745) (lf 1008921229187940496) (lf 3391835) (lf 94564711563308)) (node (lf 794689) (lf 6510338129) (lf 15033171979) (lf 1144037459110920246)) (node (lf 3959873587) (lf 974947) (lf 6711574539) (lf 1117015860944044118)) (node (lf 55530505183301) (lf 1720444884832141374) (lf 112163071557696) (lf 891813893100847152))))) (node (node (node (node (node (lf 1204357) (lf 909835988728627270) (lf 1204357) (lf 1204357)) (lf 8486430125394151096454) (lf 141304358756543) (lf 12885721152)) (node (lf 1302663) (lf 14698569875) (lf 3514795) (lf 1116987273641754668)) (node (lf 15235063971) (lf 123709958095056) (lf 17046683659) (lf 9371846811632964010042)) (node (lf 169332575739940) (lf 1007667) (lf 123154631229526) (lf 1117019159478976612))) (node (node (lf 10000375941) (lf 1044949476249747592) (lf 3211535) (lf 139651667968076)) (node (lf 14161240211) (lf 8120868937) (lf 3424633) (lf 1144019866924613684)) (node (lf 102815948431523) (lf 15638257831) (lf 9328820276) (lf 8043699256020504772672)) (node (lf 105015911211163) (lf 958565) (lf 1116978477548601372) (lf 10067542152))) (node (node (lf 352267) (lf 8707854109071898132620) (lf 3178801) (lf 136354072559706)) (node (lf 120409073901723) (lf 990912328639266970) (lf 3441023) (lf 119853479051316)) (node (lf 8707709974640019669132) (lf 1859787) (lf 864793387331960843) (lf 109957874368584)) (node (lf 69823216705591) (lf 16712130791) (lf 688180) (lf 93468555903018))) (node (node (lf 6346382602072256233604) (lf 114912858317001) (lf 3522881) (lf 94564711317548)) (node (lf 990895282651824268) (lf 140202833862863) (lf 12482723851) (lf 112156897542198)) (node (lf 106114751783085) (lf 1892527) (lf 1144019866924613643) (lf 136347495612500)) (node (lf 4362592305) (lf 2105565) (lf 819254) (lf 999900282681540634)))) (node (node (node (node (lf 1335431) (lf 8191291221909447508030) (lf 1335431) (lf 1335431)) (lf 4899528773) (lf 17249067257) (lf 13422461000)) (node (lf 1695919) (lf 12618104422856248672326) (lf 3457381) (lf 5771804724)) (node (lf 55528894275619) (lf 140752589652176) (lf 864785690750451723) (lf 102260353433658)) (node (lf 1573049) (lf 2023669) (lf 139647305891926) (lf 909804098797781004))) (node (node (lf 13221798021) (lf 14698520779) (lf 3473693) (lf 819284)) (node (lf 10470203524) (lf 991329) (lf 3187075) (lf 1008918473160097844)) (node (lf 12550758563) (lf 8121032807) (lf 6711312395) (lf 105559827841088)) (node (lf 855787295844155546) (lf 2023543) (lf 105564659515436) (lf 104465953783870))) (node (node (lf 1400971) (lf 6376005711) (lf 3473717) (lf 139653010145376)) (node (lf 8043618172539944263818) (lf 15101305037) (lf 774704900767711243) (lf 136347495727156)) (node (lf 4228243495) (lf 1941613) (lf 102263910203450) (lf 112155958083660)) (node (lf 140200686117051) (lf 141303956299961) (lf 819252) (lf 114361558532176))) (node (node (lf 90119) (lf 114912724066449) (lf 3457357) (lf 900814489246040108)) (node (lf 12819095707) (lf 1008928926708908190) (lf 1106004) (lf 139646433132598)) (node (lf 97318457409680) (lf 7315726385) (lf 1008918473160097803) (lf 126450683117652)) (node (lf 1153027620231151792) (lf 2007229) (lf 105565599039546) (lf 8191264180520473935898)))) (node (node (node (node (lf 1335443) (lf 8560226107782356140102) (lf 1335443) (lf 1335443)) (lf 7047028805) (lf 17249018049) (lf 13422592072)) (node (lf 14026940557) (lf 712789) (lf 3408241) (lf 139646432886836)) (node (lf 11074289796) (lf 1859779) (lf 981879282806915083) (lf 1116994970223018042)) (node (lf 1531963) (lf 2023651) (lf 123152013983755) (lf 111060741693514))) (node (node (lf 1237127) (lf 1679437) (lf 3195179) (lf 14630469718)) (node (lf 86871553228934) (lf 12765696389844702937114) (lf 3416479) (lf 119852807913524)) (node (lf 11068532857727317475340) (lf 8121032777) (lf 5637586955) (lf 8486484164185122619456)) (node (lf 12685107357) (lf 8121147447) (lf 11543543852) (lf 101165003014156))) (node (node (lf 95117487743109) (lf 1712335) (lf 3424567) (lf 136354877866086)) (node (lf 103914386186389) (lf 53332690034775) (lf 85767544340491) (lf 900822184887795766)) (node (lf 12819226795) (lf 7315693645) (lf 1144016568389681163) (lf 1008918473160179788)) (node (lf 140200551866527) (lf 1153058410180968632) (lf 12482723894) (lf 122058139943006))) (node (node (lf 1187979) (lf 941365585509941392) (lf 3490133) (lf 9150503889449974857772)) (node (lf 532509) (lf 1843297) (lf 1106006) (lf 139646433148982)) (node (lf 3691421747) (lf 1657384043480219696) (lf 9328836692) (lf 1144050653250650196)) (node (lf 14161633475) (lf 1153055660864929980) (lf 12483067962) (lf 7453340383171314171946)))) (node (node (node (lf 9463472261) (lf 128106595147913) (lf 3449251) (lf 13690912844)) (node (lf 10134659219) (lf 712777) (lf 3359091) (lf 1008908577555300404)) (node (lf 1400875) (lf 107598678076771388835266596) (lf 3624304651) (lf 9371927876426256826426)) (node (lf 11585104751532957843482) (lf 1859763) (lf 123155772080156) (lf 909820591472197674))) (node (node (lf 900799099506311300) (lf 114912724082885) (lf 3440941) (lf 16643981398)) (node (lf 120407194837147) (lf 120410684874907) (lf 3539325) (lf 139646433132596)) (node (lf 6936768500368374268044) (lf 15638249672) (lf 119852807667723) (lf 1008916274136907848)) (node (lf 1564735) (lf 7986798679) (lf 12482723892) (lf 7453178237092054122508))) (node (node (lf 95118293049477) (lf 1695943) (lf 3506491) (lf 1008900880973856812)) (node (lf 846763051944411276) (lf 69825364451407) (lf 1144000075715018763) (lf 900825483422728246)) (node (lf 1450033) (lf 1941677) (lf 105558888153099) (lf 1117004865827799116)) (node (lf 9371810785588751483038) (lf 1007725) (lf 688182) (lf 7010528444612839030810))) (node (node (lf 1695889) (lf 5839167571) (lf 3440987) (lf 1116987273641623596)) (node (lf 2886000675) (lf 794705) (lf 819211) (lf 126450683117622)) (node (lf 12550824099) (lf 974931) (lf 136347495596039) (lf 126450683117654)) (node (lf 55531042054213) (lf 14093884496544902398014) (lf 12885590080) (lf 7453340386469849055280))))) (node (node (node (node (node (lf 1335429) (lf 999907981276201030) (lf 1335429) (lf 1335429)) (lf 1035937878814244998) (lf 17114783935) (lf 126456722931776)) (node (lf 1695879) (lf 119860928987282) (lf 3375461) (lf 102258474139700)) (node (lf 12013887651) (lf 140752589668572) (lf 94561490010123) (lf 8043699252721969889338)) (node (lf 11437512784544503578662) (lf 811059) (lf 6711590923) (lf 16443179131))) (node (node (lf 11074117765) (lf 1663051) (lf 3375389) (lf 704596)) (node (lf 85771907383428) (lf 696393) (lf 3449251) (lf 109956800512052)) (node (lf 11611234467) (lf 1908841) (lf 5771788299) (lf 9150503900445091135552)) (node (lf 102816351084699) (lf 958549) (lf 1116978477548617756) (lf 12349259912))) (node (node (lf 614411) (lf 8707854107422429315212) (lf 3375413) (lf 139652607492186)) (node (lf 120409073868947) (lf 15101305051) (lf 3539327) (lf 1144034160575987764)) (node (lf 8707709976289488437388) (lf 1859755) (lf 900822184887795723) (lf 1035937872303915080)) (node (lf 69823216672815) (lf 2039929) (lf 704564) (lf 104463672180798))) (node (node (lf 7526974222789667537028) (lf 123709085573325) (lf 3547567) (lf 1144008871808253996)) (node (lf 4228112411) (lf 140202833862815) (lf 12483387450) (lf 1144026463994478646)) (node (lf 106114751766673) (lf 2089167) (lf 112155823800331) (lf 119853479051348)) (node (lf 175926223028272) (lf 2105533) (lf 15435874358) (lf 7453340374375221149722)))) (node (node (node (node (lf 1204363) (lf 7674737355146901635140) (lf 1204363) (lf 1204363)) (lf 5436416071) (lf 17249067233) (lf 13422477384)) (node (lf 7600842271574581133446) (lf 6510272597) (lf 3506533) (lf 119852807667764)) (node (lf 55528894341157) (lf 1859683) (lf 918828887084204043) (lf 981886979388637242)) (node (lf 16644571321) (lf 2007267) (lf 1008926169741606923) (lf 936825696562053132))) (node (node (lf 319495) (lf 14698537163) (lf 3490077) (lf 15435874388)) (node (lf 86871553228934) (lf 1794139) (lf 3219847) (lf 112156897542196)) (node (lf 6862972516324592599178) (lf 7047274569) (lf 139646432870411) (lf 1116998268757901376)) (node (lf 846779546229620890) (lf 8523817079) (lf 11543412780) (lf 108864000294982))) (node (node (lf 1663115) (lf 14027448523) (lf 3506485) (lf 15435874404)) (node (lf 8043618172539877081226) (lf 15101304989) (lf 837755296490422283) (lf 139646433263668)) (node (lf 11879702699) (lf 893029) (lf 102260353220619) (lf 981896874993287244)) (node (lf 140200686117039) (lf 1153058410315284712) (lf 15435874356) (lf 101166211055654))) (node (node (lf 253963) (lf 123709085556881) (lf 3490125) (lf 918828887621337132)) (node (lf 14966579355) (lf 9371954918371161129118) (lf 688139) (lf 119852807929910)) (node (lf 105564995960976) (lf 7047094321) (lf 112156897542155) (lf 136347495727188)) (node (lf 13356277955) (lf 1941725) (lf 12482936890) (lf 828759099465662500)))) (node (node (node (node (lf 1597587) (lf 8560289163674697580624) (lf 1597587) (lf 1597587)) (lf 7047094345) (lf 17248821441) (lf 136352864600136)) (node (lf 11879456905) (lf 8120967255) (lf 3441009) (lf 864793387331960884)) (node (lf 11544076420) (lf 1859747) (lf 1008900880973791243) (lf 1008908577555529786)) (node (lf 34638576050203) (lf 2023635) (lf 1144037459110920203) (lf 765696606900404250))) (node (node (lf 1368199) (lf 44535388921925) (lf 3244331) (lf 15033172054)) (node (lf 1269787) (lf 12765696388194831515674) (lf 3441021) (lf 123151745450036)) (node (lf 97318390292621) (lf 136904835915977) (lf 9328820278) (lf 9150593972437638709312)) (node (lf 12953559213) (lf 8523800679) (lf 136350985551916) (lf 765694409420652556))) (node (node (lf 95118293082253) (lf 13893198023) (lf 3359035) (lf 139654620758136)) (node (lf 103914386186381) (lf 69825498701915) (lf 85767678558219) (lf 102260219002934)) (node (lf 1433771) (lf 7315693613) (lf 900825483422728203) (lf 112156897624140)) (node (lf 864796144299262110) (lf 1040507) (lf 12885426230) (lf 891817189890900030))) (node (node (lf 1187975) (lf 1008921229322190992) (lf 3359063) (lf 94563772039212)) (node (lf 794653) (lf 6510338129) (lf 704523) (lf 1144034160575987766)) (node (lf 3959857203) (lf 958547) (lf 119852807913483) (lf 119853479051350)) (node (lf 1613893) (lf 2089087) (lf 136351925076026) (lf 8191210146121038413866)))) (node (node (node (lf 10000343173) (lf 128106595131529) (lf 3482023) (lf 123158993305676)) (node (lf 10403094675) (lf 991319) (lf 3252619) (lf 102261292744756)) (node (lf 10994466657705893576714) (lf 107598678076773038304034852) (lf 105557411659787) (lf 9371954898024021098554)) (node (lf 11585104749883086422042) (lf 1728691) (lf 10469802012) (lf 101166881873968))) (node (node (lf 1138699) (lf 114912724082829) (lf 3457325) (lf 17046683734)) (node (lf 102814874558611) (lf 999920078253867210) (lf 3359103) (lf 119852807929908)) (node (lf 8707709976289488486564) (lf 1941707) (lf 123151745204235) (lf 109957874352200)) (node (lf 35738356244535) (lf 7986798647) (lf 12885426228) (lf 7453250294686092181516))) (node (node (lf 112710479093893) (lf 1827023) (lf 3522875) (lf 94564711301164)) (node (lf 990878240020267148) (lf 123710025195727) (lf 11543085067) (lf 1008911876090232886)) (node (lf 4362477615) (lf 15906480301) (lf 981890277923356683) (lf 9372062994310682837068)) (node (lf 1144019871287591070) (lf 208915397509228) (lf 704566) (lf 7674611231267590848538))) (node (node (lf 1302667) (lf 6107603027) (lf 3473755) (lf 1144008871808499756)) (node (lf 3422904355) (lf 123710025212113) (lf 15435874315) (lf 1144050653250650166)) (node (lf 12550824083) (lf 974899) (lf 139646433132555) (lf 139646433263702)) (node (lf 55531042086981) (lf 1720444884831944766) (lf 12885606464) (lf 891817192172601406))))))
set_option maxRecDepth 524288 in
private def p13870 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x132e26584e7001e000c05380350b0a05ec026804b0a56060c2238581032f1f140cb87c28a57012c29580b90f8516060bd8453088a066c05c85810b1b0f040c44585801e000c0538081006a01fc027804b11be0b0c2c282e103c20a542c681c50f8d237e163858585460a542c248dd8092003c001804b0156037201ac07f001e00d246dc41b040e0dc246cc1b70092000c0268011022a051246bc41b091a0c6246ac00300220452469c3db08d523461a884b28213114408448cf82ee112a466c2d70565232e024804b059e038a0b6c08100ea05b2084c4ab0791041e08381090741232617888c780f209da462c09b04ed230e0128093026e01a2460c3b707f522fe1a788ac88af115c25048bd86e622ee10384a8917312bc15948b7809a055404748b582ce06dc1af805b028505c607580a1814200d20b5c17100f605aa459c2d100c60392458c5d1115f0cc42e648ad86220c6a056c2cf060d02a60568005015122ae0e083df08be0672454c25f06d5229e04a8276914b025403448a388ea12ca450c1ff0475227e0e0819c913b0104022813291370f5c1a883fc91330d4444148978252212244ac2c9045a0afa449c2d70569067e1c4819e9123098c1a88238911f06cc1fa413382c204ca446c445084d222e24082b6911312c40bb8445033d221e09481a888ff11b423f488582ee067a441c0470082098c11c488184fe0ada43fc2c9058921f6014811486170b3c072430586160f941824831804620c2066c0c9019a029415f487b804a02aa21fc317087d052e12982f080e701140a5819700e521e604d816e90ef0d6c1a54875800a107a439c15102dd215e0e5808e90770dac41bc313069520ce07988328983097c260483382b620ea260c409097906660bb8198897b056c1b5414186ba04fa09ec14107e204f225dc34f08d512e61ad83f4896f10240ad81de896b210418e44a786ba050a201c15b0806077a24fc40d1065108621083f8807700ec01a449d88de12ca24dc09d0069108e1eb842283b70f5c0ed41198292046224cc3db093112461eb8856856b0f6415a42b187b20ac218ec3a50639047e022811e83070ea40c1418587520612144c3a7051106061d4818087930e8c1e443f987ae0fe20ccc3db03310ade1ec82b685670f64159419f87b6067a0cec3db0339066e1ed819a87f70f5c1fd43ff87ae0ffa18fc3a5063d0c661d2831886370e9418d448b894e124222ac4a708a91216253848a88d712d424e4467896a11aa21dc4b5087510a625a84288003127c000446588ce119222fc46708bd114623384508887119c221443188ce10c2240c485090111d6242847488df1214237442f890a10ba236c49b08d9123624d848c871713041c543df897a0f7a259c4bb07bd127625983de883712e41ef43fd896e0f7a1c5c49d0715000620d800085ab0f6416a43d587ae0ff21e7c3ab07a908ce1d58836825f013c1194069809201a2057c04d025d01ae1d583ce80cf0124033403d809201aa01ac035015d00ce019803c87a70eac1e943d187560f42065c04b0195032602580c890e3103c1fa443f862a006a06fc49b087d02ce01a80b281bb037c1f980dc84130074048841e807300e4104484b8042212a090c09302dd01ce039812090df026c129808e823701f4046816c806f00dc08d486d80fa05ba435c079011205b2434c1c10ba902d601a80b490cf04040a140b1806a02c20b4c09302d10b5614082d50565218e0448862897f0e8c25f48658986116625a845890c701e40b7413b805202aa032c049012604ec032485d879202161ef84a3096a12ca01dc079010a00ea413c035013a02c225fc3af079112be261847b896a11ea252c4a7094912b61d4817703050ff61dc82d907f90cae1958824893305ec0e2819a88af130425f885c886b09540474117823e01ce039811708691116260845688670ea40c08463079110961c583df104e1272211c42107f9019601380648233011401780fd0232047c21984af0869046607e81188077007c01d441f806600ea08bc4af0849033602580cc8227044c0038116819f012c05080ce82c7058c0398445095a108a103c41f093107be01c81ef040d21861fd8421897e1084258c4b107bd207e02580ce83b70ebc40f41d983b602240ec485f80b2092242ec3af10a9118e2518449896a112220ec4a5083a118c0f3485b82ba079a42cc08d05e1215e1dd83fc88a71304229485587ae0ff241fc4bf0982111a225c18307be20fc2254473894e11ca429c481090a117223cc4c108f111de260847690a3129c225484f83720fd2249c35b059208b4121427b87ae0fe41b884bf0982124a139c27300fa09ea426c1cd0355212e019809700750bfe0f982fe87ab104c1ea4849836606ba423c411108b06dc1fa40b581e202d2043c083010e006a421c3a5063e21061ef848b107f129c25b483d820604141d0483b84be023a41cc2cd048920de1e283d2906b0eac1ea483387560f0c1e848318066087c01e430182a60daa17fc04f04ae08ca128c30105fe0fd2102c03304a2086c102482f87be079c25984b508c120b616883f490570ac4414c3df08f2209e26084b0904b0e8c1e4831b0946122625a848890470f7c21f849b097120861348271011d207e1e483fb0942207626084be90370d4c0b0837490330f6c0bd81bf0331) (q (ReplayFast.packedGroup 6 0x5841b9494182c2180a2bac2a10ae924fe03e82f087ff11ac26183fe927b05d4225475585261d52466c27f1199002e025800b127124ee49a81a88d7f0a5c35f468d876a0ecc3464939835606b40268934926f012c02681ac901b0be417e880c926b05f40bf801a88970ea422549338822073420548e191c20fea498c8f903862382421c10f108524a60d88349082224a2473c82509460e1c47348e386fe238a497c355096510c61d4842b086221441ef83850305203e0e183d4842f043c2db4215821e16ca108c217042a084440744cb873a06a20c2c4cb030920be0e1882e925b2144491441d883a0f222d6c10f0b59217e168885e92570e9c2354829874e20a2494c1cd12190efe06281d505820e5c205432b86220ec4195438b82ea0efc1c5485b837a216a47ec8fd0ed1113622681848aeb0a5c359431d82ba20ba11dc23b0aea0c72493c2930de12496087892382ea06021a6c2cb036a0d32477c8ef07bd248614982a10ef1247e1c883f4923b009c033474d852e1d32398c15d027d1cae3958730923707fc2598915030611d448cc3890511245e0858180922b113c228847507be0e0c144484d909a0a22011c22300460892486c90d081524460d480ed0195242e420831a921301840a14279849e09e2482c08b03bd240e2068888920303b40ee426d84da023a47fc3ab08260fd247ec2970ec523e61dd81c307f5233e1ed83a9119d123e1448475091d20fe41f83fa913b0f5c44e48eb88d60ff4251885111d60f22479c31106520d3c46b48a391460a22476c3b707f123a6004811491cb059c0a348c984d60c0a45fc02d0491080610082488d770e8c1d386ba913b11ac25184be91130f0c205488582020452441c86507f521361c481828ff30f6c44447c9875e0ed434a479d86522392073c2cf0f9101ce07380728f37094c464479986ba23e22c0c2c90b01076e1d181da88730b2c21c472f81de1cba3c6c0ef11e515e616888e88adf0ca445f44b78386124224ec0f3096d11c60d8884c814b03bc0524443881a23b221cc0c305850d3606182c1073e06ba15ac043008a221211cc25f02ae023a09ac4e10ade0d340238041008a0d7421c83d9047214542c88577021e07fc09a8443047508e627087f908721e641ed83d706ba0ad42b7823507e20f8c0238041008a0aec24e879d0f1a08e401e8903012606940f64443888611c224ec56f069a030c3cd8903110615e221cc4e107520d3424e8239869a0f8c1f784e10ade0104023888304710ad62b783a9069a011c020891506ba0ad41ef841b088611b444e823b1212241215ac34d0ade245415a835d087215e4023804107ae0f6447e823b11fe16640ff857e91ff0b8448b88fe91fb11c42368443121622744804439910611c422180f9113a133211cc23911fa15e215ac35d122a15bc1d4834d008e010415a889d120a10e420d846d047624260ff851088730d341ec83db0f3214540618908856b0b4c2b783a9069a010c02380410872110422180df08f211bc1ef8911056a220c11d83d70af21e643cd8591122f07fc2bb479b85c2030c2aa47998086011c022879b06861e6248ac2d30ade0ea41a68043008e0d7448a84390882037c23c846f056a220c2af857905c21594487c3d708351fe63fc84e0920711c42368443121d1fe62b783ef07c60d3402380410ff2240c1d4834d008e0114236841b067e0d043ce49158082011428689070ac51fe61ae856f046a0d342bc8263110611c423684430ff2242a489c3d707b2164a3fcc341008e0104022833f06ce1fe445387be92170ea420d83d71215243e1ae890e92230ea41ed841a921f0ea41a6841b07b62422486c3990351242e02080450a36241c2cc4909808201142a9850b120f043c09a490586ba1462481c23904c20c222bcc56f069a011c020804506ba145c2ca810f026a1104237823b03fe15e2480c2e10a2923fe48085948adf23fc1ad856e92030b842c848ff91fe137c1af84ea91ff0d340228041021e04d421e885108860ea40c0838507bd23f6130830c908b005400281148f0b103c20543338666211219ac333065e0cd43c24097812e05ba47dc615108b0cd4328474b86520ccc198874a8e8f1d241968746814b0294422473781da0282397c25905760bba395c72f0e560a4c39b472f851e0a5c39748f9825204fa47bc29505320a7c3b548f586aa0c62479c2bb019523c60e188c091df11440c244638792118c0c1445788ae12fa476c3c300d523ae1bf818291d30d7c031824891cf11240c048e5917e238e226818091c3079c23284c6916706ec45948df836207b246ec2cb07e9211615c881e905b06d4416407780ee01d40f8802b003520de13783088f9306ec071830b013e207a3e3c1b107e91f1620b88448f870e1c0c047b5859e0c222c2c3f107c607b22c0c22d048d15d6237848e8a9b06ec1af8063028514ee027804d106d125e242849689cf0b34273442586220e942124537809e012c16582c28a5709ac1864525903a0fea273c04f0092004c001835b09cd0916168824481a31f2406887b489cf091c122826b040504f6024804d11aa04f2265c31b089b1234226419782ea060a053c1b9119500d61d181c503b5003e46e800f0a6e0a5429d400f8996003c00180a7006a0134025854d0a4a05ec0c1844708a615d41e081970311) (ReplayFast.packedGroup 6 0x6cc09484a684730ea447741a3809a08e2064c0ed034603224dbc083045e20cc16149b58a56060a4d9c5e30bd20a842ee49b18822073436f47d785161f5a4d7c26106111a6e1ec83db0d35263e1d2834f11a5214e429889292f3054c43c48eb876a118a382c3a311d51b0e30587048d7f1afc361494384b604ba211c6ef08c50dfe0e083d70962108c222837f12e124e60df817a91c70cc44714915874e0ea42e24909869e18821eac3b50dcd07160e283d48923071424846f5876a0ebc37a48e58de60f0437f43f986a6250a13dc1b307f1093e1a7827a847f06e447240ad882e02b2009c24f047d000e0098002906f0b3441b48c988262322075c041131d033e07580ce920f06d449c452b874e245211dc3550475002e1ab89068007000c00543bf859a14aa175c2eb077d20de20b883684b3044c08a810112f107ae15d825883d307a40f583f482bf057c1b9447182ba09841ba418788aa061a15cc39f072e24cc15c8470834f0d7c0d38909126923de1a888f6917b22f41e4476186be223a3a1c10f0f391cf61b3808f05d6102a2b7c34b02ae0daa155c2ab0e861cf414e8760822f011408b444d889a15ba4d6c311109126ae1da885d874621724d4c5af051e16c24bac747073621fa473c1c107a90c9619288e68e4706fc0e2872292df093c09748c78116231a328c0e3004a038219ac3fd07020c6210dc33504350b8e171865092db0d7409481b3028923de131837091eb0d4444e484983fe23d23b2c38110490ab647b876505520ab43b0476591ee1dec47b82a30ec909660778258892f0d3c194831106e2125c18c474b86ba04a41a54747845a21da381c35f12d91b7e0dc81ec886b0f944ba421b8e961d1a04cc36b04b60d2a019c0990065081604d8153086900ce10d803304091b5636f81c50e05166e0d9859a8ca30b2c36a425d8c5a194414986388073097401c47a385261d1236cc3ab031e1e8a2cdc84901da06a207dc10b0f3103de0e081c30db103d607a80fb01ee166a07ac60301ea1672177c2ef12de023a064c0a30191182e0e1860a8b5b16fc2d6860492332464225431d837a0c724d3c2cf10e126961d7886092df020c03f804f009625ba4d1c35d0a752686026804b1339267e026804b036606b24cec1b1035905460d9813702a206bc076808e84530d7c0b2897f125a08a441c499b825206cc3cc81450126019a0bcc179030512f612d84bc8d970cc419686ca82130ed4084892293330d3c471497386ae25ca4cbc34f0622235a3b9c3310e7d1dbe3b783290ee51cc619683310ed9079e0df881903ce04743984973821e238a21cc3d907f90fc61168438802303bc4b9400d87de0fc40714007803200440068007036a24ea4bec2c7059e032a4bcc3ef07e6050a3c6c01d12f10fe61ae8129035a06a41ce80a30f1a0d2a13dc329076e09ea136c2d7103a11e413683f8881710444be840a83f707ec47a4033801200ca4cac64f0ca20ca432a49938ca2085c2e848bb91760dd2327c331065a193a083c1b901c502be08380ae819b03b40d280cc93230abc065419b80f2022c13a417b82f6066a078c0f10165263e02280430f75095e0108114815706ec1ae896a813b104c186403b813a00ea00fc01f015507ce12b81f3007126360a9886d060121fe116887e93170b1c17082c091cf056401b48e391ce0dec47148e791ce0f22453c231057d071e07481c702c522761d1889c82c709340b1402d805a07c211fc23f114d06ae0da81ab072620b61ad882c93130e7c0d5498792520afa420c84111e922ee45d83c8930b05ec0df8186910f06cc44348c9859a23224a5c2cd1295255616589549307105c3da479983661e622c0c35b0b01260620980ac9113103444449638596258a38ec3d70e3925fe0b38165011d0c2620782c7061122260ad888892fb07440e7808e8b0b073c0a9858486130b84184497b85ae1242472c05711c9002e0da807f0102077c0054979812201a2185c1b90615077607981dc92ef0394071809f027524e600d80bf12711c761ec83db0e3925d61f380e483e3013c0f8497381e606aa4b8c1c10335052e0a582c292c703044b1496f85e20b0a434c0ed103d07c60f8801a83eb07d409746bb87521aea36ac0bd0581182e0e086d48bf317ac2fc81bf0c1517b62f688690bad17b60e181c50bd921560e0885510ca06724b6c0630489220e0e0888303391fe61d487f885570a8c155496b859e23fa379c3af0de525a616582be92cf0d441ef496580ae038a073c08f00ae039a4b1c285058125862e382930b89257e2fe82930bfd22e614985dc90af070c45c41c98392215a4aec0bb0359256e1ae82cf0f8925660dd805702ce050a0c2c10f0309255e198866d8386076a335c2a9053e19da112c225054a0a4c33642258cee0a6c3354023844a008c20f495581860b124a9c07b00f2077a13ec27d0c6925460a881de8de70ee41dd86f2929f0f14209894d866e01aa4a5c4130a5525262078947859e0c320e9c1d302ae06a2496c26f04ce023a471c8e30635233614b82a10ced1bbe1d983b50ddd22e616b88cd095e1242242c2a10c590df61dc828105b622e442a42ed890a15ba159c10f125909b61be82b284b30964176426584ca09b243dc1750f391cee070887b01c50aae15582990e751d0e15382950e8525160b086009287))) (q (ReplayFast.packedGroup 6 0xed437646c1852e1b0235cc5d3078e22c437186b885cb04a4265899d04b60b9235cc8af11ea1aba1fdc3dd07f62172358c6b103fe1ae240ac3310ca5204e19885b48ccb197c0cb86648b7316e432989250ba520460ad81ec8f6b012c02782c284a7094c186476b874626923adc68d10b90b861ed82e08eb3234c34c473986a2170a338c35106a619c21f9c3f3028d1c7e4a285b28e2f0824425814280a7168431180530b6d193e1b0864e86cf0da41b3808e8e1f0d443ac470d86a22422383c3b313851bf61a9834f0b6909f613f827c880308b4164840105851bee0ff88408def0f2442e84a307b20e041ed871b09121c3c42487068dab09ac4b746a98ed607fc3ad4683916e20e2176c2ed07f912d64d48682891f0e9425a43fb86f6242a191c31106450e5e19686fc823b24e408e881885c31c3414982a10e2d033617086a90f6a03341cb40f787f603dc36a411d823a02dc4ba42e383fe123c42441df85c6023a0d4c1a903be1a160d480ed035d14de1a9834f0d09021e18b808684f309e412342c18a6e25fc1604421811a24121fdc71f0e7206fc37d421180f601f41b54087887e0204043418787760fec0c384c4841f0f5c210420d84220834409820f102119be1eb83d90ded084e4cd835506ae19ba106c213041a20524cdc67b06b21d4a3aec351069e1d72485c3a512151c6e1ec83db0e35021e18a808706d5259611588768ce70d4c1a8834f0ce509d612a82748e670c0404c8315010d094e12983068e5b1cb4149873291f71bd41e447858792069e25184a50912069a3b8c2d306091d461ed89aa8d5b013402481448d571aac15086ac8d4f1dc4149877e85371a9c152829b0d651d363a687508dc323ec3704397872e1e120f8c57903e21c0a238c471114523960db89648f7b0ecc47243dd86f20f72064c39901911d9620b894686330d3c18c409d859e0272265c1b309950cd602187bc83130ee40c441a7874a0cd20d0c1a1034d0546024815087bb0f743b2498b86ba266a1c5c3a9071524d649b893481930e7c064898a93ab0f24254820707f1274e37a885c93a30b3c185809f020d24c603c8930938b0f8c1f3813e93870ed42ef49bb882e0efa2bac5750b9526de34882a10d1526ce1e389b2924f249c374492187660ed437848fd86620aa21d8c3b507621bf2008c0c511fa0b0c1cf801091fb031416245f9924223f22f6c5ed0bf126d60ba81ff1369247648e813e8c1b0f1c30649af8962207417c84b681930b84064878492930ebc1fd48fb85360a943b14029804e00a4072484f859e105c427427780f6023413b475585421d52388c9c311f51c3638682970e21247648e814285530a7c1548762927f0b1c1fa493183720b2c05e865100d2041a15fc39b057d085610a85c8925b01e449f48fb8c4e0a5c31548bb881e24b430bc617061921861a884388f47103c1678949125a185a3b9c2df045e0afa3a0c3d710c11b761678417075e1b7418681bd04c21a040ae88ba86db0db4498473f859a0c32391c1bb00c60b440714681882e1b7a306c60d0d021d0439f87730dc51a063d183310d011c061a789aa8dc70d3c44e46dd91f6115a361c36306ca023a305c60b0dba182c39187008c171b0c0df860b0dc5261e0a1883d137524b6173830685cb02ec49640e785ca0b9c0e780e688e311c42bc487f837621fa499c17101c10ae615c8986904302b44a482e7104122b61708932807b024c01e44ed821622b20d1c4ed034525fe27689c4927713b44db473d89da1cf20d3c4ed034d00b6276802c840b13b4102415189da0542114c4ed04510bbe27682ee881713b4205493589da24ea496c4ed12fd241e276890683e313b40f841c989da072245bc4ed1259039e27680e684cb13b4132489589da24d2437c4ed116d20ce2768832904313b4437408f89da023a30bc4ed1041006e276801a8c1b18344e78616903726bc40d47b585c222520cdc19b0f691b863d1873e8c2f0ccc30b86818d020d3c30789ab0dc121fe1af806302891b8614986e08e930d3c42e474587622172340c74505261d2230cc1b30d01132e09484cb0e95184e0a98168898313040d2887e89831d1c18984c08c1f183c1eb86188c2322541f8839b01990bc612f82f08c1f18444df86130c1a0a3c30749cf881a0f0c035836106790336164822d0e8e033416148a789da2714453801a937f0b1c4df46a9858e0b841cd8345057d10fe276843e8d4f1aa414986a6939b0b2425c461187b218423e3c2c906b61f1a499c933072e0b1c4c349bf85c226fa4e5c35d07e920ae1ec882a8b3713b447781290e960e742cd820493930cc44b948fb85a602b2158c237056123ce1ec885c89eb0abc09744ed89da0a5427a48eb869e0cc442e48cd82ea23aa451c1bb00c60d7c0a3484186aa0c44420431986220ca418c4817825a06ba340c35d0252225c0d6839301e6100c1fa45e7874a23ca0abc3b1076a179a057c34b02ae02ba295c52b03060e141c488a28cf3233434082930cf102e605c87f886670ccc19888fa86670ccc30b421985fa205a0f7c21903dd1ef602080470f79271e0d981a88deb0ecc37a49c5850a0a0c00d49c385260a8431b495f92be18224e0c5b702c218224dfc40f060d265e1ec8996937b096c3a549bb804e045207dc15d01f51c861eb83db0e4126e61aa87f891df) (q (ReplayFast.packedGroup 6 0x9bc42f830b0d0600ac11589bb0405041e0538983106e099c2054095806a00a40ad82d100c6041c4e880a7012a02b4077811d103e08a4340415b805200d43b2826b0c1a0a940ad89730cfe0d3c36e415b869e1b7435e411d81e6056c0f04029801a042c01489990ae900a6014803502ae032e065816502d900a6006810b005204740d8834f104a0ebc1ea41b186aa1bd4412411d86f60e1c2194029801a042c1a787c90792128c244831f104a12a4103830f0656055c01a86b100521aac0ff88f70d6d00a61ae80e703720b3c3b2895b00520e4408a810106ca25641a5827503be1b52073c01911d103364ac81c88197029c0568681137e26c4073408f844a241a01ac331006a233408e4035823a0ed404783c9006a032c06681b1069e0ed41e484a9040e128c1d283fb08d6042c1ec805b0d460fe432d41b18952081c1a781d3092609841b840cd823a00d406583b5069e033434d885c819b0ed41e484a3019a263c34e82a10d31016e0d9812912da018402d81cf009222543428366823b06c4047803501961a241a7811d0d1e0f643ad411d8b46033407c8690806b023c0658035023a0ae44b982bf0212042c0078314857f04741eb8700801f06cc094879912da073c0248061112a24d4210800e85730ed41e484a5074a1b8c352834f13aa198409e84390d8d047601a80cb023a25cc3718667069e04f433789d2853705cc0858378823b1f2434a83c907ae0d3c251892b0d1500d601a88cd006a047425188fa823b112425686db069e0f5c49586d6806b023c06587c90792128c2528459053600d408e871d074a0d3c1fe411d823a255c35040358d4a00d434b429b8f920f24251898f0d0d08960968934811f0cc40d8808e83a707dc0d341b1869e0aa204ac35f059a139c3e28393071e0afa047c08f036e06c4208867903620254065834f061207dc0e9869b0e3221720e9c411036e0d7c11689cd0b0223641c6838f00b60d2c091873c836302543718384812b032c1af82cd09ce1f141c9838f057e032c37182df019a1a6c1a7875a811f08942d58225011e1964150865c811f089437180cb06ae0a6c1c289b7076a0c2442e81f707b21afc0d881cd126e104416482eb0572124c2c087c705d202541c981d3011d0e1636086c885370e944db83b50792217425183db0eb20a8434e422581960a6c4b989bb04490c5646686668537032c4dd829a85bf1f2435083db0e9104f6116874b09960e6c09e42bf8252221c4de88b503910a5e1d284ba835304a41b281a881970cc406580c90313042c4cc40cb8b860324085835511c622bc1aa80c902160fea064c0c9062a1d5c149875281930c5406480cb05260a5c3b440cb862a03243bc82a10ec5032618a8189070a101c14980c9102a0cb41b0876c81930e1418a8189080e0d44149843f13560f643b382df062a0d440c48385080e0a4c21f82bf13560f6c064831512420f2425482070946112435c80cb1036199221fc3150dd1101e18a877f080e0cb41b0877c880f0d44154438583120c5416f892106a21a4c367838506c21b2a1c2c31513560f241ec83db09521b1434f82070192032c40d865e83130c5416f835107460f5c2588385080e22e40ba81c30311101e1d183d708d6130c47c86f0870b0e8c1eb846b098623e434942df801a0c54396418988a6062215fc89d05521b3a144c1ff0511032e4b6898b112e221c3cc800f000a03b4065897d137a0b7c11782be86f3221c42d8798862b0cc418a85db076a0f242518449032e170a18ac33106f20d544b9800d078e063c44e830903fe17744d583d907b61e1c18a85ef0c5618cc31485af081e0b1c1ae888e86f30d5418481ff0b890c561da83c90952081c47b430987461e141bd837911ad0b861aa89b485830f5c1fe42a98e0a0de41c28462847f19ac154897312c1081616582c0839f0c544b241a187ae26ba0cdc3a5132d05b6053882082cf0f6c2f341518f6a229a09ec4c10c2101f603e893a8097012c0d0400f81260542006c5eb02ae05b40e6800d02ce07440078366801b05b42f584090c9e0b842038157027a07340cd800d081609544c18710801b06e411f805707de0034072809f10d1066e0e782cb06ba08fc42388d9071a1cf20b6c1570bd6193c17084110dbe05940b3843f001e0d9c38887a305ce066a0abc16d0ce617ac327836102ae07342dd41578bd60d84339864f05c2104436f815d02ae22f20b6c5eb0c9e0b841b0816d039a19cc0ab85a90baa118a0b6c93108221b7c0b6820506121c422ddc1570b761dcc2d445bb8ce61c6c42e45a98b760f6c2de42e18b5217ac37b870d0e260b84383885c8e330ed44db46f78b5217ac3868719036e10441ae8707078e1bdc1b0833a8e3307b40ae870711791bde42e86f70f1224fa389c1b7082219e60e685cf825209ec48645bb8e8a173a2d5c9730cf116a638987190ce616ec4b985ab0ea216a22ddc6730e3216f43a885ba8bab05d40bb85d48ee725cc42e83d90b651c662f581ed06c2055c339815d11791c4e38985f883db07340d8841103d91c4e33987130bea0f6c490885c8e2719cc2f588ad06c20ec447986408d731c4c14987188bd723f442086b9119a17aa21fc35d0f3225b411f804900ba0b940e489bd073a10fc05f889683bf029c167877303bd21263a589bd025d2106386889c8ddb) (ReplayFast.packedGroup 6 0x45c2ca85f307ae0e94455401980ae01740318141017602fc09487990d86006411440178142023400b8231103e0d2443189c4811b0284206872f00260f8c02e80630156271405a8151011a04ba05ac05700c6062c05e822f05420c02055c40d024624042f6880c814303641d5836c813b04d41fa400581560012035c5870a9e15a42b981ff02cd001614f8135070a0aa44a782cf082625ac04e8269060e001406a80ef01421e94110806b08860bcc1ca82bb0add00161678413060e0e2c06d878d114a001405a87a48717010c02080450f760d2419a438588260efc154c4e1070a0aa21c3c041008a04ca1c2c1b513020b4c1c283870a96151c148854e870f0e1c2ae85570522156a1c3c041008a0c2a1c2c043008e011428685110a26142c28482b50782117442a84810a3622044df8514864314241dd8854861f04cc1a9882286170ad416ec45b0567037c09942a9826a25aa153c82911010a8e4de80cd86ba04a4066400b80160acc21e429f804a140a14ec46f11a10a5628782e50a150a3609a88dc84fb0f1c08941b1903204644c24189866200d4014827d03120d5418481ff051a0f640d882a90cb2050435a41b186aa0c240ff81b0851b26ac4d941b187b617ba0c4c05f0361024e01a818902520d740da879912da1ab40ae8093083a0d9c0de895c84fb27242ba4273870e172a026c04d009e0204041883a84e3076430587ac84070c3c2e5409b813609cc1af820284cf261c09f424f90ce051a00cc019031508fe1ef885d08a20e1449186ca83170d7418b81270315059602781648317250c1a541078c12168407c864a81e31e4c1fa40ad8de61ef43c04025820e099c01280a9122a041c14e829504ca17742e2894f032e0f040ba862f088e214440e8453031616340de80ad0c66253c31788ed05a6232444d861a815b17744df89030c520a0423b83c105a603c4146879106420e2a012c107075606e414e829504ca099c27882cf015a1d944278271129e0b4c130862f04fa009407180ef05ba18b412785850c650096012823e84fb06e4167829f061608243d2401f8412007a083c62704fa041c313894b054d041e083863884fb0a8c31b41078c3a189c2e385df082a041c31d83c500d60cdc153410783fe0ca4188810705c60a8c31f827d137e18da153c2a704c90e362e5828f0b89071e1d4891a820f0f5c08384f309ee071a1c3c4ad0be50e16198839686ff1cc43b7437b866219521bcc3df091e11443e14371878a25321b6c1bb13950d9616b83fe86c70f5c235834d898623e2158c29104c9092614082db049e23b4261848908f60ac418c41438376050a03dc35d04910046008807a85bb105c30b419b8652066a099c3530265021e189808684cb17642e081750c1e112c1a786148097012c1324117869e1c3a07fc3d907be117c1bf8971113e0b7407f811686570ea41a984b2863f0d5c0878238862b25641f788e4838f0c642448495090e20741a788c1092e23b447881c706e50c3e49e86f885e30b343b042ed82a60482175c1cb11bd0a7e413893284f309e41a7892684f30d3c37085f904d609e4396873f060a103c16986a703860db422b4279869e078637089bb0bf1064e36581e0828701740a1414185960502089c29f0326044c13c85c712e616c214fc29f0225064e04f816b03261f2c3d5803b0fa109e608986bb132a063c409816b0662181404f87a1066217941a983df04f211441b085b8822705ac4e081131326063c3f7421985f20862174c0f90bfd0b9e17b863681631f3c05887a885cb0eac206882c85bf070c4704141818604a416f410386ba06ec0a3814100ba040a16fc619069906de1d3852a809706dc4438129099609ec0e78399035a22d412d840b0602012a132c1b706ba04a4265827b1252096c1088301123905b61af826502da07c215fc3d7105d09e62f281c306da09e215cc6490c720a3c31642a18a761b0a0f0c1e10d9908ae44680d281e703cc43740a381ce212204fc22b0c0900b61d0883d014600b200fc0e501c6027c00f40b1816602c403c887484f30f5c3b54275869e0bb2128c1b30822073408e85ce812b225c1ce874a80b3131c4734011836a0b2c1ad822d012a0fc400883910736094402c426f83fe2462133c295053218aa12ac7d70fb109260918144811b0234436423f859e104c1d580ab097201a20a4c25506d500be0178148845705842da414981fa052408b422982a61cca112c3b7077218ea101c27904e5080624d893283eb0e9437d41e186521b420efc3d711b5074e3af81ff0ee906c63aa874c824b09ac166835b0486089c3b8882a820f0d5c4214103824e0542003c125000d01de1a5836303e9017e01480350e2206c402f88b312f2041a02fc0770e0608b41ad805f00c606ec1688305108a0454071810301de207c24e888680bf0b4402f88be836323f411f416d85a2017c100405986b620e443b805903450596115801a82b706ec4bb407780c606ec1ad82d110fe228c45980e30246049c43c809f02de091403b824880f7056c0da807a82b70d6c16881b502b6247c04a415b818610020a8c2cb12c60542014c3310051047617288ee820f1534451810110f900a60148710812b08b44aa407b85a208b41f8801105e100a60148095006a029c20b82d103720d6c25c838d020e0b9c1b3807b00b2)))) (q (q (ReplayFast.packedGroup 6 0xd4414a406f86b213aa011c4fb000e13a401584f912260104022802300de146c29783a9061d008e02180470a861424011851c80df070c0218047112612bc4bd402b802e06d41d5807b002e001c00884e9005618ac2cb85170a7e0e9c3388161057d00ae015851b0a0e143c1eb83a900dd00ae0238041008a00ac1a98133088211bc44885710a420ea4487402b8082011415940238656120444940178046005c0038047008201140ec802b00e2142c2aa853103861fd43e081610ffa053c0b44071800e005c015804300820114038851b0a8606fc16e817a80e3001c00b802b0086011444f845f098e01c429f88e70a7101c60218045113e117c263845b01be0e1c28b880f0a2500ae02185450aca1584299849908be131c0e2855c8047010c01182d3005601c42a28533093221942484071800e008c169802b00e2021c272407180860114190850a807f011421d81328057001c00b803e8047005c003803f008a0d240118017005615140ec853103861fda015c007002e008c02280710086026c1dc88550055026e2ae8017000e008c03880878382026a038c043008a143428583210a35008e00b800700e2021c011851705b2144a011c007002e01c404380230be60b642a74023802e001c0118007002e01c404382d7008601140ce845b08da026c2af822d1132156204dc043008a067422d80df008204ca043c043008201142b2851b010e1552038c017000e01c428282d90045023629981c10a61021e16e819c807f010402285650a361554185852e8047010c02080450ac2165c2f9851705ba227a00bc0070086011400b8023007e0d243f080eb0086011400986130fbe1f6c17d856102c2145a01fc023002e001c1a48409008a010c3ee80eb0c261f6c0f2850d0a8a00ae28f83530ff1008e00b81eb1206222407681d6802f103400383ab002e008c0238043005610243f682f909f500ae00380170086011c01587e70c261f8c0f284e88057001c00b840d0756008e06b80d90139005e1e183ab008e010402287bf066a005c48180a506820d1c05740178082011c19a87370f71001e00b8041008e00ac00383350046033c3dc402b800e008c00b8349008a010407580cf0f6d001e043800701761c8a003c0870e46021c1728007034a25442a64007800e021c015812b02a61532015c0bf002e021c1d5882d007e15e40f8802b086900fe01f80bf02da0234168823d013623ba046c35b007e166c1224087802e008c043896d068a028a043c0170082011c02281290f7d008e0dd83ab004601ee206828c80470b2c00b81bb01c6008c49682cb06ba030400b807b12d20d240dd81450276039203dc1bb002e02f416582bd0402011c02087b880e315742c581c10a9d008e06082cb002e06ec072813b06ba051c03d816e802f06ec1d58023081a0a3400b806300e2010c022808d010e15ac2a889b90a51021e021804707b2021c440408d808601142b3854b1372148a043c3a50902021c4978520810f120c22f8481074a0ad4497854880e3005c02180470aa6164429682b508ba1204440857a802f008c00b8057037600fc036406f853a2262036c129035a07541b3405d856a14ba01cc545056a147a011c063026201b403780710086011c02280390046017404385610ada163c2f98351113e03fc22e83771115021e0218047008201140468469112202ac2ac40238b2e008c2b8405d8376005c01c891300ae018c02e80778ada0d4429f893d0b95017601f8043008a025409480130fbe06b441982fb0fc100e600b8063059600e403b8063008601140a0805d010e02843ef87e9027204dc0aa81dd02050286021804504c615c42a4889f08be131c4738568810f018c04382630ae207042a440878086011c02287eb06921f7a03bc013118e052a02ec043008a15642a283510ff2147a01cc01700ba018c2b683510282165c1eb8561008601142f9889f08be131c01c820505a6124429f403980860114093879707bd005e05083e3081a005c01c80bd0182015c02e80870696049c0d181508073005c050840d00c604c402180470082011401c80cf00ee023423488910ab215c4055c5490ad6214c44f408d80860114222808d0abe164c44f8550811b111423c8043008e011444982b7033e155203bc06d00de01c402180470ac215b42cb858f0be60d443ca80fe8073005c050840d00ba02fc016c0870e95008e02180470082164c2c5889108fe0b5200bc01702720284206872f00260f8c02b805d03760eac046802d018602f415e8151046220f415083cb079a13fc01c8219065e1c5c0118270805b0234050840d002e042c03180470082244c05a802d0ae21664035c891074a0a72016c043005a158c2a985910b0e07041be402d85fe04e400983e3075601ac27f83c5062601dc01682ab066e088a035c10b076e010c022806b01560b642ac88550a9102d60318057007e02ec36184ff016a158c2ac80ab0ac902d648a8913016a09d42cc40b5922a09d402185410af6215c2c840ab808e0104188823b03fe15cc1248576811b028420680170e5e015c02e806302620eac036806f00e200fc02185610ada165c08b8595074a02342c780ff0be602ec36184ff0492160a046c5610086011406182bd02a217cc41e83ad1105005e050840d07c6018c01f8043008a006400b85610b2e) (q (ReplayFast.packedGroup 6 0x50c189898c815f0ea4258407d81860b2c0948141133a0c5403e81c8815701244b6408f86be0b3404740a98b5a175c30285bf10f6181a053c63b0c7218740fa8626814b0fbc1f94047937e00e200fc01f008d028e00f82668143007c1b6409f803e213a04ec01f1059026e00f81e88127007c438408f803e1f12046c01f07e901de01184bf0dda0f22021c2c90071010600f895a8073010401286010b92178402086410072191c1a780568083190400f8043008201dc38f81bb06ba19140c483310dde269c1e486470942207430088f90bc101de32286410662191432086ef069e22f2020c0410c89010e2f080770086172402b834f0c81021e0fe826480ef01dc300407b803e0bc203bc0250c8a00d4320407188a2259a00ac317002a04b40be804b0e8e2442036c06d0046205446680350b9901b60368035076a19b40388077010e12dc07c84c3098a112422c8455013e1924098807b093a09ec0d885f4810f00d4336807101f20b4c32481c3076a20fc03dc3c706660c1413580c90216248c4584077876a0b7a038c0350b3d01b60e1806c80df20fc0c1406d865a076a035c32d00d604640c3406b8332117c263894880bb0ca41bd405b84ee052200fc3eb07da016c00f83ab03221e2a02dc0a907d60fb41f083ab07d2064407840598246054c2534005876e0b043a0829711b6083c245849501d20c8c1b9814d0009015e1d48362809705f440b4049836a012402b806d01760d9a011c711002e016401181bb1196016c20782cf06da0d841e3804b06721b6202dc361078e086c025c2cf0095008e4df83f700ba008c152805a80bb0f6402e88eb07660ed434689c90cc5017602d836900b20a4c2c487a30dc1016e00b85fd00ba0ecc02d867b13aa0f1c1b0837e80b726fc02f833107460f2402d84a280bb19dc35989c90ec5016e24483f7042611ac1ec83810ece008c0fd874e80b30f1c1b0805b132a00d41d889bf078e0e8c1e484a500ba1b1443080590d5d017601a89bf076205d4084842302160f64064827910b9016e01a892680b31aec0c9827900be0f2436284a50871012e1b488ba808f0b3c1b64017805217e400b80cb002e055c023841103a221ac36f4047882206e402580a7116e1d9200bc0170052078200bc0c90216005c02c836100520fdc105802307b20f1c1d183b1132a08fc39c8109008d016601486e08097054c408404786a21b92022c1b5011d0016002816280030014000403987ee00e2021c0230c6a0a4431440398046082c4e786468047191c01c80230082172402180450dde23aa022c3db0be200d41a786ef06620f240d381f707ba042c254820709461224238836101261cd439289ad0e51010e3b382930eed01060148640807f07344cf800b839a002c1b0804a8047191c01186448073191c2e480230c8a19041a7821511c500ae0d985ce80471724132802303c610341b886410bc2190c1a781750e861e742d9810b08960f6c01585f106d204844b6402b87b61e642f84023804a180200bc9bf0e2100460dc81cb01760bac07080e30356230c4ce400b839a06e420882510252243402b81ad01de0d9a003c44b053608e2002c00b0946001427183b507920cb427f83610a0a001c271800b0699003e02d800e8017002c2bd800b002e008c2b3400b802e004423d80050086011c440802b0016017c2c8400b827a1164002805f001500ae023804308f6220422c8429000e078c020856b0a420ad406985490282134a011c05f0009004627780230a1e141c023804308f6220428a84590852010415a80d30a1600442664023808200fc00340178876001c0208045002e008c09985188047011c021847b0af6220411a84590056042c011402b800e078c00280c90b2205040054023889214b44918540802f119c00b84ee800f0014003802909f9005e023804106aa2282005c52d056a154a003c51f0a66002c28680070ac5002e2b180050a660ed40218047006a0cc41e484a308b211ec01c81410abe0adc140855c800f0104022800a800b001414f84e8800b001c26f8041008a0014159842c800f010c02380050856109c42884790046001c29481970a79001600280170991008e44082b7050215ca00bc0430045001e00b80070a5e001c4df80590b95001e003805d008601040cb806f089d001e00b806b000e165c2bf828f0b15001e01580170aaa06cc003850280d726fc29f8535051e14e202ec005099100ae00b8005005613744df84d909aa001414784d6805700ac021804100ba26fc03885ca80bb010c020822b002e0172015c0f900550166291828f0a4d00ae002829f0086010403b84d0802f0a7c01580170532157200bc02b01f200ac1eb8005008e010400b813d09a601ac26d4017800a00ac267801709ae117c02c402b86ba140c1d58005053e010c020802b09a2158420982c7111e151403bc51f00e308ac15a406f885e034a015c35d07ae140c01581b3027a01dc16388fe8057001414f802b099e153c1dc806f03860232037c0430082034c2928426805700142648043008a227c22e842f004701040694017800a0a7c0218045099e227c2684007858e04d447f40058a060a7c002802b09f2005c01182e5000e01bc1ec8043008e141c290852306b20a9a037c0170046001c27783a905ca0f640ca8043008e220424084b300de) (ReplayFast.packedGroup 6 0x2e008806d0752000c04283db07be1144005401581e20ba402f400d8012103c03d4003869e0972000c00105ea0ab2000c0e106c201b4000812b008e045c0bb83db00ee0ef4140842504b90006000808500fa045c00181ed0236004401e806d00a601ac00b83d9008e038446282630f1d000e0b58003022e063c3d0879f07be1144036800b832e01aa001c15d03da03fa000c13106ba000c1ec800d00da06cc01f800b05ea0004049400b86c2045c12e807d02560c4403683a9083604b402e82630015003e144825c801b02f400180c104ba00b41b0812a80171234103831b01f60dd2001c04706ba0214001803f0019002605680230012254c005812906ba013412e81b3001e1e6448e810b004e00540e788950036225c09a80c7003204aa007c023001206f4005825d074a0194036800f022e1d0406480cb05c20352011c00912a621cc4774009801604a40d981ad001223bc02c8097031e05c43d340098252271c0be817f0996096c0d981ad06ba01340118029018a002403081648013019c00484f4805304a44e3817f0996096c0d981ad06ba04e44c88301028e2472011c129138e05fc0d981ad099601e402a89910286225200fc043028e090a00bc6bb07be11440cb4001803e1aec12e8117002e04ec1ec83df0002119422880ef095a001c06040178c5604640db400187fa11cc00b8361000204dc095401784de0362000c10d0222042c00b83df08a2106c103848d07ca0d84095805d063207d40af81f9023200a4011813b02f2000421b811f017202f4015831d0f31007e076825d003e0e041c185fd06c20174171401f81da097408b81c70bf9005e00b82d1022d005e03683ef002e233c0424017802e027c156401792be005c1a9806b001603fc01a83a7057e007c06f402d83fe066a008c2ad0016044c016804500820b3c1fb83e3002200e41834045808a002c089800586c20012022c0b504ba005c087802d06b60d5c02083d90246053a016c09f0059010616781b50186000c02081af0686052409f873a808306d4061804b059e01141cf817f0292013c024403984a6053200bc00b00e1000e061801f027a005c027807500fe020404180030072027c1774017836a04f400f8017013e012c0228041027e0126328801a808306d409e80450096002c0a4814701c619440348953120d005e00f8017028a097c01c4017827a01140da804b0ca2241c44a801b035e005c49680f2803f06d402080c3027a012c04680450092013c328801e809304f406181b5007205242028988808b05040a181488083002c08483d900160d84095825d06222654083402d8016044a00fc0450036101400b401987b204da005c01906c202ac024899506762354477800b031e212c3d9401980c6010403780bb0032100c00f4019910e018c03780c3016e010400c847d098a0d740168227110203242fe88f901c90066428806300da05cc0378041122e0d74001801912d901be0da806f025206b2037c723037a02b408b825d112e05cc036806f0192048c0db406380c604f406181b50252025405081ad009e0514066841880c7037c12e834f00c60f5c1d281b506ba04a444b804d035a0e740de82a300da0d94047406381c201b406f80b707ae018c08b826d015d018e094835d00c60b4404e854d0832026c08e4039818604f401c408f819e1cac02b80d6800b0014047812b04ba01b4090844c800b097408b899502a204ac188807d000a011c01a827f05c5001606d8131074a04ac0f180df07ae00120a8c25d02560c4408b899504ba01c40c2806c829f0e941bc414d855e0bca0a5c2af050d00e6161803882930b1401c4147845a00e20a2c22f007103160628038828708c401c40c7818e00e2061c0c3007105061418038827f0a1401c413d859600e209dc2c7007104d61b081348273268c3614137874a09d209ac1b3035104764d0811c8267177414785e2824f088c1068264820f049c485400d801a041a097c00d096902b600680ac825b0034101412b801a1952093c00d1325014e0068052824700340e94121801a085a08cc00d0d51045e006875c8213003429b4103801a1c8207fc00d138103c6006877a81df003433a40ed801a1c9a075c00d0b41039600686ea81c3003432540df801a195a06dc00d0a010366006867c81af003437c40d5801a1d7a067c00d0f05032e00686fe819300343ba40c1801a1c2205fc00d0cd102f60068714816b00343694085801a17da03ec00d0c4501de006863c80e300342db406d801a1742035c00d0bd1017e00685a6806b00343184029801a1692011c00d0af9005e4b18038801b00340118484801b00d401480230c92023c4b0800d0216005c01183a30bca194c310892307ae01c201ac0290046192401186e11376055a014c023078e173432485e5022605d4011860500da0ed409881bb003e103c329866d038620fc03581810bea042c094835d027e0bb40a24023866201dc02f80290bf60d3c03b8035016a008c1ae804d0376017c09886e30dce0ed41e484a3094212ac244845908a6119403e870b036213b40f3407d8dce0ed403e88f3007101de01a80b500460d7402683a306aa021403e803907b202f41988076810b02f405f833107b60d541d18077810a01da05fc5ef017b0d540ff8331061102d6014827c805b02fc094802d0e96))) (q (ReplayFast.packedGroup 5 0xd3c02b81a10b9500060018001011602ca000c00300360004059808906d5000e3d3801b000200fc0118009002200240158023000a0884001800b014a0c32005c02b012200744a38066801308240118005043a08840078003001200ec0b880dd01a20bf42ce400980360004020879900490016006803905720d3c003800900ae002a001c01b000a00b400f803907c60f9c1ca80210066095c080824f0006004c43b4021800a00b41f3801f072a0f8c010802700520454080824f048221da014c01b000a009c0f78021110a000e01c8003044e007c1ca802d07c60d2a013c01f072a00b41f1801b024e095c0f98101069500160108023043a088410f80e7108a04540828101000a0f8c1f283e7005600a405180270486052c0a340278006089c1a540058042001420f4025801e000417e8024800b008c0108221012209640ad830d0009008e00d833d00720aaa00dc027006a008c00d802b0555000e155803d00020114001879b04ee00c2001c001055600f40178045001e092c00180410063202c19f834506920262001c001055600f401b80b10062000c4058349097a1fcc40080fd00e61f940b887d4806f056401e8036808b0aac017828b008a0b9c0074045807a000402d402f855600f4000802f00b6003a01ec023006900be3fd82ab00020dbc4048023064a084402080b1100e093417b861f007a00bc4028237100620c43d7402f869212f43f887ff01d200ba006c0010019010600188a8804b009402082550c6d002e1c685c68013002c0044043801602a2020c00b01ed00fe005898c8003127c000403d8016250201cc3cf000100d61198000805b20d4000402b88260002014c3cb0001009e1e28000804b002c0ec4023866e000200fc3d30001006e1e880008033002c0c640178002104c39f401582760c0a007c7b10fa600ec3e6400d8c6618fc006828f0c990036329800f0c4a00342e9401192960002007c0010c6618fc4a582b0801b18cc1aa81ff036d002e0128000801317f42ff828f0c05001e09985de800b000401280f48007022442c400180da00d403b8001051e0382000c003000a0002001c0df07ae000c49e806a8003257c089806d000600040048103006a001c1d484b308ea0f7c228844b095a0e2400780c0800f01b41d480030002002408183df08a200d4259847506ba112c4268007071207dc12e8087024a09ac00f400788a200240058273051e0052000c001001603aa000c06d006a000c0db8431119e07dc000892b08c2097418f800d000e0212006c0bf001a04ba000c00106b60f6402381470086091c02880d301f202dc2f9809502250036000800d0225) (q (ReplayFast.packedGroup 1 0x77c00640038036000a002c01b001a00040018039064e005c11283d7014e001437e8915041d001601582d305b60052001c001001a245402182b9000e) (ReplayFast.packedGroup 0 0xc8023000600e40028915000209ac339832704c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13870 : (runProg 6 (evenMask 217) (s13870,get4 s13870 0) p13870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h12 h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u11 := (R u44 (R u16 (R u12 Z553 12) 16) 44)
  have u10 := (R u44 (R u16 (R u12 Z559 12) 16) 44)
  have u4 := (R u44 (R u16 (R u12 Z564 12) 16) 44)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s13870 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7738 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1751,(R u119 Z3245 119),(R (R Z5119 u20 20) u84 84)⟩,⟨(R u71 Z325 71),(R u57 Z2095 57),Z3739,(R Z5278 u107 107)⟩,⟨(R u65 Z843 65),Z2488,(R (R Z4181 u20 20) u84 84),Z5509⟩,⟨(R (R Z1310 u28 28) u30 30),(R u57 Z2942 57),(R Z4592 u107 107),(R Z5816 u107 107)⟩⟩,⟨⟨(R u65 Z64 65),Z1863,Z3341,(R (R (R Z5142 u20 20) u84 84) u114 114)⟩,⟨(R u65 Z424 65),(R u44 Z2254 44),Z3858,(R Z5339 u90 90)⟩,⟨(R Z1049 u53 53),Z2629,(R Z4271 u90 90),Z5586⟩,⟨Z1479,(R (R u121 Z2964 121) u125 125),(R (R Z4919 u20 20) u84 84),(R Z6495 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1957,Z3533,(R (R (R Z5166 u20 20) u84 84) u114 114)⟩,⟨Z632,(R Z2344 u125 125),Z3881,(R (R Z5389 u90 90) u107 107)⟩,⟨Z1125,(R u119 (R u117 Z2749 117) 119),(R (R Z4347 u91 91) u114 114),(R Z5671 u106 106)⟩,⟨Z1557,(R u57 Z3034 57),(R (R (R Z5076 u20 20) u84 84) u90 90),Z7003⟩⟩,⟨⟨Z292,Z2030,Z3615,(R Z5207 u90 90)⟩,⟨(R Z701 u80 80),Z2430,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z5445 u91 91) u107 107)⟩,⟨(R u56 Z1197 56),(R u119 (R u117 Z2862 117) 119),Z4443,(R (R Z5754 u106 106) u107 107)⟩,⟨(R Z1605 u91 91),(R u126 Z3200 126),(R (R (R Z5094 u20 20) u84 84) u91 91),Z7340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7752 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1817 u107 107),(R u119 Z3257 119),(R (R Z5125 u20 20) u84 84)⟩,⟨(R u71 Z330 71),(R (R Z2161 u10 10) u46 46),Z3776,(R (R Z5314 u90 90) u91 91)⟩,⟨(R u65 Z856 65),(R Z2504 u80 80),(R Z4195 u91 91),Z5540⟩,⟨(R (R Z1364 u11 11) u28 28),(R u57 Z2947 57),(R (R Z4600 u107 107) u114 114),Z5947⟩⟩,⟨⟨(R u65 Z69 65),Z1899,Z3452,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R u44 (R u12 Z2258 12) 44),Z3862,(R (R Z5354 u90 90) u107 107)⟩,⟨(R u117 Z1058 117),(R u56 Z2667 56),(R Z4283 u90 90),(R Z5609 u106 106)⟩,⟨(R Z1495 u125 125),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R Z6808 u4 4) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1976,Z3564,(R (R (R Z5172 u20 20) u84 84) u114 114)⟩,⟨Z646,(R u126 Z2382 126),(R (R Z4051 u20 20) u84 84),(R Z5402 u90 90)⟩,⟨(R u7 Z1141 7),(R u119 (R u117 Z2761 117) 119),Z4379,(R Z5696 u114 114)⟩,⟨Z1581,(R (R Z3093 u28 28) u64 64),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z7058 u10 10) u28 28)⟩⟩,⟨⟨Z296,Z2061,Z3671,Z5233⟩,⟨(R u7 Z725 7),Z2441,(R (R Z4139 u20 20) u84 84),(R (R (R Z5467 u91 91) u106 106) u114 114)⟩,⟨(R Z1229 u84 84),(R u119 (R u117 Z2866 117) 119),(R Z4519 u107 107),(R (R Z5768 u106 106) u114 114)⟩,⟨Z1634,(R u126 Z3204 126),(R (R (R Z5100 u20 20) u84 84) u91 91),Z7365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7801,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u44 Z1826 44),(R u126 Z3294 126),(R (R Z5130 u20 20) u84 84)⟩,⟨(R u71 Z361 71),(R u44 Z2244 44),Z3787,(R (R Z5320 u90 90) u91 91)⟩,⟨Z884,(R u57 Z2509 57),(R Z4215 u106 106),(R Z5544 u106 106)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u121 Z2952 121),(R Z4627 u114 114),(R (R Z6103 u10 10) u11 11)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z1914 117),Z3458,(R (R (R Z5155 u20 20) u84 84) u106 106)⟩,⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z2316 u46 46),Z3873,(R Z5368 u90 90)⟩,⟨Z1076,(R u56 Z2677 56),(R Z4315 u91 91),(R Z5618 u107 107)⟩,⟨(R u126 Z1530 126),(R u57 Z3020 57),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z6843 u4 4) u28 28)⟩⟩,⟨⟨Z247,(R u71 Z2010 71),Z3570,(R (R (R Z5181 u20 20) u84 84) u114 114)⟩,⟨(R u16 Z654 16),(R u126 Z2394 126),Z4071,(R Z5410 u90 90)⟩,⟨(R u71 Z1163 71),(R u62 (R u56 Z2786 56) 62),Z4391,(R Z5710 u106 106)⟩,⟨Z1589,(R Z3120 u108 108),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z7238 u11 11) u28 28)⟩⟩,⟨⟨(R u7 Z309 7),Z2074,Z3679,Z5261⟩,⟨(R u71 Z749 71),(R Z2452 u107 107),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R (R Z5475 u91 91) u107 107) u114 114)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R u56 (R Z2899 u55 55) 56) u64 64),Z4551,(R (R Z5778 u106 106) u114 114)⟩,⟨(R u65 Z1692 65),(R u126 Z3208 126),(R (R Z5107 u20 20) u84 84),(R Z7645 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1848,(R Z3315 u120 120),(R (R Z5137 u20 20) u84 84)⟩,⟨(R u71 Z367 71),(R u44 (R u12 Z2249 12) 44),Z3829,(R (R Z5330 u90 90) u106 106)⟩,⟨(R Z940 u20 20),Z2581,(R Z4231 u114 114),(R (R Z5553 u107 107) u114 114)⟩,⟨(R Z1469 u30 30),(R u121 Z2957 121),(R Z4691 u114 114),Z6247⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1948 u46 46),Z3527,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114)⟩,⟨Z609,Z2334,Z3877,(R (R Z5377 u90 90) u106 106)⟩,⟨Z1108,(R (R Z2713 u114 114) u120 120),(R (R Z4335 u91 91) u107 107),Z5637⟩,⟨(R u126 Z1542 126),(R u57 Z3030 57),(R (R Z5072 u20 20) u84 84),(R Z6911 u11 11)⟩⟩,⟨⟨Z288,(R u71 Z2018 71),Z3591,(R (R Z5198 u90 90) u106 106)⟩,⟨Z687,Z2407,Z4095,(R Z5424 u91 91)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u62 Z2792 62),Z4427,(R Z5732 u114 114)⟩,⟨(R Z1601 u91 91),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z7262 u11 11)⟩⟩,⟨⟨(R u71 Z320 71),(R Z2081 u120 120),Z3733,(R Z5270 u106 106)⟩,⟨(R u16 Z774 16),(R u44 (R u16 Z2461 16) 44),(R (R Z4159 u20 20) u84 84),(R Z5492 u91 91)⟩,⟨(R u57 Z1245 57),(R u57 Z2938 57),(R Z4563 u106 106),(R (R Z5796 u107 107) u114 114)⟩,⟨Z1718,(R (R Z3232 u55 55) u64 64),(R (R Z5114 u20 20) u84 84),Z7673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7741 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1762 u106 106) u114 114),(R u119 Z3246 119),(R (R Z5120 u20 20) u84 84)⟩,⟨(R u71 Z326 71),(R u121 Z2126 121),Z3741,Z5296⟩,⟨(R u65 Z845 65),(R Z2501 u108 108),(R (R Z4183 u20 20) u84 84),Z5514⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R u57 Z2943 57),(R Z4595 u107 107),Z5852⟩⟩,⟨⟨(R u65 Z65 65),(R Z1865 u108 108),Z3382,(R (R Z5146 u20 20) u84 84)⟩,⟨(R u65 Z430 65),(R u44 (R u12 Z2255 12) 44),Z3859,(R Z5344 u90 90)⟩,⟨(R u117 Z1053 117),(R Z2635 u55 55),(R (R Z4275 u90 90) u106 106),Z5597⟩,⟨Z1485,(R u62 (R u57 Z2966 57) 62),(R (R Z4937 u90 90) u91 91),(R Z6562 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1971,Z3534,(R (R Z5167 u20 20) u84 84)⟩,⟨Z635,(R Z2345 u125 125),Z3882,(R Z5390 u90 90)⟩,⟨Z1126,(R u117 Z2755 117),(R Z4367 u91 91),(R Z5673 u107 107)⟩,⟨Z1560,(R u121 Z3045 121),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z7037 u10 10) u11 11)⟩⟩,⟨⟨Z293,(R u56 Z2044 56),Z3616,(R (R Z5213 u91 91) u107 107)⟩,⟨(R Z702 u80 80),Z2431,(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z5453 u91 91)⟩,⟨(R (R Z1203 u8 8) u20 20),(R u119 (R u117 Z2863 117) 119),(R Z4447 u114 114),(R (R (R Z5755 u106 106) u107 107) u114 114)⟩,⟨Z1606,(R u126 Z3201 126),(R (R (R Z5095 u20 20) u84 84) u91 91),Z7347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7756 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1818,(R Z3260 u125 125),(R (R Z5126 u20 20) u84 84)⟩,⟨(R u71 Z331 71),(R u44 Z2194 44),Z3778,(R (R (R Z5317 u90 90) u91 91) u106 106)⟩,⟨Z864,(R (R Z2505 u80 80) u108 108),Z4199,Z5541⟩,⟨(R (R Z1365 u11 11) u28 28),(R u57 Z2948 57),(R Z4619 u107 107),(R (R Z5990 u4 4) u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R u117 Z1903 117),Z3454,(R (R (R Z5150 u20 20) u84 84) u106 106)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R u44 (R u12 Z2260 12) 44),Z3864,(R (R Z5363 u90 90) u106 106)⟩,⟨(R u117 Z1064 117),Z2668,(R Z4284 u90 90),(R Z5610 u106 106)⟩,⟨(R Z1496 u125 125),(R u126 (R u121 Z2992 121) 126),(R (R Z5059 u20 20) u84 84),(R (R Z6829 u4 4) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u7 Z1984 7),Z3566,(R (R Z5176 u20 20) u84 84)⟩,⟨Z647,(R u126 Z2384 126),(R (R Z4052 u20 20) u84 84),(R (R Z5403 u90 90) u114 114)⟩,⟨(R u7 Z1143 7),(R (R u117 Z2770 117) u125 125),(R Z4383 u106 106),Z5700⟩,⟨Z1582,Z3102,(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z7118 u10 10) u28 28)⟩⟩,⟨⟨Z297,Z2067,Z3672,(R Z5248 u106 106)⟩,⟨(R u71 Z742 71),Z2443,(R (R Z4147 u20 20) u84 84),(R (R Z5471 u91 91) u106 106)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R u119 Z2876 119) u120 120),Z4523,(R Z5772 u106 106)⟩,⟨Z1641,(R u126 Z3205 126),(R (R (R Z5101 u20 20) u84 84) u91 91),Z7383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7810,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u44 Z1829 44),(R u126 Z3302 126),(R (R Z5131 u20 20) u84 84)⟩,⟨(R u71 Z363 71),(R u44 Z2245 44),Z3826,(R (R (R Z5321 u90 90) u91 91) u114 114)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u121 (R u117 Z2544 117) 121),(R Z4219 u107 107),(R (R Z5545 u106 106) u114 114)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2953 121),Z4647,(R (R Z6130 u10 10) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1919,Z3500,(R (R (R Z5156 u20 20) u84 84) u106 106)⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z2318 u46 46),Z3874,(R (R (R Z5373 u90 90) u106 106) u107 107)⟩,⟨(R Z1100 u30 30),(R u56 Z2678 56),(R Z4319 u91 91),(R (R Z5619 u107 107) u114 114)⟩,⟨(R u126 Z1535 126),(R u57 Z3021 57),(R (R Z5065 u20 20) u84 84),(R (R Z6846 u4 4) u28 28)⟩⟩,⟨⟨Z267,(R u71 Z2012 71),Z3572,(R (R (R Z5182 u20 20) u84 84) u114 114)⟩,⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z2401,Z4079,(R Z5417 u90 90)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R u62 (R u56 Z2787 56) 62),(R Z4399 u114 114),(R (R Z5711 u106 106) u114 114)⟩,⟨Z1594,(R Z3121 u108 108),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z7252 u11 11) u28 28)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z2077 u120 120),Z3710,(R Z5262 u114 114)⟩,⟨(R u71 Z751 71),(R Z2453 u107 107),(R (R (R Z4153 u20 20) u84 84) u107 107),(R (R Z5479 u91 91) u107 107)⟩,⟨Z1235,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R Z4555 u106 106) u107 107),(R Z5781 u106 106)⟩,⟨(R u65 Z1698 65),(R u126 Z3209 126),(R (R Z5108 u20 20) u84 84),(R Z7649 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1851,Z3321,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨(R u71 Z370 71),(R u44 Z2250 44),Z3830,(R Z5332 u90 90)⟩,⟨(R (R Z968 u84 84) u91 91),Z2582,Z4251,(R Z5560 u114 114)⟩,⟨(R Z1470 u30 30),(R u121 Z2961 121),(R (R Z4908 u20 20) u84 84),Z6271⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z1949 u46 46),Z3528,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩,⟨Z628,Z2336,Z3878,(R (R Z5380 u90 90) u106 106)⟩,⟨Z1114,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z4336 u91 91) u107 107),(R (R Z5663 u106 106) u107 107)⟩,⟨(R u126 Z1546 126),(R u57 Z3031 57),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z6920⟩⟩,⟨⟨Z289,(R u119 (R u71 Z2019 71) 119),Z3594,(R Z5200 u90 90)⟩,⟨Z695,Z2413,(R Z4099 u114 114),(R Z5430 u91 91)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R u126 (R u117 Z2806 117) 126),(R Z4431 u106 106),Z5736⟩,⟨(R Z1602 u91 91),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5091 u20 20) u84 84) u91 91),Z7332⟩⟩,⟨⟨(R u71 Z321 71),(R Z2082 u120 120),Z3735,(R (R Z5271 u106 106) u114 114)⟩,⟨(R u16 (R u12 Z777 12) 16),(R u16 Z2463 16),(R (R Z4163 u20 20) u84 84),(R Z5493 u91 91)⟩,⟨(R u57 Z1248 57),(R u57 Z2939 57),(R (R Z4567 u106 106) u114 114),(R Z5800 u107 107)⟩,⟨Z1724,(R (R Z3233 u55 55) u64 64),(R (R Z5116 u20 20) u84 84),(R Z7690 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7748 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1814,Z3247,(R (R (R Z5121 u20 20) u84 84) u114 114)⟩,⟨(R u71 Z327 71),(R u121 Z2128 121),Z3763,(R Z5301 u114 114)⟩,⟨(R u65 Z847 65),(R (R Z2502 u80 80) u108 108),(R (R Z4187 u20 20) u84 84),Z5531⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R u57 Z2944 57),(R Z4596 u107 107),(R Z5855 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1869 u108 108),Z3384,(R (R Z5147 u20 20) u84 84)⟩,⟨(R u65 Z431 65),(R u44 Z2256 44),Z3860,(R Z5351 u90 90)⟩,⟨Z1054,(R u119 Z2646 119),(R (R Z4276 u90 90) u106 106),Z5600⟩,⟨Z1487,(R u62 (R u57 Z2970 57) 62),(R Z5019 u106 106),(R (R (R Z6731 u4 4) u10 10) u11 11)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1974,Z3545,(R (R Z5170 u20 20) u84 84)⟩,⟨Z641,(R Z2346 u125 125),Z3883,(R (R Z5391 u90 90) u114 114)⟩,⟨Z1127,(R u119 (R u117 Z2757 117) 119),Z4371,(R (R Z5674 u107 107) u114 114)⟩,⟨Z1566,(R u121 Z3046 121),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z7041 u10 10) u11 11)⟩⟩,⟨⟨Z294,Z2057,Z3619,(R (R Z5216 u91 91) u114 114)⟩,⟨(R Z704 u80 80),Z2435,(R (R Z4135 u20 20) u84 84),(R (R Z5458 u91 91) u114 114)⟩,⟨Z1210,(R u119 (R u117 Z2864 117) 119),Z4467,(R (R Z5759 u106 106) u107 107)⟩,⟨(R u16 Z1614 16),(R u126 Z3202 126),(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),(R Z7359 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7788,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u44 Z1820 44),(R u126 Z3291 126),(R (R (R Z5128 u20 20) u84 84) u106 106)⟩,⟨(R u71 Z332 71),(R Z2215 u11 11),Z3780,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩,⟨Z873,(R (R Z2506 u80 80) u108 108),Z4203,(R (R Z5542 u106 106) u107 107)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u121 Z2949 121),(R Z4620 u107 107),Z6079⟩⟩,⟨⟨(R u65 Z71 65),(R u117 Z1905 117),Z3455,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R u44 (R u12 Z2261 12) 44),Z3866,(R Z5366 u90 90)⟩,⟨(R u117 Z1067 117),(R u56 Z2671 56),(R (R Z4291 u90 90) u114 114),(R (R Z5611 u106 106) u114 114)⟩,⟨(R Z1497 u125 125),Z3018,(R (R Z5060 u20 20) u84 84),(R (R Z6839 u4 4) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u7 Z1986 7),Z3568,(R (R Z5177 u20 20) u84 84)⟩,⟨Z649,(R u126 Z2388 126),Z4055,(R (R Z5406 u90 90) u114 114)⟩,⟨(R u7 Z1146 7),Z2772,(R Z4384 u106 106),(R (R Z5708 u106 106) u107 107)⟩,⟨Z1583,Z3104,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R (R Z7132 u10 10) u28 28)⟩⟩,⟨⟨(R u7 Z307 7),Z2069,Z3675,(R Z5249 u107 107)⟩,⟨(R u71 Z745 71),(R Z2449 u107 107),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z5472 u91 91) u106 106)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u56 Z2891 56),Z4527,(R (R Z5774 u106 106) u114 114)⟩,⟨(R Z1656 u80 80),(R u126 Z3206 126),(R (R Z5102 u20 20) u84 84),Z7385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u44 Z1832 44),(R u126 Z3303 126),(R (R (R Z5132 u20 20) u84 84) u114 114)⟩,⟨(R u71 Z364 71),(R u44 (R u12 Z2246 12) 44),Z3827,(R (R Z5326 u90 90) u91 91)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u121 (R u117 Z2550 117) 121),Z4223,(R Z5549 u106 106)⟩,⟨Z1447,(R u121 Z2955 121),(R Z4651 u114 114),(R Z6209 u11 11)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1924,Z3519,(R (R (R Z5157 u20 20) u84 84) u107 107)⟩,⟨(R (R Z545 u91 91) u107 107),(R Z2319 u46 46),Z3875,(R (R Z5374 u90 90) u106 106)⟩,⟨(R Z1101 u30 30),(R u56 Z2683 56),(R (R Z4331 u91 91) u106 106),Z5627⟩,⟨(R u126 Z1536 126),(R u57 Z3022 57),(R (R (R Z5067 u20 20) u84 84) u114 114),(R (R Z6891 u10 10) u28 28)⟩⟩,⟨⟨Z285,(R u119 (R u71 Z2013 71) 119),Z3575,(R (R Z5185 u20 20) u84 84)⟩,⟨Z684,Z2402,(R Z4083 u106 106),(R Z5419 u91 91)⟩,⟨(R u71 Z1169 71),(R u62 Z2789 62),Z4419,(R Z5718 u107 107)⟩,⟨Z1595,(R Z3123 u108 108),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R Z7254 u11 11) u28 28)⟩⟩,⟨⟨(R u71 Z318 71),(R Z2079 u120 120),Z3713,Z5266⟩,⟨(R u16 (R u12 Z770 12) 16),Z2454,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z5480 u91 91) u107 107)⟩,⟨(R u57 Z1239 57),(R (R u56 Z2904 56) u64 64),(R (R Z4556 u106 106) u107 107),(R Z5788 u106 106)⟩,⟨(R u65 Z1703 65),(R u126 (R Z3210 u125 125) 126),(R (R (R Z5109 u20 20) u84 84) u114 114),Z7654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1854,Z3333,(R (R (R Z5139 u20 20) u84 84) u107 107)⟩,⟨(R u65 Z415 65),(R u44 (R u12 Z2251 12) 44),Z3833,(R Z5333 u90 90)⟩,⟨Z1023,Z2585,(R (R Z4255 u90 90) u91 91),Z5565⟩,⟨(R Z1471 u30 30),(R u121 Z2962 121),(R (R Z4914 u20 20) u84 84),Z6471⟩⟩,⟨⟨(R Z190 u84 84),Z1951,Z3530,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩,⟨Z629,Z2339,Z3879,(R (R Z5381 u90 90) u106 106)⟩,⟨Z1123,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4339 u91 91),(R Z5665 u106 106)⟩,⟨Z1553,(R u57 Z3032 57),(R (R (R Z5074 u20 20) u84 84) u90 90),Z6926⟩⟩,⟨⟨Z290,(R u119 (R u71 Z2022 71) 119),Z3595,(R Z5201 u90 90)⟩,⟨(R Z699 u80 80),Z2415,Z4119,(R Z5431 u91 91)⟩,⟨Z1182,(R u126 (R u117 Z2807 117) 126),(R Z4435 u107 107),(R Z5741 u114 114)⟩,⟨Z1603,(R u62 Z3181 62),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z7334⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2086 57),Z3737,(R Z5275 u106 106)⟩,⟨(R u1 Z823 1),(R u44 (R u16 Z2472 16) 44),(R (R (R Z4167 u20 20) u84 84) u114 114),(R (R Z5494 u91 91) u114 114)⟩,⟨(R u121 Z1279 121),(R u57 Z2940 57),(R Z4581 u106 106),(R (R Z5802 u107 107) u114 114)⟩,⟨Z1726,(R Z3234 u64 64),(R (R (R Z5117 u20 20) u84 84) u106 106),Z7699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7751 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1815 u107 107),(R u119 Z3255 119),(R (R Z5122 u20 20) u84 84)⟩,⟨(R u71 Z329 71),(R (R Z2131 u106 106) u107 107),Z3775,(R (R Z5313 u90 90) u91 91)⟩,⟨(R u65 Z854 65),(R (R Z2503 u80 80) u108 108),(R Z4191 u90 90),Z5534⟩,⟨(R Z1363 u28 28),(R u57 Z2946 57),(R (R Z4599 u107 107) u114 114),(R Z5915 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1871,Z3451,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107)⟩,⟨(R (R Z487 u76 76) u90 90),(R u44 (R u12 Z2257 12) 44),Z3861,(R (R Z5353 u90 90) u106 106)⟩,⟨(R u117 Z1056 117),Z2666,(R (R Z4279 u90 90) u107 107),Z5606⟩,⟨Z1490,(R u62 (R u57 Z2971 57) 62),(R Z5027 u107 107),(R (R (R Z6754 u4 4) u11 11) u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1975,Z3563,(R (R Z5171 u20 20) u84 84)⟩,⟨Z644,(R u126 Z2377 126),Z3886,(R Z5396 u90 90)⟩,⟨Z1128,(R u119 (R u117 Z2758 117) 119),Z4375,(R Z5693 u114 114)⟩,⟨Z1571,Z3071,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z7044 u10 10) u11 11)⟩⟩,⟨⟨Z295,Z2058,Z3620,(R Z5221 u91 91)⟩,⟨(R u7 Z719 7),Z2437,(R (R Z4136 u20 20) u84 84),(R Z5463 u91 91)⟩,⟨Z1222,(R u119 (R u117 Z2865 117) 119),(R Z4515 u106 106),(R (R Z5762 u106 106) u114 114)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3203 126),(R (R (R Z5097 u20 20) u84 84) u91 91),Z7364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7798,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u44 Z1823 44),(R u126 Z3293 126),(R (R (R Z5129 u20 20) u84 84) u107 107)⟩,⟨(R u71 Z333 71),(R u44 Z2243 44),Z3782,(R (R Z5319 u90 90) u91 91)⟩,⟨Z882,Z2507,Z4211,(R Z5543 u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2951 121),Z4623,Z6083⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z1911 117),Z3456,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩,⟨(R (R Z541 u76 76) u107 107),Z2295,Z3868,(R (R Z5367 u90 90) u114 114)⟩,⟨Z1070,(R u56 Z2672 56),(R Z4311 u90 90),(R Z5615 u106 106)⟩,⟨(R Z1498 u125 125),(R u57 Z3019 57),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z6841 u4 4) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u71 Z2007 71),Z3569,(R (R (R Z5178 u20 20) u84 84) u114 114)⟩,⟨Z651,(R u126 Z2390 126),Z4067,(R (R Z5407 u90 90) u114 114)⟩,⟨(R u71 Z1158 71),(R u62 (R u56 Z2783 56) 62),(R Z4387 u107 107),(R Z5709 u106 106)⟩,⟨Z1588,(R Z3118 u108 108),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z7217 u11 11) u28 28)⟩⟩,⟨⟨(R u7 Z308 7),Z2071,Z3677,(R Z5258 u106 106)⟩,⟨(R u71 Z746 71),Z2451,(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z5473 u91 91) u107 107)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u56 Z2897 56),(R Z4531 u114 114),(R (R Z5777 u106 106) u114 114)⟩,⟨(R u65 Z1689 65),(R u126 Z3207 126),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z7512 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7846,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u44 Z1835 44),(R u126 Z3306 126),(R (R Z5136 u20 20) u84 84)⟩,⟨(R u71 Z366 71),(R u44 Z2248 44),Z3828,(R Z5327 u90 90)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u121 (R u117 Z2551 117) 121),Z4227,(R Z5552 u107 107)⟩,⟨Z1461,(R u121 Z2956 121),Z4671,Z6245⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1925,Z3521,(R (R (R Z5158 u20 20) u84 84) u107 107)⟩,⟨Z599,(R Z2320 u46 46),Z3876,(R (R Z5375 u90 90) u106 106)⟩,⟨Z1105,Z2700,(R (R Z4332 u91 91) u106 106),Z5636⟩,⟨(R u126 Z1541 126),(R u57 Z3029 57),(R (R Z5071 u20 20) u84 84),(R Z6905 u11 11)⟩⟩,⟨⟨Z287,(R u71 Z2016 71),Z3589,(R (R Z5192 u20 20) u84 84)⟩,⟨Z686,Z2404,(R Z4087 u107 107),(R (R Z5421 u91 91) u106 106)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u62 Z2790 62),Z4423,(R (R Z5719 u107 107) u114 114)⟩,⟨(R Z1600 u91 91),(R u62 (R u57 Z3125 57) 62),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z7258 u11 11)⟩⟩,⟨⟨(R u71 Z319 71),(R Z2080 u120 120),Z3716,(R (R Z5268 u106 106) u107 107)⟩,⟨(R u16 (R u12 Z771 12) 16),(R u44 Z2459 44),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z5487 u91 91)⟩,⟨(R u57 Z1242 57),(R u57 Z2936 57),(R Z4559 u106 106),(R (R Z5790 u107 107) u114 114)⟩,⟨Z1712,Z3211,(R (R Z5113 u20 20) u84 84),Z7657⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1860,Z3335,(R (R Z5141 u20 20) u84 84)⟩,⟨(R u65 Z418 65),(R u44 (R u12 Z2252 12) 44),Z3854,(R (R Z5334 u90 90) u114 114)⟩,⟨(R Z1046 u53 53),Z2586,(R Z4263 u90 90),Z5571⟩,⟨(R Z1472 u30 30),(R u121 Z2963 121),(R (R (R Z4915 u20 20) u84 84) u114 114),(R Z6493 u28 28)⟩⟩,⟨⟨Z194,Z1954,Z3531,(R (R (R Z5164 u20 20) u84 84) u107 107)⟩,⟨Z631,(R Z2342 u125 125),Z3880,(R (R Z5382 u90 90) u107 107)⟩,⟨Z1124,(R u119 (R u117 Z2748 117) 119),(R Z4343 u91 91),(R (R Z5666 u106 106) u114 114)⟩,⟨Z1554,(R u57 Z3033 57),(R (R (R Z5075 u20 20) u84 84) u90 90),Z6976⟩⟩,⟨⟨Z291,(R u119 (R u71 Z2023 71) 119),Z3596,(R (R Z5202 u90 90) u114 114)⟩,⟨(R Z700 u80 80),Z2429,(R (R Z4123 u20 20) u84 84),(R Z5436 u91 91)⟩,⟨(R u56 Z1191 56),(R u126 Z2818 126),Z4439,Z5752⟩,⟨(R Z1604 u91 91),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z7338⟩⟩,⟨⟨(R u71 Z324 71),(R u57 Z2089 57),Z3738,(R Z5276 u106 106)⟩,⟨(R u1 Z828 1),Z2482,(R (R Z4171 u20 20) u84 84),(R Z5508 u91 91)⟩,⟨(R u121 Z1280 121),(R u57 Z2941 57),(R Z4587 u106 106),(R (R Z5806 u107 107) u114 114)⟩,⟨Z1729,(R (R Z3235 u55 55) u64 64),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z7734 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13870 ok13870)
