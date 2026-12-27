import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571944439832) (lf 792723699068698660) (lf 90117)) (node (lf 57727112224777) (lf 8486421110491804434490) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 138001058529300) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 936849886690279432) (lf 974947) (lf 974947))) (node (node (lf 900799099506311300) (lf 14228217940) (lf 8781695110963702595632) (lf 900799099506311300)) (node (lf 16040583343) (lf 1026926275271098432) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076869) (lf 1130507971080994852) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007277) (lf 936825693675978764) (lf 2007277) (lf 2007277))) (node (node (lf 5570256915) (lf 8265042148516679974936) (lf 5570256915) (lf 5570256915)) (node (lf 106115691405471) (lf 1008922873220038740) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 138001461477438) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 882796796362391572) (lf 3162411) (lf 3162411))) (node (node (lf 1279072873855746060) (lf 123152416636968) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 8412670172896167501956) (lf 137997836304392) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108013067185963174) (lf 5534689829625983565832) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391835) (lf 93464394285082) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 864793392365174842) (lf 855780697364217904) (lf 1138823)) (node (lf 837765199679471754) (lf 8412724206189379584058) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 999873890375745544) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 15033524320) (lf 114361558040656) (lf 112711552868493)) (node (lf 105564995944592) (lf 9150539933640156676168) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830104726) (lf 16845832358) (lf 135254830104726) (lf 135254830104726)) (node (lf 3219847) (lf 936849886958714892) (lf 3219847) (lf 3219847))) (node (node (lf 83572884127876) (lf 10201415704) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197744817) (lf 1008926170412744794) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668560) (lf 1130514569895690302) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 7674728321559367811092) (lf 3408183) (lf 3408183))) (node (node (lf 2214846489) (lf 837764097147093036) (lf 2214846489) (lf 2214846489)) (node (lf 57729259986953) (lf 134699301781512) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 7231799291609604079624) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506533) (lf 1044949469739221018) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 954868679756480523) (lf 1071961176059789374) (lf 2483134469)) (node (lf 95119232770189) (lf 12483280954) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 16844898330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 6051198665889813790732) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 868363) (lf 1044942872669372484) (lf 1302667)) (node (lf 16644513944) (lf 9150539935839179931724) (lf 16644513944) (lf 16644513944)) (node (lf 12691900407449987481624) (lf 138004682555502) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326217) (lf 91269397430292) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1008908577555300392) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 1026943867457142880) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 16442392646) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 738672808166719510) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 114362699776136) (lf 137998104739852) (lf 114362699776136) (lf 114362699776136)) (node (lf 58830516477995) (lf 91268592173064) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 96761721258016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 981896874993221643) (lf 828759099868315690) (lf 188423)) (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 104461859536928) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 91268860559372) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 10200875032) (lf 8560289163674697580624) (lf 3288473609)) (node (lf 12685107373) (lf 1035940071595622476) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 134702523875376) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 936830091722489876) (lf 3408153) (lf 3408153))) (node (node (lf 3959644179) (lf 981896874993221672) (lf 3959644179) (lf 3959644179)) (node (lf 125908377182403) (lf 125352782151780) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 138004682096728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211601) (lf 114354578259994) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565667) (lf 7379562422871689527354) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 1130525561656688652) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307430383788) (lf 882796795557085192) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539325) (lf 114355115524128) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286727) (lf 119856096297000) (lf 936849888569327652) (lf 286727)) (node (lf 58827831877675) (lf 918836587021303866) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1130514567077117972) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666398940256026706) (lf 855758700689211400) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 106507) (lf 1026940568519524363) (lf 104465953390654) (lf 106507)) (node (lf 35737416605737) (lf 126456722931776) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731860) (lf 1103492970386636836) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826975227967) (lf 738667310608580620) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013723795) (lf 8486457120597125791768) (lf 12013723795) (lf 12013723795)) (node (lf 864796144299262110) (lf 1026937271729553492) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 16845832262) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 1044926382948024340) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 15301640232) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347334) (lf 1130493675550572552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 747678911130927112) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 12348604442) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204363) (lf 1008908577555300359) (lf 104465954029630) (lf 1204363)) (node (lf 24741897609229) (lf 9150593969139103825978) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1130507970141470742) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 8560199052099731406856) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 15301927012) (lf 130854232637528) (lf 7527046280383705464964)) (node (lf 2523172) (lf 8486529204579442917448) (lf 2523172) (lf 2523172)) (node (lf 53332287332425) (lf 16443031622) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 882782498684698636) (lf 3318163) (lf 3318163))) (node (node (lf 116558434312324) (lf 900814488306286632) (lf 116558434312324) (lf 116558434312324)) (node (lf 9445602264933595545776) (lf 1026940568922259546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17181712592) (lf 1103509464806129726) (lf 17181712592) (lf 17181712592)) (node (lf 3359035) (lf 909808494495481876) (lf 3359035) (lf 3359035))) (node (node (lf 6510092321) (lf 864785694911365164) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425608) (lf 738665108095582216) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359083) (lf 91270471254048) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 105562445267008) (lf 114360350015558) (lf 9463472261)) (node (lf 97318390243469) (lf 8265042170506912530496) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 138003608223770) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161192) (lf 828743704692031500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433735) (lf 9329164394) (lf 8191291225207982391364) (lf 1433735)) (node (lf 34638576050203) (lf 119860458373196) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130507971483648042) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 882786895388688404) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 900825483422728232) (lf 48930482233353) (lf 48930482233353)) (node (lf 1017928978064244931) (lf 1035951066711900256) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731139018789) (lf 1130517869235929162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 792716003695263766) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 134701315620876) (lf 1663051) (lf 1663051)) (node (lf 109412288176132714901618730) (lf 74772696530952) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3449251) (lf 114361557975072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 13691314252) (lf 909828291207708714) (lf 1368199)) (node (lf 4228243499) (lf 116561118134336) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 16844898336) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 855760899175301132) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 8043555118842196099096) (lf 5436219409) (lf 5436219409)) (node (lf 4362592315) (lf 136353133035596) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 138000521019440) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 6272631656766815633428) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957989897410068490) (lf 981901273039798312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 15435907174) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 1130534363923857512) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342675) (lf 90164651393050) (lf 3342675) (lf 3342675))) (node (node (lf 1026915284114751620) (lf 8265006138411358617658) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1130485979774369812) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324271) (lf 91268592631816) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441023) (lf 765703207124287524) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 327691) (lf 8781505953182282924068) (lf 548883)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1103509461987557396) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 882780298453483528) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 14630469643) (lf 107764488273988) (lf 1155211)) (node (lf 11215908654132681342992) (lf 136352327729216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497220) (lf 134701180977188) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093884496544902529086) (lf 1044926382411153420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677893651) (lf 954846692342661144) (lf 1677893651) (lf 1677893651)) (node (lf 35738356162593) (lf 1035944470984310868) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 16443179096) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 792714904183635988) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 868392) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500754985) (lf 666607516339306504) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 127555697704986) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 12483387450) (lf 114361558679632) (lf 1597587)) (node (lf 59926403915789) (lf 1026922978078392378) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 16844587034) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 999873890375893000) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 1117018061242564708) (lf 7674728344649111994430) (lf 647185)) (node (lf 7986470935) (lf 13422641224) (lf 7986470935) (lf 7986470935)) (node (lf 48933972287513) (lf 134704134406224) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795))) (node (node (lf 10671562903) (lf 94565113888808) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620096901296) (lf 126458467762266) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 138001863196740) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 999880487445659668) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 8412634126500250615852) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 1103509461182251016) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093896) (lf 855758700152045576) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506539) (lf 12349390880) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 1116998270033264704) (lf 1071967773129556042) (lf 10000375941)) (node (lf 103915460010125) (lf 9150485886046581620800) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 137999715434528) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 7453151215494289850380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695919) (lf 1106046) (lf 999913472794427462) (lf 1695919)) (node (lf 1414197357163397146) (lf 1008918473831350348) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 104576584825608357357895706) (lf 138000118366250) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 1071938082556821524) (lf 3260687) (lf 3260687))) (node (node (lf 101715094462601) (lf 1026926274868150312) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042054213) (lf 1117015860944126048) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568224772871192612) (lf 1130534361910591562) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293511) (lf 8191210135125922136086) (lf 3293511) (lf 3293511))) (node (node (lf 3020202019) (lf 125355869110316) (lf 3020202019) (lf 3020202019)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 6493992579054663139336) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 1044939574134423584) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 1117004867103031372) (lf 936849889374634032) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 8412697187890150195264) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 134705744511008) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 76971719737356) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 7379535382582227583000) (lf 11879456905) (lf 11879456905)) (node (lf 4228341807) (lf 8412697198885266473044) (lf 4228341807) (lf 4228341807)) (node (lf 761933) (lf 1130517867491098672) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 738671707447132180) (lf 3522845) (lf 3522845))) (node (node (lf 1812111373) (lf 14227767336) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289221) (lf 1032298) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 630578716770140168) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490133) (lf 104464745218074) (lf 3490133) (lf 3490133))) (node (node (lf 127005338427555) (lf 105565599039546) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 1130493676355878932) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 7010528434717234380808) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 83572212170776) (lf 91270471532580) (lf 83572212170776) (lf 83572212170776))))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 855777398829334570) (lf 1138821)) (node (lf 102815948431523) (lf 8486484160886587736122) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 137998775877654) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 3020038157) (lf 119856096591962) (lf 122058139484230) (lf 3020038157)) (node (lf 864788446912544912) (lf 8265060189303468556360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 138000119152682) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 828759097855049740) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704458261) (lf 1008889887871205400) (lf 5704458261) (lf 5704458261)) (node (lf 106115691421881) (lf 136353669906516) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517664) (lf 138004682702958) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473717) (lf 1044936278552674324) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 1032232) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 1103486371437723656) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 675614713043927048) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539297) (lf 1044942872669356058) (lf 3539297) (lf 3539297)))) (node (node (node (lf 872488965) (lf 102263037575179) (lf 130854233096302) (lf 872488965)) (node (lf 103915728511147) (lf 12483117114) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978771065200842) (lf 138000520839194) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800679) (lf 8781695088973470040072) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 15436177510) (lf 909831584239665214) (lf 1187975)) (node (lf 136902151184537) (lf 8412670172889455689804) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769369) (lf 138003608813662) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 7010438369321756573716) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 864793387331960872) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 119855224012890) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1103509465208782916) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 82469277876246) (lf 3375425) (lf 3375425))) (node (node (lf 11476967587) (lf 8043735273822407524396) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 1103463281961631756) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030211084331) (lf 936823494652674056) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309935) (lf 127554489745440) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 109960491778120) (lf 122056931524696) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 112163071557696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 138000520839200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315284664) (lf 8559955859918876213260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731789) (lf 774702701744554008) (lf 8560226109981379395658) (lf 2214731789)) (node (lf 1126004373065261226) (lf 1026932872340865100) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 137453853434058) (lf 1130525563669954602) (lf 137453853434058) (lf 137453853434058)) (node (lf 3211543) (lf 101165002129428) (lf 3211543) (lf 3211543))) (node (node (lf 101165338640520) (lf 105561572507688) (lf 101165338640520) (lf 101165338640520)) (node (lf 117111478853827) (lf 1117015861346893920) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132933) (lf 1103509466014089296) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342667) (lf 12348293146) (lf 3342667) (lf 3342667))) (node (node (lf 2751766533) (lf 11543593004) (lf 2751766533) (lf 2751766533)) (node (lf 120410282221763) (lf 137998105100300) (lf 120410282221763) (lf 120410282221763)) (node (lf 13429720636300764741676) (lf 765703205245239304) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3416479) (lf 114354578571296) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370117) (lf 1008922874092453972) (lf 882802288686039088) (lf 110511187370117)) (node (lf 12819226795) (lf 1008911876761583680) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 1103475378200330276) (lf 1728659) (lf 1728659)) (node (lf 2056381) (lf 101164465258508) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 8412724220483030745172) (lf 8523341871) (lf 8523341871)) (node (lf 12913153249393756454942) (lf 1103509463866605616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293473) (lf 765703206050545684) (lf 3293473) (lf 3293473))) (node (node (lf 6241394701) (lf 14630469672) (lf 6241394701) (lf 6241394701)) (node (lf 7822338331541218279556) (lf 1130480481410842632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 6493884492663606050824) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227993) (lf 122056931524634) (lf 3227993) (lf 3227993))) (node (node (lf 126455515504774) (lf 8265042167208377647162) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162573) (lf 1103478675661520916) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040706222) (lf 7231916385199915925512) (lf 16040706222) (lf 16040706222)) (node (lf 981868290710913048) (lf 828755800930730020) (lf 981868290710913048) (lf 981868290710913048)))))) (node (node (node (node (node (lf 155653) (lf 102263909990440) (lf 792723700276658212) (lf 155653)) (node (lf 57727649128457) (lf 918836585679126586) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 1130507970007253012) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 101164197281800) (lf 974931) (lf 974931))) (node (node (lf 900803497552822404) (lf 1117009264881107028) (lf 882809992917844030) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 125357211287616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1103489671851704356) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 76971719786508) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299262110) (lf 1026937270387376212) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321423) (lf 134703329247300) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 91269397790740) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 15033172008) (lf 1302559) (lf 1302559)) (node (lf 12027628456416746422278) (lf 134699301470216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365787996326) (lf 666607513386516488) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440987) (lf 96761721258010) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 981886982408585274) (lf 96768163889200) (lf 1204359)) (node (lf 1417261) (lf 8486511182484352008250) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1044909887320539144) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1117015861950873696) (lf 1044949475108126800) (lf 112711552835717)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 16510501014) (lf 138001461329982) (lf 16510501014) (lf 16510501014)) (node (lf 3252619) (lf 101164465717260) (lf 3252619) (lf 3252619))) (node (node (lf 116558434312338) (lf 83571340296216) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115557171377) (lf 123159932829786) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101313232) (lf 1130517868430622782) (lf 15101313232) (lf 15101313232)) (node (lf 3424567) (lf 882786896731209748) (lf 3424567) (lf 3424567))) (node (node (lf 4362346527) (lf 8412580083304722071596) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852101) (lf 137997836664840) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608659657) (lf 7674521149379438624776) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539301) (lf 127550328864794) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 981890277923356683) (lf 107763280166980) (lf 4630618117)) (node (lf 130303739125925) (lf 1116994970625966138) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396576851988690042896) (lf 138002265882650) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 747678911399362572) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 1138794) (lf 7674755369545411149892) (lf 1433739)) (node (lf 136352328261784) (lf 8265123241897275113548) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900407449987383320) (lf 1103478677137915946) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178765) (lf 765693303332225044) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 102261695397928) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 138003608223814) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 101166211055638) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 137998104789004) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288176133265261609034) (lf 101164196823048) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 96762929217568) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 1026932874287022156) (lf 792726997603581994) (lf 581639)) (node (lf 3288719403) (lf 8412670166292385923136) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 138001460477984) (lf 5704933443) (lf 5704933443)) (node (lf 1007723) (lf 765688905285713932) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 83571339755544) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 126457528238156) (lf 12953559213) (lf 12953559213)) (node (lf 6241869901) (lf 1130507971886301232) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 81369766297620) (lf 3195163) (lf 3195163))) (node (node (lf 6107127827) (lf 1008918473160097832) (lf 6107127827) (lf 6107127827)) (node (lf 117111747322053) (lf 136354743648356) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 1130531064717836382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 5905842202) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565637) (lf 7527136375461634375738) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 1103509461450686476) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 91268592484360) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 1044949469739221024) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 126453166161960) (lf 101166076330020) (lf 155659)) (node (lf 58827831894059) (lf 8043735281518988918842) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1130517865612050452) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 7453340364479616499720) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 119853881704459) (lf 1071961177267748926) (lf 221195)) (node (lf 35737416572945) (lf 1035933475868033088) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544200348022960848916) (lf 1130514568150859812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975096895) (lf 792724803277946892) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161207443) (lf 954846691000483864) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 1035944469642133588) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 138002266783818) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 6494019607249497178132) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 1117018059967332392) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 134701315588104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498697) (lf 828743704423596040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 111063023042586) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 1008908580441292858) (lf 107764488912964) (lf 1335435)) (node (lf 59926403964965) (lf 1008908579568877626) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 936823495189987336) (lf 2040053) (lf 2040053))) (node (node (lf 918828891648401546) (lf 15301640203) (lf 1044957171689521246) (lf 918828891648401546)) (node (lf 2523156) (lf 125357748158536) (lf 2523156) (lf 2523156)) (node (lf 66526963769429) (lf 16845684806) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 76971720097804) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1008900880973791272) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151800) (lf 125358956118106) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1859683) (lf 1130531062570352702) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 936830092259754004) (lf 3391803) (lf 3391803))) (node (node (lf 35736342700049) (lf 7822320301741961707564) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166948361) (lf 134699301928968) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093924) (lf 91268592123912) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 90165859352608) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 11140792390) (lf 10000343173)) (node (lf 130304007577765) (lf 8412616123096857378880) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 138004279394330) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 7010429357724455305228) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 16644104312) (lf 1044942872669519940) (lf 1695879)) (node (lf 1414197357364863018) (lf 9150566957436944203852) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 50033349713947) (lf 1103489672254357546) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 81368558288916) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421438472) (lf 918839882200645672) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206660) (lf 138002265997386) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211591) (lf 936849887629803542) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 137999850504204) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 1044909887320227848) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 12348751904) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 13690830859) (lf 101166478983210) (lf 1122313)) (node (lf 7449468971) (lf 9150539929242110165056) (lf 7449468971) (lf 7449468971)) (node (lf 12470404363979179180050) (lf 138002265882656) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056379) (lf 882782497342177292) (lf 2056379) (lf 2056379))) (node (node (lf 9731940489) (lf 8264916047727113371672) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 13691240524) (lf 69823350956091) (lf 69823350956091)) (node (lf 794717) (lf 1103492971191943216) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 6493992585651732906004) (lf 3440925) (lf 3440925))) (node (node (lf 2214813717) (lf 1008922871206674472) (lf 2214813717) (lf 2214813717)) (node (lf 117111478853765) (lf 136354877866086) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391780423) (lf 5460866824533992112136) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375445) (lf 90165859352602) (lf 3375445) (lf 3375445))) (node (node (lf 125355399856260) (lf 8412580091001303466042) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 137998641610772) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438291535) (lf 1044926382142717960) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539327) (lf 792724804888559652) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 1138728) (lf 1044925280483475492) (lf 548899)) (node (lf 90068884532267570048622602) (lf 9150539925943575281722) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 1130531059751780372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 7453367386077380771848) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 14630871130) (lf 1044942878038360132) (lf 1400971)) (node (lf 11215908654132681310224) (lf 12885934144) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134154714497172) (lf 1130525563267301412) (lf 134154714497172) (lf 134154714497172)) (node (lf 14093884496544902398014) (lf 828755799320117260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172051) (lf 981868290106933272) (lf 172051) (lf 172051)) (node (lf 175926223028272) (lf 14227947604) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 12349038680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 855785094202769428) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 136347495776296) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 1130500272620437512) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 7674512142180183867400) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 104459510726682) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 1116994971498381370) (lf 12349390936) (lf 1597603)) (node (lf 11068262641749675245580) (lf 1035930175990972474) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 137999715434522) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 1044909887320686600) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 126453166194790) (lf 882809986475393086) (lf 647199)) (node (lf 20804714558) (lf 109959619362888) (lf 20804714558) (lf 20804714558)) (node (lf 66526426865689) (lf 138002669289552) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 747680011447877652) (lf 3547567) (lf 3547567))) (node (node (lf 711652314142883974) (lf 11543085096) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1597507) (lf 1035947769519194202) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 134703328460868) (lf 6913024067) (lf 6913024067)) (node (lf 3522875) (lf 1071938082557329428) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 918828889097732140) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 1130531058946473992) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 882780298318921736) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 11140644896) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 105561572507659) (lf 114360350081104) (lf 11074117765)) (node (lf 130303739076749) (lf 7822338327135587500096) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 16845684768) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 7674512144379207122956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842271574581133446) (lf 1138814) (lf 1044949469739221062) (lf 7600842271574581133446)) (node (lf 105015911276715) (lf 123158993305676) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 1130514568553513002) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 738671705165398036) (lf 3293455) (lf 3293455))) (node (node (lf 101715094446217) (lf 1035933474257109032) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 123153758896224) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568226422339960868) (lf 134704133767248) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342663) (lf 90162369658906) (lf 3342663) (lf 3342663))) (node (node (lf 6778298403) (lf 9150611975841031946284) (lf 6778298403) (lf 6778298403)) (node (lf 99739700883462732043010058) (lf 1130507969470382092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 7231862342004387381256) (lf 7315693645) (lf 7315693645)) (node (lf 3219847) (lf 107756837699616) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 112158642372619) (lf 101166881636400) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 119859653066816) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 138004682096672) (lf 14295916691) (lf 14295916691)) (node (lf 208915397443676) (lf 738667307118886924) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14026940553) (lf 7527109335172172431384) (lf 14026940553) (lf 14026940553)) (node (lf 4228341791) (lf 119860995244116) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 134701986283568) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 7453223277486374420500) (lf 3178785) (lf 3178785))) (node (node (lf 6241345557) (lf 1117009263874179112) (lf 6241345557) (lf 6241345557)) (node (lf 125907840311429) (lf 136347898544234) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 6051162634893771505672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 11140644890) (lf 3539285) (lf 3539285))) (node (node (lf 95668720124038) (lf 9150449853951027707962) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928551710733) (lf 134701315686420) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040902862) (lf 765686708141637640) (lf 16040902862) (lf 16040902862)) (node (lf 837753102903230488) (lf 91270471680036) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 909820594357878826) (lf 1204357)) (node (lf 6862972516324592599178) (lf 981886980462428218) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1103472078725873686) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 8560172030501967134728) (lf 2023603) (lf 2023603))) (node (node (lf 5167489029) (lf 123154631311456) (lf 127555697705030) (lf 5167489029)) (node (lf 105564995961004) (lf 112163608428616) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577716375) (lf 134701986922544) (lf 16577716375) (lf 16577716375)) (node (lf 141303889002688) (lf 792710504929165324) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 696341) (lf 125354526933016) (lf 696341) (lf 696341)) (node (lf 106115691421873) (lf 14228111444) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600452128) (lf 1130511271360757822) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506485) (lf 1071957876316946452) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 7084387488397454164012) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 1130507969201946632) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 747680010642571272) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391845) (lf 5906153498) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 102263910547514) (lf 104464745431102) (lf 1409359877)) (node (lf 97318390292621) (lf 1116994970223198266) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 16845832218) (lf 1712209) (lf 1712209)) (node (lf 1040503) (lf 5534689831825006821388) (lf 1040503) (lf 1040503))) (node (node (lf 1302673) (lf 1117019160754192486) (lf 936853182003937342) (lf 1302673)) (node (lf 12886417560) (lf 8486457149184428113996) (lf 12886417560) (lf 12886417560)) (node (lf 66526426767385) (lf 134705745018984) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 675621313871790100) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 900822184887795752) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1103512763743715396) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 999881586956779542) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 8265096202707324796972) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 666609718919331852) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564976683) (lf 74772696481800) (lf 59930564976683) (lf 59930564976683)) (node (lf 3482023) (lf 130853024677920) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 127554489745496) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 9150503900445091135552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 16443179040) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933496) (lf 8781316788803793485836) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473613) (lf 864774695634141208) (lf 8781650089261079969866) (lf 3288473613)) (node (lf 1126003273486450858) (lf 125358016593996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 137453652033738) (lf 1103509463463952426) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227927) (lf 855765297221861396) (lf 3227927) (lf 3227927))) (node (node (lf 101165338624136) (lf 109958276907048) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907571876035) (lf 126459138850916) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 1130534362313244752) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 104457765650458) (lf 3457357) (lf 3457357))) (node (node (lf 6778331173) (lf 1116987273641803820) (lf 6778331173) (lf 6778331173)) (node (lf 981897982156300482) (lf 1103492968776024076) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676941) (lf 792724803009511432) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 5906153504) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187435657) (lf 116557561544788) (lf 882802289893998640) (lf 110511187435657)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1130496975964553252) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 855760899175350284) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 837753102030815256) (lf 1543675923) (lf 1543675923)) (node (lf 8523341855) (lf 8486511196778003169364) (lf 8523341855) (lf 8523341855)) (node (lf 12913288357932668928030) (lf 1103512762401538096) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326241) (lf 792724803814817812) (lf 3326241) (lf 3326241))) (node (node (lf 1279072873855795220) (lf 1117012562409111592) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 8412634141899923931268) (lf 1103463281693196296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996386) (lf 7010393326728413020168) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3277145) (lf 127554489745434) (lf 3277145) (lf 3277145))) (node (node (lf 1035923583015338118) (lf 109963645616186) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 1130500273425743892) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407076245678) (lf 8781442887394336833544) (lf 131407076245678) (lf 131407076245678)) (node (lf 981868290979348504) (lf 765702101304426532) (lf 981868290979348504) (lf 981868290979348504)))))) (node (node (node (node (node (lf 286725) (lf 105562444922920) (lf 8781442902787499622436) (lf 286725)) (node (lf 1333122667527872548) (lf 112162668904506) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 112713566560397) (lf 1130511268542185492) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007699) (lf 1044936277747367944) (lf 1007699) (lf 1007699))) (node (node (lf 900803498022609030) (lf 116556688949259) (lf 104465953243198) (lf 900803498022609030)) (node (lf 1450033) (lf 9150611986836148224064) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 134701180829732) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941693) (lf 828752500785184780) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 8043735262827291246616) (lf 12013707411) (lf 12013707411)) (node (lf 105565935583406) (lf 125358553464916) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101321375) (lf 138001864130628) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 936839991890935828) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 123153758814248) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 137997836353544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 666607513789169672) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 96762929217562) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 981886979388424203) (lf 96768164036656) (lf 1335431)) (node (lf 26941055131685) (lf 1008908578226700346) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7674755336560062316552) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 123153758814219) (lf 1071971072872398928) (lf 774698310208405636)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (node (lf 16510599318) (lf 134703329099844) (lf 16510599318) (lf 16510599318)) (node (lf 3260675) (lf 1044936278015803404) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 136349643374616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197695665) (lf 9150593986731289870426) (lf 141300197695665) (lf 141300197695665)) (node (lf 17181712606) (lf 138001460691006) (lf 17181712606) (lf 17181712606)) (node (lf 3473719) (lf 936830091722801172) (lf 3473719) (lf 3473719))) (node (node (lf 4362346521) (lf 105564659515436) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874309) (lf 1103492968507588616) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 675614716802023432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 130849266401306) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 981890281211904064) (lf 107763280314436) (lf 2483200005)) (node (lf 103915460059277) (lf 7822320312737077985344) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 138002668584986) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 136348770959466) (lf 8560199085085080240196) (lf 1695883)) (node (lf 136352328261784) (lf 8412697194487219961932) (lf 136352328261784) (lf 136352328261784)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 101165002080276) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233365) (lf 12482723880) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235326147) (lf 9150612004428334268512) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264549) (lf 134705744511046) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195205) (lf 91269532155926) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 981879283881033772) (lf 12013887651) (lf 12013887651)) (node (lf 127556839309448) (lf 1103472078054785036) (lf 127556839309448) (lf 127556839309448)) (node (lf 109412288176133265261609002) (lf 74771488571400) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 1044931877552914464) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 1035940073541779532) (lf 792726998811541546) (lf 1122439)) (node (lf 4228259887) (lf 8486457142587358347328) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 138001863180320) (lf 5704933395) (lf 5704933395)) (node (lf 1007707) (lf 792710503452590092) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 7379472332187444281368) (lf 3288604689) (lf 3288604689)) (node (lf 105565801365676) (lf 13691076684) (lf 105565801365676) (lf 105565801365676)) (node (lf 761947) (lf 1103489672657010736) (lf 761947) (lf 761947)) (node (lf 3244315) (lf 1071938082556870676) (lf 3244315) (lf 3244315))) (node (node (lf 6107389979) (lf 13690830888) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 15301853284) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 1130534363252768862) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260753) (lf 765702099425329178) (lf 3260753) (lf 3260753))) (node (node (lf 94569074278532) (lf 7822284280641524072506) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 1103512759985618956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 909818393321357320) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 127550328864800) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 9329000488) (lf 999900283352629284) (lf 548875)) (node (lf 58827831861283) (lf 8265096210403906191418) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697860) (lf 134700107235348) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 7674701293364533772296) (lf 2056437) (lf 2056437))) (node (node (lf 352267) (lf 119856096428122) (lf 107764488126532) (lf 352267)) (node (lf 91880723694654925561987088) (lf 12885770304) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544200349672429617172) (lf 1103496268921569316) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69826438225983) (lf 101166210973708) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 945853788350218387) (lf 116558433779736) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015844126878) (lf 126458065109076) (lf 105015844126878) (lf 105015844126878)) (node (lf 1843297) (lf 134704134553680) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 765693306419363860) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 125352782102568) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 137999850471432) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 7010429355525432049672) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 114361557975066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 12482723847) (lf 12349390918) (lf 1597579)) (node (lf 59926403964941) (lf 125356808634426) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 1130525562327777302) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 8191291192222633558024) (lf 2007269) (lf 2007269))) (node (node (lf 918828891447050372) (lf 15301959780) (lf 1071984267011932264) (lf 918828891447050372)) (node (lf 20669825044) (lf 9150611991234194735176) (lf 20669825044) (lf 20669825044)) (node (lf 53332287332377) (lf 134703731753034) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 675621309711040532) (lf 3350935) (lf 3350935))) (node (node (lf 10256524826167014998022) (lf 1026915279751708712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1153027620231151792) (lf 9150612001129799385178) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 8191291198819703324692) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 109962706092076) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259970569) (lf 137997836812296) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 792708304429334536) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 1044925280483049504) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 127554489745478) (lf 11074084997)) (node (lf 103915728511117) (lf 900825485704495168) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 138004682096666) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307046488) (lf 7231790286609372577804) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1433759) (lf 16643981323) (lf 8560289157077627813956) (lf 1433759)) (node (lf 1414197357364863002) (lf 8412724216084984234060) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 104576584825608357357961290) (lf 1130511270018580522) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 936830091722440724) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 954868679756480552) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 1035951068054077536) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134568226422340206628) (lf 1130525565817438282) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227975) (lf 101165136805910) (lf 3227975) (lf 3227975))) (node (node (lf 2751766563) (lf 9150593961442522431532) (lf 2751766563) (lf 2751766563)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 747687707224080392) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 127555697704992) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926016521) (lf 13691347020) (lf 855777393594843178) (lf 40134926016521)) (node (lf 7449600047) (lf 954868682575216704) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 138002668584992) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 76970511777804) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 8412490000317058220056) (lf 11879456909) (lf 11879456909)) (node (lf 8523358271) (lf 1117004866230616140) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 1130514568956166192) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 828752501322055700) (lf 3473693) (lf 3473693))) (node (node (lf 2214813709) (lf 1026937269984591912) (lf 2214813709) (lf 2214813709)) (node (lf 125907571875973) (lf 15436071014) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012188368994) (lf 5534653800828964536328) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391829) (lf 93469628776474) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 8486367067296275890234) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 137998641659924) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291503) (lf 1071947979906990088) (lf 69826438291503) (lf 69826438291503)) (node (lf 83571943604235) (lf 101166211170340) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959400) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 954865384040333370) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027648652) (lf 1130534358286712852) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 7674728314962298044424) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 1117012563684425818) (lf 114361557975110) (lf 1663115)) (node (lf 106114751783085) (lf 1116998269160849472) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 1103509463061299236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018081) (lf 765688907164893196) (lf 17249018081) (lf 17249018081))) (node (node (lf 204821) (lf 8412724187497681911832) (lf 204821) (lf 204821)) (node (lf 175926223028256) (lf 1117009263874359380) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 134705745166440) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 936849887495585812) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 8456585256) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 134702523547656) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 666607517547266056) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490145) (lf 999903577189629978) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 102263037575175) (lf 122058140074078) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 126456320278586) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 16845684762) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 8560289124092278980616) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 936853181466984510) (lf 81605370723245044590002182)) (node (lf 170432221659158) (lf 136352864600136) (lf 170432221659158) (lf 170432221659158)) (node (lf 66526963769417) (lf 16443031640) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 6272568606372032331796) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 1116987273641295912) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 14630600794) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 138001863344196) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 855766396733440022) (lf 3277119) (lf 3277119))) (node (node (lf 6644129827) (lf 112161729380396) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 1103512759717183496) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084387) (lf 74771488522248) (lf 61030211084387) (lf 61030211084387)) (node (lf 3195245) (lf 114360350015520) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221601413) (lf 105562445430848) (lf 1044949473900167248) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 8043699256020504772672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322191048) (lf 138000118136864) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 666609716570521612) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187857) (lf 136348502573176) (lf 122052099637318) (lf 1187857)) (node (lf 9224227824150620029098) (lf 9150593979034708475980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 1130517867088445482) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 91269397479444) (lf 3326223) (lf 3326223))) (node (node (lf 84122707067016) (lf 105560230330408) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926090784102505085681668) (lf 136354475212896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425541) (lf 138002668650576) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 11140333594) (lf 3195211) (lf 3195211))) (node (node (lf 3020234789) (lf 1026915281496997932) (lf 3020234789) (lf 3020234789)) (node (lf 99740291179273090748661770) (lf 1130511268005314572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 738665111585325064) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 936856480001851424) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605864921497911300) (lf 981901276328181844) (lf 999900284157935664) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 134701315817508) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 91268860608524) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 7822257240352062128152) (lf 14027202705) (lf 14027202705)) (node (lf 8523341883) (lf 9150566961834990714964) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 138000521166896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 7674584206371291693076) (lf 3244321) (lf 3244321))) (node (node (lf 2214764557) (lf 116556688949288) (lf 2214764557) (lf 2214764557)) (node (lf 125908377182341) (lf 16644030584) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288167) (lf 747674513084350472) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178841) (lf 111061815083034) (lf 3178841) (lf 3178841))) (node (node (lf 1035923583015338118) (lf 864793391492759610) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 137999850569748) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040902830) (lf 765686709349597192) (lf 16040902830) (lf 16040902830)) (node (lf 954846692946640920) (lf 1044926384021766180) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 999892586905452586) (lf 1335429)) (node (lf 783720904639398026) (lf 119859250413626) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130493676490096662) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 936823494653034504) (lf 2056419) (lf 2056419))) (node (node (lf 5167751181) (lf 15033491552) (lf 130854232637510) (lf 5167751181)) (node (lf 97318457409680) (lf 9150503904843137646664) (lf 97318457409680) (lf 97318457409680)) (node (lf 16510599378) (lf 138000521805872) (lf 16510599378) (lf 16510599378)) (node (lf 3187075) (lf 792710506137124876) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 9150611964845915668504) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691389105) (lf 1117009264277127252) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944727638820388896) (lf 134702925660222) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522869) (lf 855765298966937620) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 8043618180232095678508) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 1103489669972656136) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 828744803935240200) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424613) (lf 127550328717338) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 900825487650652224) (lf 999903582021730366) (lf 2483101701)) (node (lf 130304007577771) (lf 102263037968442) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 138001460477978) (lf 53331750412361) (lf 53331750412361)) (node (lf 974951) (lf 666609712409772044) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 126452897923174) (lf 936856480001867844) (lf 1433745)) (node (lf 16644571321) (lf 954875278302806092) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987481672) (lf 138004279902312) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260681) (lf 81366008152084) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 954865381221548072) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570617411) (lf 14630764634) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 138002265882694) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 101165136347158) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 1130484879725854732) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076801099) (lf 1044909887320178696) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359091) (lf 101166478606368) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 13422911560) (lf 130853024677976) (lf 1105927)) (node (lf 8707709974640019669132) (lf 918839885556187200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 12349038624) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410180968632) (lf 675616915825278988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5435957261) (lf 1008889885857480728) (lf 999913472794493008) (lf 5435957261)) (node (lf 1126004372998078634) (lf 9150611993433217990732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331868874) (lf 1130531061228175402) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277079) (lf 882786895388737556) (lf 3277079) (lf 3277079))) (node (node (lf 3959676955) (lf 13422362664) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289283) (lf 15301689444) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229124) (lf 134705744511064) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490125) (lf 107756703186970) (lf 3490125) (lf 3490125))) (node (node (lf 6778363941) (lf 136350985551916) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 1130514566540247052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 101166210940936) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 127550328717344) (lf 3473789) (lf 3473789)))) (node (node (node (lf 684626317392527492) (lf 14228185172) (lf 909823887658270768) (lf 684626317392527492)) (node (lf 12819226791) (lf 9150593972437638709312) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 882782497342226444) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 7822284261949826400280) (lf 1812111379) (lf 1812111379)) (node (lf 96114251527134608856825886) (lf 123159530176596) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357382577569822) (lf 1130534360165761072) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227941) (lf 101166211039252) (lf 3227941) (lf 3227941))) (node (node (lf 1279072873855795212) (lf 119855223881768) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8412670170696942895236) (lf 1130484879457419272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 630578719320277000) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 792726996127137818) (lf 3342681) (lf 3342681))) (node (node (lf 26940786647049) (lf 900822188511789114) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 134702523645972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407076245678) (lf 882806691161735176) (lf 131407076245678) (lf 131407076245678)) (node (lf 10201653272) (lf 765702102512386084) (lf 10201653272) (lf 10201653272)))))) (node (node (node (node (node (lf 548869) (lf 116557292929064) (lf 101166076182564) (lf 548869)) (node (lf 1400875) (lf 9150503897146556252218) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 137998641971220) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 7231979435594699227144) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 116557561708628) (lf 909831590682116158) (lf 1138699)) (node (lf 35737416622121) (lf 1026926276613275712) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200349672429731908) (lf 137999715713060) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153058959936815292) (lf 738667309400621068) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14161191059) (lf 8412670144302153367576) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583390) (lf 9150611997831264501844) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967070927) (lf 16443179078) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 91269397938196) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 1035953265466703912) (lf 2214846487) (lf 2214846487)) (node (lf 12027736542807803314182) (lf 1103472077786349576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 6051198663690790535176) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 104465953177626) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 981886982677020730) (lf 1044931881714122800) (lf 1597575)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 909801897425715208) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 1035953267681312868) (lf 127555697705048) (lf 918813498284261508)) (node (lf 102266595197074) (lf 1008916276150272072) (lf 102266595197074) (lf 102266595197074)) (node (lf 135254830104726) (lf 138001863983172) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293443) (lf 855760900920426508) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 864785690750451752) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118384) (lf 1008926171754922074) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 1130525565012131902) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522871) (lf 81369766608916) (lf 3522871) (lf 3522871))) (node (node (lf 6509830169) (lf 9150449846254446313516) (lf 6509830169) (lf 6509830169)) (node (lf 44535120437257) (lf 1130514566271811592) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 74768938385416) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309929) (lf 1071984262045827098) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 1035933476740448320) (lf 111061815083078) (lf 4630814725)) (node (lf 103915728511141) (lf 8043681241621995257920) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 16845045786) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264484952) (lf 6493920523659648335884) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302663) (lf 9060728938) (lf 936856480538820676) (lf 1302663)) (node (lf 1531963) (lf 981896876067078220) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 138001058709546) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244301) (lf 855765297221812244) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 102263037575208) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 1026943868799320160) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 138004682096710) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227973) (lf 828755799991205910) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 127557309112456) (lf 1130493675819008012) (lf 127557309112456) (lf 127557309112456)) (node (lf 109412288167125515646877738) (lf 936823494652723208) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424633) (lf 104465953177632) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 112159515033676) (lf 855785095679164458) (lf 1237127)) (node (lf 7449485359) (lf 954868681233039424) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 16442245152) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 101164465209356) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 7822194189957278826520) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1117004865827848268) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 134701986136112) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 747687708029386772) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 1117004865827602472) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342661) (lf 1117018060370149476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1103512766159634536) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 792723697592205338) (lf 3342673) (lf 3342673))) (node (node (lf 125355869642914) (lf 8043645209526441345082) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 1130534357749841932) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 936839991085629448) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 130849266401312) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 1105960) (lf 855774095059959844) (lf 286739)) (node (lf 90067113590792198824411146) (lf 8412670162993851039802) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1130525562193559572) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 855758701897170952) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 14630838362) (lf 936856486981271620) (lf 614411)) (node (lf 11215841098488869093392) (lf 105561572851776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 1130517866685792292) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 91268861067276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 9150539907251877609496) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 9150621005030519259220) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 138002669437008) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 828759098391920660) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1130496974085505032) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 7231790284410349322248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 12348751898) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 12482723851) (lf 111063023796298) (lf 1335443)) (node (lf 26941055082509) (lf 9150611983537613340730) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1103509462121775126) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 8560226073697495678984) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 1117018060974129252) (lf 882809985267433534) (lf 385041)) (node (lf 20669825044) (lf 126457259802696) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865737) (lf 138002266636362) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 675621310113693716) (lf 3449251) (lf 3449251))) (node (node (lf 10268893331) (lf 1035922479140667432) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 1035947768177016922) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 134703328313412) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8560226080294565445652) (lf 3473723) (lf 3473723))) (node (node (lf 87046201075363972919787536) (lf 7822338316140471222316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333810761) (lf 1130525561388253192) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117020816129425608) (lf 101164196773896) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 96768163708960) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 1044946175365283914) (lf 13221568645)) (node (lf 130304007577741) (lf 109964048269376) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724066449) (lf 134701180551200) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956299961) (lf 666609715362562060) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695903) (lf 16644137080) (lf 114355115524166) (lf 1695903)) (node (lf 11585104751532957843482) (lf 8486511192379956658252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961242) (lf 134701583482922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 81369766248468) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 1008911876090232872) (lf 101715094462613) (lf 101715094462613)) (node (lf 55530505183301) (lf 15033253984) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 1103509465611436106) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260743) (lf 855766398478565398) (lf 3260743) (lf 3260743))) (node (node (lf 55528088969251) (lf 1026915280154820652) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979639883) (lf 1103478675124649996) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 6272631650169745866760) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 104459510726688) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926082057) (lf 1117004866834595916) (lf 8781505956480817807402) (lf 40134926082057)) (node (lf 11879702699) (lf 8265123235300205346880) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 138003608223776) (lf 14698586323) (lf 14698586323)) (node (lf 1007709) (lf 936825693675929612) (lf 1007709) (lf 1007709))) (node (node (lf 14026940557) (lf 9150359763266782461976) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956063) (lf 8265123246295321624660) (lf 69823350956063) (lf 69823350956063)) (node (lf 761941) (lf 1103496269726875696) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077))) (node (node (lf 6241394715) (lf 116555346772008) (lf 6241394715) (lf 6241394715)) (node (lf 125908377247941) (lf 16643981418) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238713586335814) (lf 630578716367486984) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3424597) (lf 12349390874) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642884) (lf 864793390150582330) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921869) (lf 1103472078591655956) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 6494019600652427411464) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 136348770959367) (lf 855775199671861284) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1106053) (lf 9329164328) (lf 101166479622186) (lf 1106053)) (node (lf 102816082665643) (lf 8265123232001670463546) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 137998775828502) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 882780299661443080) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 119855223881739) (lf 12348751942) (lf 1155085)) (node (lf 106114751766673) (lf 8043699260418551283784) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714382484) (lf 1044925281758674980) (lf 134154714382484) (lf 134154714382484)) (node (lf 17249018049) (lf 765688908372852748) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704458261) (lf 123155503644696) (lf 5704458261) (lf 5704458261)) (node (lf 175926222913568) (lf 116556689129556) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517712) (lf 134706147819630) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 101165002588180) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 16643981352) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 138001058430984) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738601) (lf 675614712641273864) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 936856480001851418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 102263642112058) (lf 127555698212968) (lf 1089541)) (node (lf 97318390292645) (lf 1035930177333149754) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 138000118136858) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 8781650052977196253192) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 15435874315) (lf 104459510792254) (lf 1187979)) (node (lf 20804714518) (lf 13422805064) (lf 20804714518) (lf 20804714518)) (node (lf 53332287234073) (lf 16845684824) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 828744804740546580) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 94566456066088) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 1117012562409242714) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1130525565414785092) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 82468069916694) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 1130534357481406472) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030211084363) (lf 909801896485797896) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 11140792352) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1035937874518523976) (lf 1071971071664439376) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 8412634137495366893632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 134701985955872) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360888) (lf 8191020978444014092300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 136348771008632) (lf 127550328864838) (lf 1140957193)) (node (lf 1126004373065261234) (lf 1008918475173527628) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453853434066) (lf 138000118513706) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162391) (lf 765693303332274196) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640532) (lf 12885426216) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681079912863791333380) (lf 15033417824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 1130525566220091472) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 93461307195418) (lf 3244363) (lf 3244363))) (node (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 134699570216972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 8781388844198808289288) (lf 7315497005) (lf 7315497005)) (node (lf 3391869) (lf 107758045659168) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605869320014209030) (lf 1008922873824018516) (lf 1071957878195994672) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 981890280339488832) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 137999850700836) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 765688905285763084) (lf 2056429) (lf 2056429))) (node (node (lf 936845489248239752) (lf 837753100688637976) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823216705583) (lf 981901275455766612) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701855) (lf 1130525564072607792) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 738671708655091732) (lf 3277089) (lf 3277089))) (node (node (lf 6241394709) (lf 119853881704488) (lf 6241394709) (lf 6241394709)) (node (lf 8412670172896167502018) (lf 1103458883646619656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 6272523563778688778248) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211609) (lf 11140792346) (lf 3211609) (lf 3211609))) (node (node (lf 126455045701766) (lf 8043681238323460374586) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1130496974890811412) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 7010555456314998652936) (lf 131407076245678) (lf 131407076245678)) (node (lf 954846693215076376) (lf 1071947981786038308) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 1597573) (lf 864793387331960839) (lf 101166882275376) (lf 1597573)) (node (lf 837765199746654346) (lf 981886981804605498) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 137999850586134) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 74772696842248) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 15033171979) (lf 1071967774337515594) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 116561655005256) (lf 105564995960976) (lf 105564995960976)) (node (lf 14899888278) (lf 16443179174) (lf 14899888278) (lf 14899888278)) (node (lf 3195139) (lf 855785093665898508) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 1035911485635477528) (lf 117108257235077) (lf 117108257235077)) (node (lf 141300197744825) (lf 8412724223781565628506) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 138001460543550) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 882786895523250196) (lf 3359031) (lf 3359031))) (node (node (lf 122058542669974) (lf 102266124582956) (lf 122058542669974) (lf 122058542669974)) (node (lf 48933166964745) (lf 1130511267736879112) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757367775272) (lf 7010438362724686807048) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457381) (lf 111056580591642) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 954868679756480519) (lf 1044939578295517246) (lf 4630585349)) (node (lf 103915460059301) (lf 136351925076026) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 138001863180314) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 666609712812425228) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 868359) (lf 107758045675588) (lf 1695889)) (node (lf 136352328261784) (lf 116561923440716) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 134706147672174) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293449) (lf 738671705165348884) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 981886979388424232) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644359235) (lf 1117012562812010586) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 138002668585030) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 82469277925398) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 954857686116761644) (lf 11476983971) (lf 11476983971)) (node (lf 127557309112516) (lf 1130485979237498892) (lf 127557309112516) (lf 127557309112516)) (node (lf 61030076604459) (lf 1071931485487054856) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 93464394285088) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 1117002667811340360) (lf 1071984265803972712) (lf 73735)) (node (lf 8707709976289488437388) (lf 8043735284817523802176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 16845832224) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 738667307118837772) (lf 2056315) (lf 2056315))) (node (node (lf 2214731785) (lf 1026904284635398168) (lf 1044949469739286608) (lf 2214731785)) (node (lf 12953559227) (lf 1026932873683042380) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 1130534359763107882) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 81368558338068) (lf 3326231) (lf 3326231))) (node (node (lf 6107160603) (lf 954875276826345512) (lf 6107160603) (lf 6107160603)) (node (lf 125907840311491) (lf 1117018059967381604) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 134706147213400) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178833) (lf 4697882650) (lf 3178833) (lf 3178833))) (node (node (lf 88255274378863047984037892) (lf 11543756844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 1130517865075179532) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 855775197792813064) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 111056580591648) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7379382255801213173892) (lf 14227767307) (lf 1044931877553242160) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 1008911878103760960) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 134702523777060) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105533) (lf 76970511826956) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 864774699795087384) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 9150593983432754987092) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321435) (lf 134702926594110) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 855775198598119444) (lf 3457321) (lf 3457321))) (node (node (lf 1279072873453092876) (lf 1026943867054456872) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670172895966150788) (lf 1130485978969063432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166999206) (lf 630578720528236552) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359067) (lf 101166478606362) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128485) (lf 8265060181606887161914) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114897932) (lf 101165002874900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007735) (lf 101164197134344) (lf 1007735) (lf 1007735)) (node (lf 1116976279532273688) (lf 828759099465662500) (lf 1116976279532273688) (lf 1116976279532273688)))))))
set_option maxRecDepth 524288 in
private def p31474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4692916d22d245e2ef40b58bc0a45f05d40b68beaa45b2fb46188171178548ae140919ca453019c0cc8132a44f033c2fc5225882e17e2911cc55030a30da910c211243f02d48e187028e031f44380521b8f9e19228d5d21b23562f3290ec0eb00f9486e117822718f548660b58bf6a4271bd435dc7c10d751a8e0f786a300ce066461a8c53243204cc0a79212a43330d46298103242705ac5fa46a383de48649098c1f0d46061c6295219811630d2909c0e518a51a8e0f78c1f00c2467c90a8267016a1b3c35186db18a6484c09f8cb6a427484c90bc061025948562148caaa42703fc61a5211855245a4166520f8fca1ca28f1c0e101b6478c8d98b78a41b033c186520b8cd202541f08bd9080634fa904c2a9240f45ec32452058e061c3414751ab844a2f1a362c7d30d8943fe8d5828e8d6b182433990ff0f791a4e35a8692a4071ad48be520181de46da8ffc7d30e0547f636587d10d8547ee0488049014946ce21691b2a3f310942148d3c8d5b1d4c05a86ad0da9479e36780b48d3b02d436586cf0d3a1a8c35b874d23ce01d28fbc33523eb02d41c286cf23e71f043a651b580c632aa8d9c0910cd246ca8d6c42919d1322e2df833b09920f5a0f7d19f236a07ba611c99104122512604c04d22451c363e9870c8d43025421680d283df472c0f7827d00d219ac334830523320c340f9830f0182033c0c1819d003a00cc0d881b707ca308c3508c59187227160b68bd08d4301848f291f1138a1a841128227178d27161338061191631ac6218d4d235a039421589c5237e04dc60451f1979a30dc8f7c16d18a9308e0cc80c103de308c61051b584fa01a48c991b4a3db19e433a866b06620c128f5c7c10db547a65498a8d0bca2a22388c0b50da60a44354c6a90e21479e0038384a3cb022c0468c36a3c703a40708ba8a3c306dc8efc05303c91b5e3e886d6a37f01848df51dd80c200f406f813d235301c405a91a90d6d46d68ee8c2d84fa30ae03481f2938b07f411286a11a1646d45d346a184d6023433484250b7e271410887030d421b3405a80e5186213246374c23806619a4067819d03320f946118c1d182e30ac61682250b7e13244e251dd803a19e433b827d0122477412b9199014946b6135808d19da322c6358d4d044a039421591aca3bb19ac0df8220a3b7159c1c551d98cd60c7418251d7809201f48eac1510945474e13e830ca3a3168c0f551cf80ca01f28e5c6790cee19ac12d825f012609e48e551cd84be472e0dc8220a3931f443a451c7816a1b3c8e2c6a30e9a0e0a8e1c7d30d9947068d486f2a34f469c0b6809117cd46fe07f91bd816a1b3c8ddc6a30db604b28dcc66b061946de02980a4a36b054c03e41ef8cd6024c0f751b388060f828d8c19d094d46be3f387ab8fb21eaa0f7c279043d079e0f3801d03dd46b614691ab816a1c2c8d4c7d10d95469e0b5816d182a2f9c8d2c0510149468e2138d46a34319ac06380c90619467e8ce827d19814676335830d033a466e0cc84a58c3e12928ccc66b232f02ec05e830ca32b01a413e9193836e07ca041c06501054646034827d036e07d28c7c6770c3a1834026804f0ac5463600f803303c9462e027910ea3131a4435ac7e30d6a1f563ea8672a1e318cc87843078c3e18542514305860e033418247278c5e0d8c24846b38d661c9a8b4d1690e51461e3178658a30b07040e18628a30718ac2d28654a3031224358c7710c961ac43e6517f82ca05ea8bec6330e2d45ee3e287158fb21c523c8c6730a361e443eb5179837a00d28bbc63b0d2545d60d683148e731ad439c8314a2e70c5415a91718e721c7e3f2871ea2df1db43c8c7d90f2145b60d483148e2f198434946af8e2e0c54357873ca2d71f8c8b4c7e50e25459e15591358ce644d438b51658dd61dbe3e4876e8eff1dfc3f286e6a2c71e143cb8730a2c31f943bf515f8d5e1c8c15a515d8dd6456e3e48716a2b300bc0188540a2af071c13d821c8f2709dc10e45178a2e11763e387c90f25115622a80bf08b945563168490a2a718ec17682b2a2a3006c0188378a29f06ec0dc9142a29b0b5c8a18093037209e410e514b80ca03c403e5149820a04828a3c103024145164af8ac10b2e2ae232ec6950cb90b6e33582e105b5450e33582daa28302ec05f850a8cb7190432d513f85c61a1a89ec74f22771edc36e51398aa644de339879d226b1f243ed41bd837606f431451338c821952898d1310bbe154429789d8a263177c4e8512f93ba44b61708a3ea25710dc06951298d2e1972893c63f0cb5449627a851a8f131f443c449a7934e0b844f9512380ca0ef404051218c56197288fc42f08b544763358a3ca23701940788080a23301941dd8080a22f1f443af44a58c2a128224fc4a50c32127a88ac51f0d0d444e217845b0176142a888cba709922eba885c0950682442a887c06501e60ee4040510d80ca03cc1dc807ea217100421683dca21319cc18987d70fb21cea883c7db0d5e1c5c15451058c6e12e4325510389c619941e685cf22031334339877f21ff1f943ea50fd8c92153487dc7c50f371f643cd50f98c3e184487bc5df0d0d43d626f84cea1e7112c22980d2a1e3192434890ef8f8643b63f287e2a1d7188c30c85810af609fc0f950e98c6e192a239c47108e600d2873c5d11321439633382e90595438e0df827703f5) (ReplayFast.packedGroup 6 0x445a5fdc6bb0ec50f4613482c90022004c0b483d104291c463888c390d46499c33c867718b205ac0b68bfb17a2464c12b91a48e23033c06685f90e212a3e10183a10d3b017c34e47118e221a8c0f78c63151e1a8c93381ef25421c448f2818300be19e433a866b18e64a6c05a86cf1862315419687c1059227d44f7874d0b7e4912547c71118e6017c351871103de499c9508c6323ca060c06780c10cd22a3c62a85bf253602d436787c10e9a491488e8c4307ca31045f5c33306822fac1c15245a536033c060805f0cd2179463583e518d20ccc1a08385072a319288ec2c90e221a8c93386790cee19ac8c98c5104ae08944d042b185621ad2611c6a324ce33248f280cf0182017c334803d0366005410883330b7e4472388c6750cf21a8c06780cd0bf207bc19692670cd61c446118a9313e22a3410482f51991308e933866b06220a246118cc88e231a8c93380cf019a17e40f792a10cea19e4196818300be1c44188924502da30f2388d1e50cd61c4454989f1151a179c93d8d2ca48b033c1888d2d2546107c212842924894a8e18886a324ce47940c1805f21fe07f495151f9a3f2351c2108d509853349c0cd8c28a5571b2c05a52a986220b244cd52a3a3263202950d28b04ca3322351c0cf019a17e43514c1f8592144c4f446a3983e0664351929f998209b465146a399821a8c65c8c1f033219e43348675253e0cb49508c352546314c6518caf193a1a3418884c914ed4a9e111828ea5434a8461a529f986a10ac94f8c1f0332060c02f808b016a1b443db878b25424a8c9548c63254e31aa954c42b253e060c02f808b016a4a8495186d10f6e1e2c60f8199019a4aac34692a90992334c939816d17b94aae0668cc924e605b45e952a9830613f2953c68d099213f2951c0cf019a0304334866b07ca00cc1108c98a5434a7c60f819925424a8c8d992a598a605b45e552a398a61a8c60f86750a4e030433480cf033210ac0c1805f011602d436887b70e6a4a841f083e70d961f443af866b25461a3416482fd035228aa951cd231a3e144c1cd8440a543328c334866b0d1a0b2450f84c9195d4a76334866b253a318a94fcc1f03321a8c06686690cd6037c07080d701c630c46318c6f18e631645e18c6d24e646cc62a929d98d60b242df84c91435307e25286a38d46066c60f529b885231a294bc5bf19911efe3ec87bf0c114a4e111820e8d471a8c62951ed8cd219ac17482ed143d46ee334866b14ee0bd44f346a3a3761a8c8ec8ca08d4746ec06780cd193a47b42fc86a2a51f088c8d251bba51e04f406f8183019a017c61a8ca3011603fc9498bcb02d62fd48d28223252e326413482c9253646dc63b81b32376083a94dcc351946326413482230116060c02f8c9d2532330490a8710a533033c06685f8a52f088c02f92730482327463b826503fa00f41468071252b1aec387529382da30d2948c409014d4a3e187866b060a328c17482ed186a02ec06086750cd605ac0b681a917ea2f2c5158051014e32dc2948409089a329c1d589fca51b159c2fe528b84d2098c671528984da337a8edc311052507ee8ed81faa32703340639192a50f159c0fa52858a261112941c0cf019a15cc2fe51a38856468a8e0c0b5238206ba940c0bb019a0a7a93fc42301691b968f586e4a4fb2a3c4f751c3802a02d48e1869e8e0f1e34383527b989a0b2466f47478f821d1a93cc1b904b549de0819228a4eb1cdc3a95273812219ac11d821ea4e309d42fc51fda3fa02d2937c053048206e40f2526d8fa649ae36680b4a22f02d422291170d9549a666282c919c5499e0498c16a45f015c9174bf1807200ec5f88bbd236e2fea932c6bb0d8d498e164820ea4ab01a492a5261811a083a92fc2eb062549761378220982f19ac60b525b8fce1cae3ec872aa4b347ac37a46c98e6e1b22924c271053d46de04880ed049246da915c7c70e79305e0df82770441242e08a811b12152fae1ca8c3e918f231c925922b05ea2fac306861f182d1a9e38380150f1a1a9a90dc27103e5311e3248c3b8ce61f143ec87d68dff1c643dd86fe982f124c08d8b169247185430f849c918f48ac547924905ce19e433a832d24560b9c54792491246311c5c09259182e043c92588c718760ae490d48c785ea231a90dd24b2456264417a82b116e630d415592550e3a30cc3a082012435311e33c867502a60caa491d24b24562a3c92482e70cf219d492d8c171246311c5c08065009601f4078832c988f0504623492385ea248a92dd22b00ce040c09980cd019e066c624925b24ba17e4626525d98621a345a98511188d496e33a8524a4b319e433a814f0655495e13a923ea303118425984e123014956138919288bb117428c522b987a30ec8ec922b1871494e3198648a37746ec38252518a52142a927c6a319391e063ec8780a49b1f2439191528e7318dc15947298e721ca23e3c7c90f8d1b4e36980b48edb1f643b6511d87ca3482547c30f151e0bb488e52498cd64922925c66b147149264f78a8f85d20bd454752478ace17ca922d20b1a41441e8838672a4870bd41665241850248fe21885f88fc71f943f1917ca47b30dc2df8c42a22344445c0523b886e17e291cd22b050a47b291bc43101a548d63358199061948ce07591faa4630a042fc522b850a48ac351522f836e07928d2c0bb0182)) (q (ReplayFast.packedGroup 6 0x301e20c805f0676301a607c05f180f0e6c1c24c05800a46e2601c0b50d9e1f043a6838517ef159c2fa4bd181c2035c5e840af815e02d25f8c75f08852f765ee825b17db089c9544be980be0e6c1c44bd980220e0a5eac02701a52f06140830c8e2310d42fc46dd8cd6024c13d8221006619a421a83e48d4f09842fc46a388620f2e13d85f88493334c0498c17195d02be36786bb00e9001606680cf000a035c07180af178231148d985f9255d058e5f091b31aad02be00280e101be316405791d918bd02be00280df01ae2f0c0718c6d236631ac351926718aa4a6463985bf0cd219ac63180af05920cdc50d8c650796102450140af800a037c06b8bc301c631b48d98c6b0d46499c62a929918e616fc0708c59015e4794631929d059231bc0cd8c1901fe058c62881b70492477a0b1c05f007a06cc3538214800b00140b18c4085fb0b240b44163a5320014067816303e7351c63491f9083e05b4905416383e61a8c0028163033a1b74388926723ca060c02f80b50d9a1f4c38182fc978f476466342fd9a3e0b2417e4bbf98e634b48d382c9044605a4007820e8e6b1b5405a46dd8dba09a468f46dda4ce334236dd28917d90bf6634816b02da301c5ec91b7234a47c464341f38d46499c0028cd082c7058c388819f23b200146844163800a058c06780cd0bf2468c6a141638d46499c0028cd10332347c13491e50306017c05a86d10f6e1cd494c8d431a3e09a41648d470d1a0bf463486750cd606a42928a2a800b1a8c93391e50306017c94c9245000a313461b81f304d602d2002c00525321a8c93386690cd62f1c0b18a1b0db606746648d2d17aa16fc69046db97d212920b1cbe9248a4a640b18bbf033a1b7436d4bed999209ac69646dd8d46499c0c180cf0182017c334819f233e09ac62a8c2119b213248c98cd30dba0f943db833306821d3c1c1839519992fa6002924525321a8c93391e50306017c095819918523324696826b016a1b343e9875517aa322c6904bd58d46499c8f292450306017c00292991a5a332413580b5019e033406380c10cd20f9494383411a352f1e0b08bbf033a466c5df46db977e066438886a323b2491493391e50306017c05a86cf0f821b6c62f9193184d2efe002924525321c44351926723ca060c02f8cc91a5a318c135816b02da02d46018bd30d9a46dc8d287d31902088c34f8703184513f634684fc800b1a8c94c926723ca49140c1805f251202d400281f3a48a4a6435180cf019a031c0608669255e0f949438341187d073e111829c825b0f9c1f040058d46499c8f292450306017c94c9289016a1b343e987030dc602ec06680c701820014096922d039e0b2495a8169001e03f41078c050446015405241cfa4323152096c005039e1a8c93391e5248a060c02f9299251202d436687d30e061b8c05d80c1025a0b240f98169181e00440078bd5041e088c05292b307362f7a096c1cf0d46499c8f292450306017c94c9289016a1b2c3e8875f0d6e1c4405d80c119aa31541cd816d179a46dc02880a718f60f9c01e8441034e01ca002c6a324ce4794922818300be4a6494480b50d9a1f4c3818711050a05940f98c0f025a001401e8bf118f62f1c947820e825b073c351926723ca49140c1805f25324a2405a86cb0fa21adc33a812d0a4e066c5df8be918da30645f6839b027201ca5f4c1630d46499c8f292450306017c94c9289016a1b3c3e086db17d12efe0e78675025a149c0cd86a324ce479494c9289248a060c02f80b50d9a1f4c38181650d9e1f040f98c0f02c61b6c5df412d8d46499c8f29299251249140c1805f016a1b343e9870302ca1b3c3e081f3181e058c36d8bf703362efc5f48c1917da04e40964be982d6464c5f44bbf8d46499c8f28183177e464c5e18c55252231425dfcc21177e3074948d1a523e306cc949519380be04f40964c0f82da315462881b30452083a5fbd299248a1a8c93391e50306017c94480b5039e05940b186cd0fa61c0c34f82e7019e031c060860d0cd219dc30f819f17ee05ac0b68c0f02062f548c98c1509220d741f28035082206c48d2801504460cec1078cd2982b040c0934c0f8cd6302c60a8c0f0a261a345155193819e02ec060866907c2029c5ee84c917c12f56351926725324a2492291e503060334063805900a24ad45ea4bf78d46499c94c928905ce49148f28183019e033406380c10cd231cc62a8c6f256a4a74632834107c907ce8c986a2839f1a8c93391e5248a060c02f9299251202d495192af03e6334c62a91f106761b343e987550d3e1b2c3e887430d6e491438886a324ce479405d80c100be05ac8db8bf718f6014401e9291014e33341f3839507a60d5c03a8163039e00520f9d29925464abc351926723ca49140c1805f251202d436687d30e060b240f9820f04464ae20f9c6a3019a031c0d881f2a5731c4495bc0bb019a0a72959c6a324ce4794922818300be4a6494480b50d9e1f043a680cd018e4aca95ac05f016a1b3c3e0874d072a0cd4959c3852563159c0fc52af8d46499c956c8c7247a31321ebc5bf07ad4a4605d80c1252147c6351926723e14a261349288a547033c060866907ca00cc95152878d9e1f043a683330066017c1ca928707094a8e351929b819a031c0f95245a53210a420d91f9189a2f9e6ad91b317ce05b4639511d8a26) (ReplayFast.packedGroup 6 0x4c49184370426347c1f6871183de32aa2b5c98f132217944cc43ed800a0344335801318f6084e0098923086e10bc1098d2307da07bc65943ed800a03443358013124610bc1098d2306120c7468742138026248c21b8c270866105c279808b00be197c335839b0e2209ac1098d0b03de348426385bf14722dc40b380b50d961b3c3e887c10ebe1d342218c0707da15ac3494d0b924610dc0098c270e2209ac21984170116017c3358caf0b7e28d405a8167147128d636787c10e9a1c161cd805f1851084e00989230866084c69091d91a15084e9478a350026248c21b8c270e2209ac1cd8417017e0344065808b00be0cec2df821303ea06c410a91c50e09084e2b38c070e960a743e982230e06084a947c9230866034400980050cd6307420b808b0026248c21b8c270e2209ac02f816724e702d436787c10e9a0e6c614c33b070528d600980d118511c46491843700261c4451a926703de332251ac923086e1c440098c270866105c30e86150b0a2f1c0b38d370cd628d25e3d2731407099c64e471180261c449338bc719911c460098923086e309c219842f0c3a18542c28165195e1c44500cbcb199a3262388c677012e0fbc208866b140628242f28a008027004c06f871118d1491e2178d3e8e23004c06f80d7178602440708c5901aa00143888c53241701a413880d28e23248c21987109a6331546668bc297cf2f7c6668cd48e23004c07180d701c202c4491805f085e335c6a48cf117be0cec6668cd5059216fc0da87d30e960e0c335806d128506d637187030eaa06d2009c923000a19e433b866b0e22081c1648013086634c45f38cab18a233a4944920b234a491c04b82271a8e179c12d89a0a513107c8d28d4697cf34c4491801308661c44214841b17ce4694943c0950cd210cc1f28341000a142c1f082c90cd632cc2268d3513f534c63348923000a004c219850b0a1a02541f2834106660f841f3871104d2063c045805f016a1b2c36787d10f821b0c3af874d250e34c401f8cab18a233a4944920b044e027a944c3a70881314604a866907ca0d0401383e10cee09c461f8c5101a54a1e02f83831a6b0e7c1ca8d348027004c8f78d3d0e22004c164866b079e28e2923c2e70cf219d43358ce918d20cb490cc31113dd47be210841b23f2352491f827f195d0a0e90981ae80271c44134818f0116017c05a86cd0fa61b8c381875500260a0c0da8d3c8507004c49182831a8e46946554d4b84e217e2141c4371a8d004e38882690116063c02f80b50d9e1f043a686cd0fa61d5438186e30592248c279865f050606d419e801307050cf61cf8d4a80271c0c0458013067a085427285b92201305e05f80d1053906d61648269031e022c32f866b0996131c1e885bf07aa08541098a3d0bae06d434486b48507248c1418c171aa2358621b91a4982f1c44134808b031e017c05a86cf0f821d3436687d30e061b8c1e8921904fe3582141d1ef195e1c44134808b031e017c05a86cf0f821d3436687d30e061b8c10382e712460f4460b8cd71a360a0c923838aa4331c44134808b031e017c05a86cf0f821d3436687d30e061b8c49183d1182e346a8f7c92323de324c6a851ef8e2209a4045818f00be02d436787c10e9a1b343e987030dc6248c1e88c171a3609d46b0d1f10705346e02f8cd707060e2c1cf85670bfa358266bc42f086e356a60bc05f251d1c460c789230116346c04a8711194e305c36e8cab08523302653ccd1083633548d98bcda3de2f32388c669086602541f2834106660b9c02f8711182e1b7494f80b50d9e1f043a68cab00be0e0c1ca8ca68e2319a4219809507ca0ccc02f8cd119ae1d343e086cf016a098438892889a37248c68d91f9243209b40c7808b00be02d436787c10e9a4a1c9338cd319a24a46933833b19af017c1c1839f19ad4a3e1cd8382a50f4864655826d031e49ce657808b00be02d436787c10e9a0cec65bccb70705493e04986cb0fa21adc02f866b044206e463b803d03fa01d465bc39f196d491607a8528a433248c68d8d5123f2337c0498c1705ce4a7c0c7808b00be02d436787c10e9a351c8efc33b23be47c61cf8d60a3bf017c1c151a799be024c60b8cc09a3710dc68d91a584fe17e268dcc931ac6346c8cd8d3d19a210643518d3ea337108420d8cd30d4635226b1c2651939346e0c7808b00be02d436787c10e9a32ac21b805f04920cec1c583830ace0e7c2fe827b19ad324e21b927082c7058c045818f0592324a0b1c0d701c6058a649cd6504d6346c6a184291972466c67b8c931a6f19ac52085e51471324e02f80b50d9e1f043a686cd0fa61c0c34e8385151e07f400983351ac6324c1078d37036e156c02d822303d1466e68d8d651a8610a4135805f016a1b2c3e886cf0f821d3465c80690ebe00141388c3f1aae466c9588c0ea337025433483331a5b0f8c1f384429a3719a46a18395073634dc8858d569a1315a45194ccd84de49ca643c227190d322e04a805f1915331e05a86cb0fa21d7c36787c10e9a0254645c6690736110c1f3838306660f8a643c12d184532069278ca098f7347c184831d1a1130a6002866b194630a41844c3f812a19a461f4c65868231460768414987f10b407a8bd597aa0f92614c31d1941309e8cf8d2c984700e404f4c21817e0a7a60ec30d1a4130660708421151d))) (q (q (ReplayFast.packedGroup 6 0x9c40028d0f049209c4002866b061a058c21c824904e2499c0348013000a0cf42fc8d351a46309c07a8c3f0d92034a19ed24719a20cf468f8d4309fb19a433582c90d1a287a19ecd47086234fa0b1c24904e20014335830d02c50bf605a87050d99058e21c824904e2499c009808b000a017c66b85f90db602d436686cf0fa61f043aa874d251e13f417e816318a247c419e833b07ae346a27ec08b00be092493382710872335c2fc86db016a01a400980050cd219ac27e82c9143e209c34680d301ea356a66bc4390492499c045805f1a964a4436d80b519ae348c2178d2699af1b343e9875508724a4412492670026022c93d8163085e10cc66b83d71a914a4621b84311aad4a3e6648d23184e30fc1eb8d209a9713cc4914439849209c400284391a1f063c94e4439887209240028271237110e621c82491a1e469469a8d1e8d931b246904d35a4ce004c00286690cd6351c6288cd10592286c2df8d3c9a1f10e412492670026022c002805f0736343c36d80b50d9a1f4c3aa82fd1992309c1eb8c511a410bf636787c10e9a1b343e986e30492004c045800500be31441c191f100220bf20b1c0130116359466c816307ae3532687cd4b04910bde27982f7223910e61248271000a19ac186843887af0cec1eb44398872347c12492670872004c334866b13ef33441648a1c887327dc12480130116017c1cd8d35031e349461384331a420cec21c8d0f0ead34d6124926713ee1b6c69a527ba4ce336421991f18d9e1f043a692672522334a69ac39b0492022c02f80b50d9e343e3e0874d1a1d13f636887b70f16004c27e91a69a1f09c403481f90ace0e224fbc24924ce004c045805f0cd2197c3358437086a34944fb8d1f19a2350c69e82c904d2286c50f80b50b76170434586cd0fa61b8c381875502d20f4468783d29a4b063c0c88d2685ef10ec33a85130a4e0bda4fbc435086e0924933808b00be34944fb80b518c609a462a4d258876092493380130116017c33a852713ee02d417b85131a4e09a466c42f78cd219ac50b8b271642082c17b8cc893ef09241388bf702cf1b3c3e0874d0d9a1f4c3718c07181e059c6904249800a19ac3a482488dab0014139866b06120c7462f46c98cd2024c94b888c8493328c12480130daa105c364927113ee07ce20b81f293ef19a420b80050a16004c335842923f2356c04a83e1187e442c226826f1a6a49ec4fb46c99a4a468c6b284290d91349620b92708dab063c124808b00be248c6929271253e02d436787c10e9a1b5465b8caa8dab017c6a391f10da934962178cb29a1f13c408086b48493092465147058fa61d52124c249082e106c20f92711a8d0926124843b000a19a433a870524a13336049826f01a531ee04a83e097b3017c1cd86d48e0b063c124808b00be10dc219929f016a1b3c3e0874d19561c14657475397b205a2364c6691a86351c3468b3c87d70fac35a443987ae0f4c66483ef199a2f4a124ccab0116017c20d839b049249c494f84391a4e064463d4439849249c494f839b0836022c02f818f18f50926651841b0876022c02f818f04924a7c21c80b50d9e1f043a686cb0fa21d7c35b80c50736106c02f866907060ccc00383e300e60f9c22081a718a5092621a818f01a203141cd841b0116017c3358213016a09a41248c990676333410f83831796088c3a983ef0d92308a109c05f0d9a1b3c3e987c10dc61d341c18167831e004c0458011067605a4164824880270014491801302ce035406f80e101ae038c6318c59178609cc0488c6d085e342a0b3c92302ce343c109827d247607ba0b3c1671955343e10980050cd61d26139830c8d4f48c4613421382ce004c68f41678426004c045805f0e92059c8d28c2703de10a46718d2518c6099c1cf818502920f6e05a86cb0d9e1f443e086b70e9a01cc003838282cf1d2410980130116017c0b38c27085232dc501874d0f821b3c68741678426059c35383db0842004c2fc82811a46491669091b317a605b463143db8426004c1ed839f246234921edc2130116017c1ed8c7b816a1b3c3e0874d0dab4a3c1c143db802606142fc828118c5059e3a4866912460014109850b0a1a004c045805f08360e6c1ed9267234a309c0f78cc904d611143b187670f821cdc3a686d5071202d40b38d3687b70e6c20d87490cd2248c00282130a161434009808b00be30746138a0318f6059c05a8a3507b531ee69b8c7a983b17e41408ca28e9319a449180050426142c009808b00be19ac3a48c5104e2352c61391f9252609ac94e80b5248a307294ec66b030a0c346315245867609c4034800500be19d436787c10e9a0e2c2b381f5005649149055293a4ce19ac1868cc8a34303b490543ed8ace0fb23a4c013042649c46138429011600143a491a100be32dc3a687c10d9e057c05a4cb7996e4a3e199833b195e476633491c5812a0f928d0c26104d64a7c64c8cb3012603d4685d1a101a532de214805f196d1d26009821324e2309c214866912460014285850d0116017c1cd874907b6342c1358d0f816a06146294d0b8cd219ac657809507ca3264019925c98f710a41f6c3ed07110f6e21486690d961b3c3e887c10ebe1d34220838307ce0ccc1ed8cae8e930e6c009821324e2309c214866912460014285850d00be0cec1c183ed8e921f443af84448427) (ReplayFast.packedGroup 6 0x84e00792ac82cf059c0b180d10026499c0f9c00f118e00146228c4d187e48f20b3c1670026038c20b800f118e017c626826d02c6499c8f2923d086601b46634013801e30f413a85f924ae003c0b380131889059e0078c408027003c21a8c4302c6499c007843700da105c92b812d04ea30dc134801282c7003c61a412d81be038c63640b1a3921ada036c1971891004e5fb805f011e1ab4603400f800a003c06a80e101c6004c0368bd119e2024410982810862342a036c013001e037c36a4013801e038406f8c5902ce0014009800f01c2035c071812d02c619a40f98271187e0cf46138d210b7e25dc0458013001e02c40b3812d067a309c071800503e609c468f80e101ae058c61f8d2107ae1d5c3e0874d0676017c0368382867b059c16480050026003c07080d701c604b40b180d503e619ac3348827241610bc49141f3994619ac334801302ce0b24096861d0c2a161450c812d0cd2004c3358a1b07da287a0b3c00f01c2037c62c800f01ae037c69841638cd2187430a866b19e2348c6ad8be7059213f450d8a1f1aae16fc2f28d49143210cc21c8584825b04b42189271001e038406f8c58825b003c07180d701c2035400980050cd219ac6788d2317be2f9c13a82c90122208c0698101886e248a007c163001e0404096919f03de4852096c101001e105c9184101801e058c00986790cd219d4335812d0202059c0f982c91436287c2f3832d18e6083e18889e683e7003c08081f3184d0406007810104fe4892080c101067a347a080c3eb041e04b40078421248a003c21384210202058c00982c90b824a1c8f745c1840e19e433486770cd635348d9825b17c2089c4ce43eb825a04046918d3f001e105c8d281010842109c6a492871aad083e0b1820f19c504b6007812d234e07ce21481f282cf46b467e412d801e04b46688ca7233504b620b83ca801f058c007812d03de3202096c00f05023012007c01307d6003c2e08d1e801f0fac00781010492022c02f812d02c6059c93392a1016a1b343e987550d961f4436180130cd21a2c6918c2707ae348404a91b3085a321c5e9468b946a0faa2e0c2c90d910fae0b3926719920cf60b1820f802619e433a91ed065a46ea007c1010492022c02f812d02c6059c93392a1016a1b343e987030dc609fc19e800f1a4610c42fe85670ae6347c5478d2a801f09fc0808013011619a433582c9104e05a400780fd041e088c1138225247e302c5ef8c8f234a015c05f80a4867b09fc9338cd5086217f42b3857319a22a3c66e41679956059c1f5833d0c2a18742c280130cd219ac50d8a1f14320fb62f28cc087d7059c124808b00be4a7c05a86cf0f821d340968cc1193232dc068924e82cf059c124c18f030a318a0b3c24902ce058c945812d0026022c02f86690cd602d436687d30dc61c0c65182c9104e05a4007820f0446089c1128bcb240231da124c1670d4632620b3c101196504b60b1812d02ce084e0f78c9c82cf04b4173810102c633c42f184310d4d04b60b18ce902c6338c0c78c9d24ce3314124839f19e90406080841708364a2420d8caa820304b40b181010e2204b400986690cd6084c93389f71a3d0406002866b178204b40b180130116017c334865f0cd6059c1099267234a4a8421b84351a4a34f46a18d1f19a202d416486cd1436287c3e985bb0b821a2c37187030eaa0f440b483d302020faa109c12d1955059e0b18ce8825b058c009861d0c2a059c09681ef198216145e3412d82ce084c1cd8013000a017c334812d031e3494613850b178e14341f6412d82ce1b7493386db0026084c1cd808b00be19a405a86cb0d9a1f443e9875f0eaa1d4c6138cc907ae224c221812d1a411d4e0b386dd24ce1b6c045805f016a1b2c3e8875f0026084c1cd80050ea628d61648a348ea719a466f8b3d088a1a34286850b19b11b760b382130026022c02f861d0c2a4a7c2c286dd1a1e02d236ec6cf0f821d345ec4167842648c410991a502ce063c60e416782ce28d419ec2c919450926045805f02c64a2c05a86cf0f821d3436687d30dc6081c00992690ea5059e0b181671ac6328a0b3c2130116017c05a8c990dba09ec94681668427058c00986690492499c10981ef067a063c6928c27199210cc69085bf16690cf600981630492499c10981ef0db60e6c045805f0cd202d436787c10e9a0cf451a82c9184e2cf459a85e5071128d600986c98cd219ac50e433d8cd2332466f8b3d166a1a342f28cd9180e10cc669421381a2001433584370d920344002866b061a10d40b1808b00be0cf494580b50d9e1f043a6839b00be084c6148d20867b10d4124926707360cf2124c0130c3a18541248585146a343e0c78c27178f19a459e8b350bca2cc251ac0d1000a19ac18681630492280c5e3808b00be02d46878cb9086628d46574d0f8026335e6518c5189fa3302501ca0319812f1e0b180d1018a19ac1248c99044200cc045805f016a1b2c36787d10f821d7c3a68c51178e477c6a84c51873619a4696424981a20014335843704921b261868d248493092400280d12371092621a8ca30736058c045805f1ac6092219ec1630116017c6628cc904ca092610980b482c70014124827102c6105c19e85f903e50cf619e841704e2108421c8c3f24e247e221ccc511a910cf620b841b0832314469e41638492)) (q (ReplayFast.packedGroup 6 0x499c9568c410676108413f8c3d186e09a48f292570202311462583991862018c0c480e71805083e0db81b584fe30aa096c27105390406138807d8ae617d2007c07d1a42004c9338cc923ca1a340078c270b7e19a43358a3902ca2cd2007c27f247e04b4631818519c6039493381f31a3e018c05a86d10f6e1e2c69191a5086e003c693407d8cea19e4346832d0026499c335807d19da31ac66983110d1101f6009868d0cea19e4196820f05ee01f408083d1036a083c1e880f324ce01a433c860d0c3a19dc8878081077a15741eb825723f50f860a684a287af06dc0f541b58cf2499c33b825b059203cc034860d0c3a19ac8878081077a15741eb81b50cf219dc12d866b19fa31cc8d592a887af06dc0f441018cea19e4196926703e6337c9338cc518aa0c440808cd9085e0394212818f23ca19a430a861f19a2018c05a86cb0fa21bcc5e680910b821a9c28541018cd213242db407d80261a3433a8679065a083c93382f707a20f5c03e86690cea02ec05f925080fb499c33a8679065a040403486150c3e01f4251815107c23462080c6690cbe331466f8c5506222a4c546810114e50f5e1f683d7059233dc63783110d150bde009827f247e0bda1e8c04b009248b21e7c13109450bde009827f0d1a19d433c832d041e063c93381f323ca01a48d280c5017e033c21b84cb07da0f3c1f2804908721b3436787d30f821b8c381874d07a217d493383cf031e01a42b382f7071a020217bc527070a350c69f8c69099203a417b420fa4ce00145c9820f1ac20faa346c68d0026001436d8b9a8d1b1a340028ba70db6004a353c19b09451a3600986a70d1a1b6e078827124ce01a433c86150cea19dc30f829f053a0cac92a91d704b91a360028bb7000a499c34646a79246004c138923a8a4f108420c8d3e842b487c10a43cf8cea149c335806319a2350c69f8c690592144c4144013879e004c61e8c390cf219d41968c3106221a9c61e46d5809e44321e7c3cf19451b2613d85fc8d5b019402680808d4f19ac351c9f105ea2a4a1f0c66b05920f82346c66b171e0b240da468b8cd219ac4f389ef099216fc6b24689859227c21e7c6750cf2004c19683cf193a4a943448c5f000a2e1402480650c2a187c27e84a28d130c44660861d0c2a16148f445c18a1a03ac0248065035e04d4053844d00fd16de3468a76898f024c33c86770cd6473410f43eb800a19ac5db8b8f170a16fc1649218879f32bc00983cf04f6489c33b8679012609ec335821f044206e412f802507d610dc06980eb06790fae33a8679065a19a41f2833d01d6034c21885271966314c1f58cb887cb001433486750cd62e4c62c8cf701d6132406984310a4e33c42898a6f142e0bac59343cfa532004c1e78cd3059200145d3806519da19e43348675065a31ac18883e501d601242db84370a1614a4040861d0c2a0ef426345b78cd219ac4f389f50cea353427a852513d10f966698ced0cf219dc3358bdc879f0f9421880131ac6063c04580050cf219a433a866b065a2e3464c8c9d18a6019407982c90622039440f89ef13ce0f341e784c913c602d465c86cb0a161f44286844d0de606bc0b5816d026a2fd45e5805100fd13f60a8921c899719e433b866b04b62f3416484cb09fa13246378bed17c113f6334866b13ce267418882271785132e4e28c58841f0014334866b171e2e4c5c291110592083a263c5810be50f96334867507ca248a21cc43919e231b46ab80e524fd10e620c80b501d2039c62c43ed8cea149c3348cc518aa336466a83eb862213242898a6e87cb10dc9284013802630d21f0c5bf24f90f5e26484fd07c1004e6518caf07d6004c06792710176031c66083e50c2a18742c2866b067a0f5c6558c99197a0b242df8d0887d732bc00980cf24e24a7c8fc91b50116060c334866b254a025c6608a011966314c16485bf01ce0fac50d4013986a004c1f2c207140205b4629430781ea10bc069406da3fa027a009c01300da4ab40c78ca280db0c1c61e8c9300d90c1e6498d248027004c18341018996131c34485bd0b6e1ad2009cc9902024ab400983e487c3359433a83e087cb0cf46518caf0592185430e858501e2019c33486750cd60f94285852907ae33042df8a33195615a465e43e5859219ac1f285bf147a1a3465c43e59aca132462843e18a4e0f946ad41b58b7e28e2009ccaf0202479464c83e1085e004c65191b5082e02fc334866b059232cc0da8a1b0b7e31cc07380b50d9a1f4c3718703177d06d68da8417198206d43e986cd016a039c62943eba4da06d21f2c6690cd60b2427e8a170a2631ca1f0ccaf1972132466b43d7877a16b48c78080867b00145c64101820249c2136c005170a039c5d44163829a01f2009cc9904d2328a007c4c90a2613e2002c66b000a003c8e98162801f003c0098c3c825b108468f40138026003c096816324ce07cc109826d031230c2136c00f1882003c02f8c3923ca31340708429016a1b2c36787d10f821d7c3a6826d17d64762136c00f189a10a461c80e1085a322c6224213886a4692096c12d02c6499c109412d825a46940b141f3a5164a84662412d8026003c21b806d086204b420b805f1872310c6228c4104ca023c93941678676471a009c00f187a004c00286690cee059c0b1926704e207cc109843b012a0f841f28c652415) (ReplayFast.packedGroup 6 0x337613c830a8f5b11bc248479d8a5214941988bd106550e063ce87ac86ef0ddc00f838099b303bc0544cd78caa185c2af4cd589ea137c28c4cd388de124a668c5cd18d50b3e17582ce99930da424b4cc785da0ad22e3c7690f52171a662c46d092533061b78562997b1cb465cd15b055532de37787bc99670da48aa4caf8a7600d2655c4f509a1329e319864a99471f1c24486030c95326629d8539006931b62758c6c992711d426b4c8f85c21a1a634c4e118d1322e9158314990f046c0bf4c818f521da263bc7d5241e0b42639c1b9043931ae047808d18d531be61d864a98db022c04481a902f931ae29785c698d311842694c65811e10943a04c638036079262fc055014d316602b81ea832331640c6819098b3316479a81951f2931660c9818f032e3cea0c8c191031e3d4262ac20318a70cec1d08c51870a02c403a4c4d8c5a07aa625c03f01c2080c1d68074989300fc1ca8385188b02c40394c438092029a620c5df082530fe05f80bd0bf130f62b485ee987303c4619c04f223130c623a84ff09b930a60ad81329847037402183f7013d2e261128b88983b034422b4c1981ea0a72607c5410c51302e139830a981303340994215811a09a41648214980b11b42484c0383320c2a5fbc0f5053d2fd6163830c97e310743a04beda26a0ab25f5c0670332034a5f3c3230d0d2f8602b8bdf8206053c0904bdd833604ca5cfc04b173d2f6607a845697a714b42a8432186421a1a5e8c273033a0c1a5e0c19d17812f362368726979714542204bc7866a0e0a5e1c43717452f06140912a977f03cc8914bb785521c5439d8312976706f40f54bafa2761a92129c25304a21a1a5d6c5670b610c7e18f86869753496490b4ba78e822fc25d1c2810bf52e7e0a991ce97370cd41c24b97820604ca12cc18d01fe485a12ac2590d0a09525c9d1370aa12e3e163830f06052e36077840901512e2613181b3240a08425c2c6730e7e0c521a1c345068618a25c0c28106152dfe03886b70dae485a5bec71f0e252de602591ce80db022403646938cc21a4a593c5cb22611f960478c188fc3061c8ee47df811a498a3eec41d25091f6e13291da8fb3198490147d78cc243c232dc62b0cb51f4e335914c8fa3061c8c947c98836303a3e0c08918451eee33392108f73199c92147b78cc245da03ac05f00e901c602f807080e7017c039407780be01da2e4c6630b91171e33185c68b8b198c2e245c38cc6170a268c66509a1133633284cc813f022404f4211811a08420b4c08b02d10e1e0318386870b018c1c243d5811e0f521c1c06307050e2e031838a8713018c1c443d3811e0f4a347c6610d1d0b2e33382ca89a7199426944cf8cca133a3dac66521e90b4633382d0859f199c16742cd8cce0b32348c6610d211ebe315913282c7019c0b147238f921c8a3cec7c90f391e5e3ec87b48dd31f6437447798f821de237ec7c10df91d063e892aa8e7f1d0439f47338e821cca38ec7410e391bc63a086f08f2b1e5c3ca47858f2e1e123b8c7970ee11d763cb875c8ddf1e5c37747a98f761eba3d2c7bb0f491d6e3dd875a8f3f1eec3cf46098fca182239bc7e50f5111ae39b846a8f1f1cdc3c7477d8e6e1df23b3c7370ecd1e363c687b88f4f1e343d3477b8f6e1dea37bc7b70ded17663e985d88d3f1f4c34f47458fa61d12339c7e10ce51ef63ef86728f6b1f5c33947698fba19ca355c7db0ce518263de86088bb31ed42ec446b8ed211aa00ac6ab00291a9635280148d3f1a7c00a4a8f81d601248e74a3580d2486a519c63f2305286e32091869433024c8ab479381261e4a32ec62b0cb92806315912693ef015c8a449c58c5644a24cec05b22310f7604a83dc815b024405640a9812202a22afc62d0abd0f7e04a83de87c702541f141f780d207da0fac06903e907e603481f88443024c110421b8126086a10ec0930439087e049821e85af19ac16b46558c561952249c62f0925135e33484d689b319a426c44db8cd2136a099c067026501fe032807e810b019404240a78122029a052c091014902ae04880aa8abb18b42ae45658c5a15922b0c62d0ac1158e3168562892f18bc24b44918c5e124224ac62f0929020603280808caf18ac32b46598c56196216ec66b05b90b6633582d885ab19ac16a44dd8cd2137221cc3c908710406049810092ef053c93b4923809a446a463c0f3181120a603490e2904700145db481f800a2eba3c5c00517591d660028ba88eaf00145d34755800a2e8a3a9c005173d1d360028b928e2300145c7470d800a2e22384c00517091c0e0028b7e8dc700145be46dd800a2de236dc00517011b460028b9a8d9f00145d946cd8812115a365c7190d1b1eec384468b8bbe095a344c26501ca0c4414644fd8092019c27e45c18e1a1c0a2dbc0bd0bf5149e2ef840c89970994148432f8a1611d426d4327865e19fc19343ed87da231a21cc00f04e646721f6cbc702ca492a1f5c7370eb10f96026914a82c7012c0b143d184ba0bde076829e83f700c41bf41018cd6497205ac005172d004e0ed90fc801f004c933800f18864ab462084210676040493391e5187a30c40c48c4100c630dc1348c3901ca02d436787c10e9a0c4433a8679065a09fc03482f7036e07ea17bcc3904fe499c61b86790cee30cc12b8225124e17d40ff8573189504060078c430026)))) (q (q (q (ReplayFast.packedGroup 6 0x199c04c85d50ce61ccc31b850d05e21fec179888d059a0ad425a8ec285e717541048d4918ee059444c42f18cce17543ea809510f608242978c770c12059422f84db10e9026631b84eb0a1a199c04a8091010e024c45687bd0f2e1e543e291050c9612d476184eb041235247bf8f471d2641a417982f1013205b48df84190846146a761c09121e221643fd846d111a1c9c7618e66915b025404885cb0bae17447f488ad10f60dbc209423190361fcc27584ab1f161dc423e8667012200a400c811b024e1224301864b1c9208c43e24f8b8f9a43a2762ced91d8a05b47244ba98f8a1c541554809975206ba3f9cfef0fe6233c40488311f16206a7e3c2ab0e3a1f3c3254f8b9f16030c0158c2b064a0b8c7e390fd8bba18b43434fc7863a3f1c1718091012600ac4568c5921fa09727e3ce770d620b247e350fd902618dc2e588c303b614bc409859721f93e2e17180910126096c12a85dd1d793df62a68f678f3e1c627b2c1150555202640488309daf190c2514ec3813a219a731ced302da39023ebc2f50fad20263f988cf1012398c7618e7702ca3e2c763c7fb11253b0e104880d03aa223431b87fb21e2192c75cc7c51ccb1c541544e63844600640158e631d8e39940f28f669cc7030c11180b70122024c7318d611eca08bc14e8f7c9ccb024411482251cc9202676b8323226a3b0c1118019005607941918319018630ac7c587fb1d72202289ac223003200ac0f284e502ca3d9c1118d5103aa20341048c76a21b14bc2a64ec39cee08247614ed78d32088c06180c1016e0a74186832c9d87030c060830d1eb61ac273bc0931d8639dc0b681711dad39de7618091012639140b58e769fdf030c0608095061a003a651c4e709561ef4355877119453fa62e888669d73024c0ea8f671fd20b247f74eb5879a1332415c46109111fce15c87f3005200640908cc48ff7025489447f385721fcc3fbc11502361fda3f9c7fb09de1fca3fdc0290572006409080c3005630ac11682b90fee02dc00c91cf0122363476a813f027a36523f9c0290572006409080b7239e08b43fd87f305561c6c3b8882b012a02446c68c31104e1184244813f02823612415c7f3226a20aa3fdc02905720064090910d0ff536367568e3b02da3aba3fdc0c3005630ac15c87fb016e00648e7822d01860304049830d1b1a3ad475c4d8d9b1a452444c4d8d9b1a050478e4eb59d6a0b2475647fb8ff645260b28ec0a26b12b40d38ee2a2671224898c2ab0ee71c743b94f678122024c72f8f65044e3d9a894c46f09b5358600c802b03c908b606180c1045a0c346b05127807201c26b0c029018204cc6b080910505446e14f82549ac3053c358422d906208b46b04fc781223d5476081751cc108b611688311f8e1a5c88d4c778cce31da891cc4d04b93f1e060802902663f1c11688cea2370bd446b4fc785723d427abc7690f3e152a761c0910126398c7ab81751d8517163d485c49eb70bd44644edb84b6030c05b829e98a710846294ebd803239ee01581ea9ab744ac324488d82ca22326a8c8c30ba2206a6a4c6671a910a0e6a88f86845b030441880c3045a0a0c186910d11321ac604886b11ab63b6c0b88e7a90f31cac3904283818208b441880c305060c0c43c8d6185d2446a43cc1650d63024443c4283818208b4662883101860a0c34c852509e60c343584887a2be1fa2358c09102ca1ac444382f510f335847ad46b182ca139423084cf0f0e1ccc3dc88d2856b0b9c7e34283845a20c418780c100523314099813502560244898815102ca448c3588879095e046c71e8d83056a3af401c80d700e60bcc14146b182ca18dc662812b22520bd43588886a24702448918ece8d6312ac3589126a26305940488f591cce05d4762512b8d661f3a894c63702ca0b348af872ca24f137c048846109561224891cf6302ea39c2116c0c101860c341164f8b80520064093422d821e4434418812b1f1620c427281650459446e17a8854845b03040148133029e20c40a6810f0cce04d41169166a233116c208422d9f8e08b46d79111873e3e22887c4f5099d443604a90fb88ea136a7c5c2b511330bd444c422d812a02440498f591f16399c7bf8daf07e6036411690f5807201cc93287c0856b18dc1558b7d056943c643d84ab1135438e67f86869f8f024c7c7906b059242227cac63705d245ca7a8c6410cb13cee0ba8e6f82d639ba763c223018602dc14e4e699d4635960b68fca9ac7190434b86589ac33b1c0ba8e689ab705ac0b68e4a9aaf05c47414d519d3e05b47e34d4d85da20ea6a5c2711a7d08c638a879704620aba6a4c5d104121f5490782ca9a8f19ec33a81c7838a071c3144d43811a098c3694d3f836e07d269ec6390d2134d6137829c9a6316545574d2d8b1e162455547e38fc61f0a695d0fb0c911546033849e87df14bc2a843e987de0fa47264d27987643a2622cc450705349672a81411c75348e02b81249a4316fc1ea4d1f8f2a1ef268dc09304f2034a68cc0fb01fe38f2687c3370d3e1ae2685c0612379342602d855b03d533f602d80348b83098c14685c124c133de2b185db0bba02b267ac2630366089410842a1885215a41c2429b854202f414d4cf1a2b61cf238bc2f521d243bc38b4ced8a5a1532094c6970d0d048e094801b024533a62d387ae99c7124466fc6230ab9) (ReplayFast.packedGroup 6 0x12527afc6430b0139b6117809e8f1f14dc2ae44f989f21e3c36f4be7864a2f9a002c0051b2313cc2a84d7d8e82342c35b800300e135c61ce83a91c21354e34c8524887b10f485f83b5218110f61d583ad21ad009e1ca83a1073e432a002cd71237635f46c88e6d087a14a41c68395073e009c6c8800500ce019401180171aa6408c3438f5f02b204827afc0c92431354e01380cb019202e48488bf72132115a21ecd7d1cda0e7c1ca8069208a35f4736839f074201a482d91bb1afa39b41cf8d5300d2019c7a28d7d1cda0e7c03490251ae235f4736839f087a01a401280e11f6e469c8f681871fe600f40fe80710d7a1bdc0d7830f062240ec7af82e124363ddc0b68e8e9ebf032406383028aa717540ee82af1ece154a6a9c38d072a0e7c0138d911ebe354a013c0271a653d7e1cf8395000a0e340348687204641126a9c39f07420e541cd8005071a437c6a990c70d0e15647af91fc9cdb46ec6be8d910a5201a48258d711afa0e34033806507563f04736908d02b2461c90880cb0172115a7e0cd7d076a3f04034904ca047032c05c92029f8335f41d58fc12045426619190f70539408e03490429f8302e41c680cb08ae46ec6b88d7d1b22009401391ed080e10247e0880f050a46f27e0c0050d0e01a47e0832320453f068af8fc11d3605b47c14d9180d236441cd839f20b2147c8294d919b22425c84c83b10a3e42526c8c6950d320af26becd7d1b22481490ec06900ca37a2902c06500d20e5c6f347e38fc6494a6bec38d019602e46be84569c4708bc87f4e1b9c460e4470d4d7d9ae235f4902521b8172005c052521986462fda902c023002e30140934d7da40a10240328d7d243237246bf816d1b7535f60328dc51afa05b46da521980d201941ce8deaa42b04fc0c381aea40f481c15552059ae20e34902921186de3d7e7af91ab0b5148160118017024d009e01380170c5e18b41be5203880e115a900c043044e01b221cc4390ead20ae270882aa3fb009c00b837d0bb60de28ddc43d11393646034904b237641226b8cd7100ca36448fe8f2507623c9a8fec0651ae236441c68f2707563c7c76f8027002e33141bc84091d9605b47274d71871a35c41ca839f073633147958027002e3c8c7718379081239540b68ece9ae301948fe83970722364c6c78065071a009c00b8cc506f236142048d70a3fb01946ca400b8e9e47cc89d91e70016485a21ec50d087939fe29785cd0a9910f673f838d019602e422d843ca3f714dc2af51f98c46185c251443d887a01a40328de6a3e316cc2d885370ac539fe73f839f087a0e3406580b900d2116c82951ed8ab6316273fd18f1cfe12d44654e7f887a0e3473f4f5f8c86469273fc0cb0172116c86745838e2a0aba2bfc5830c2e15fa736ce6d076a0e7c84d4e6da12e0e848534d9b9b363d7c0b88e7e9b3705d40b58e6c975b04f475d44638c661a3a21ec463076210f4034904a88c710f403284630a2a3712231c43d00ca387a21ec43d231e0e5c1cc839b071e232c32687c50f9a1db43ca91ed23e221f4273848d090e146423284631b3604dc5d687fc9b3701a403380651b352eb609a838d030e485c36f9275175a0e2a8f8c43f10d247b48c78397071e0e6c1c680651c2e47be1b785b2a3db0e641cb839b00ca38ca8f4c2eb22f947960ed82a8a3bf2ea43264da79ade36146b8cd6b02da360a6b7cd6f1ae205c46d34d6f82ea05ac6b751dd83ba17542a951db87360e9c78f51d79b220e3c6c751d389be1a4a8e6c6b723920e0a8dfc1190919312619a8c48a37b01a40328ff19bc63fc40fe9022a37701a403283970762378a8dcc067094546b67b382a8a337032c0638067233546ae32091a4a34f01a403380651bd23d1409e8fb69d6701a40338065234e366c0a38eb2a34f01a40328141027636228d2c067233b11b4251519b894611d428551938bf2160a8c7c5510196031c033850b0c8211d42514d9d9c0604fc6ce51878046005c0925177862645ce39f87eaa2bf032405c829ea2af080c7d74f7f822a3dfa8aac017004a07aa891c683224545368e7801d1855452e35e874f07360e0c0038072a29306340c79172a27f0b8416b5135866a0e441c15133809203ac03f45b7817e16da878d185185541a600e81209fd303ac0404fbd8a4215448794907822a046c4834f8b80ce01940aa4f7f82361fd27adc06903ea00ac069477f8f8a1e6c2a5417d8efe05f27a3c66b05be1a1a763c699227d3b0e02580829d271c741564d518a5e152a6a4c603226521ee31986468eb714dc43d43ff8bae02743b4875b07fd31de1ad836d006907ee00d81fa91930bb418a46b588be1ad2456d017205e16fc81c489b90621fcc06180c1061a030c0158c2b018a025404988d3205e0bd483388c30bf216fc84548998a6e160232bc6970cad22361b483c4910313cc28d4099813220c243dc5a30ab90bc61178e928133026417888ce90eb1a5c50d48678676470a42cc0c305e700ac61542f18fe6358a118cd1f0a3102663f980991d8e030c015816518563dba04cc81b0fe6026444082090ba2024404984ef18ee3a4c0b68fbc8133026444d887b10361fcc3338095012213bc17888670bae0274733888d09b223247ad823085e318dc6a887970f8a192c34c84af10b20ad62268528846313cc3ec4099845a1fcc40d823109d6)) (q (ReplayFast.packedGroup 6 0x17fe8b385ff1f8d4be61b78c04a5ef01440524ac7a48e193226fc4e909be2b1a97accb90dd547f627591fca5e713a426f8ac4925707740ed892aa5e307740ed8934829701bc0a552ef959a138c58f49498b2a252222ec45d0c954bb6355915b25ba0aaa975c46f0922334c1a0805906f54ba610c825ca5cf0d2c08783eea5cb07544bf43ef8f460fba971c64310ed3df67be82aea5c30aac96fc10f19a54b76087849295af13ac2788ad6a5b706a446451098512442255cc5cf0b9a2ae2577c61b0b0121ee27284eb15dd145e28b887aa50b0bb45db51afa50a1272695c5cd1a56354256ccad9235e4b5296cc5d50f2d249e0ee81db124d44de89b8d509947046c65152d78baa077488352d58bca18e434752d383524ad2962c4ef25894b46305860f0af54b3e18582d8a59b07544b6443d81e210f2965d13109194b0e3d38750a55f1aac8ad92c28f434abc3d0493783b624da964c01d146943a631e8608995f15942af8373195d1fe60d687f881f703ec3fa4eb99d7243a2956c63525594b1e0ee82a8a58b4b045a352c383ba0aba4d8c5cd13612b6629885e50b85273e3308bec9367273c2ea85d31365273e4e785d715b126c62e885cf13614b0625592b982364ae295fc053014d4af60d48b849d270bb45c247a39d261e8a95dc4ab257114862168520a57335247e352b585da1aba959c5cf0b9a2b32958c5cf0b9a2b72957c77109193b960e582a89da33b44772816d1cb511ee23d84d6a55b162432452ab8e361c743b886730c0a122a954c5d30cd94a961df804f078d4a8e75c9252a543198c29785cd226e153294ec537252f190c31452938b8e22aa647c66b191d261e2cd858f130d4a46923864aa51f4714216841482530b8c094521f85d2487a42fc00510bd20f6002883ca51b47c42b2528b84de0882944c0f301014a1e31586950d0d4a16311857aa4ff165c4ca527d8c760bb4348527b8c86127293bc6430b0949ce3339166a2f70aac8bd92528f8f1f1c3f45271895612bc552526d8c46185c24e526986ca1d6a357c6af0555498e3309210a4b3168429b92588f1f16843c7525d8c82127292cc63f0af5495e08d8b12a4a31794557524f8bca2d2a925c5e51619491e2c187c4a48b00d4152924388f218a291ec2ab19e20c5a91dc0e9174d004e2cb8012a303045c8c05231803e07aa012c02501920882094c62b025145a616891690551172629885e50b9148b61b28562a44f046c912cba921d1487e64590e8a43b0dcc90dc1e30ac51f1e3e39252a433046c58c52118f2e1f14929520585d61eea901c6610f2e1f1443d51fd835205ea8dec1bf04ee08828ddc5850b55469e0d48a90a31f06e40f551878b9a2c122e3c6630b9a171a798cee31e56144c79845c78a5e171a8bfc6610c6631ba61dcc3b0c990ffe27883fe8e2f18ec38b4c5588423152614c19b185108560c78214964f176c5934d1f81c6347a336c5890cd9448e3409122a297038c8a55157a2ae3ee2149c0e9052530f62148c3c9433189450c4e6d808239b221ec2712299009e013843c9a6316246984cab89be32aa3efc2690fbd1f7607387dc8fb703943ed512589be44928afc1c103ed0fbe2e683ee825b03c40964c3785da1eda5c0c19d17011f0606b87c0986b022c0468c3724ce30d27f7c6951ea13fa60248fe899030ae46b14c6b8cd63fba408c08b011a0b42346c0bd017e087401983de846b230463586630b9620643b48089011a1a3411a81d5102131ae33185cb0bba22ac6408c6aa22f168432a50f7836e30aa877c27103f1435e017801b03d50f6e1ed8001001a311250cc2d705ba0b8450c50cb836e07da860c00d070541663128580a09b0cd41c34f45844a1a226d1c4350d91368621b8d91833a142a6b6c057024d355e6ab8b5d0ba62b926abc5cf0b9a2b6a6a1cd6f1aae3d8a696c0f1053d2aa65568d2d1551347e1d885150889310e0758c4298cb11bc26b48a389ca45fa43bc629068614fe29f80348f270c3418582df22851b960df87928beb190c2bd45f38be603442fa41698dca05a23a2c26501d2445a06ec3a307ee010c06e841b066a44d43a591f30e8a1d8c1aa84ad0881202619a841b18461b1c3bfd1f307051bf602783bb00fd1b362e9854a8cdb18d4296877f0c91017629685890c921f143cd87bf0cda152a002c06700d2017463280050d9a0e7c7a246cd80ce01941c68da5072e0e446d18da10d9a35b4033806502ea36620efc6c70dfa077a400c68f21de192a3ffc10f19891fe668f851c8feb061c82647ed830e2022243d2610e0e350a02ec877000a1ffc09c8c65072a00ec1cf80fb021e019c032805d02aa1fb46c888a3198a13fc3fa88010ff2118433084e1090e1dac8b084cd099e108419d818d242e1b6436f869f24ea0e2c31c85350c1135be0ba816b1ce1228e632839f00d2416243bc38d019602e422d87ff18ca0e6c1cf806920a51ffe002810f243a21dc90e88a3000a04ec6b787ff21331a5429447ff80ca043c03381550ffd35be90e8065000a04ec0878067095e33140aa87f49147001490e8d6f18c921de662918f10ee12a425788a29adf0e3484c86cd00ca35ba84cc39100d201946f0504d81ca342a366c0cb01721b3281dc187204703ec90b4c6598ca01a47d94c65800a05ac0348f729107099c632487790ee12d44414fc18c46) (ReplayFast.packedGroup 6 0x128a9ecd20f05994f5e02d93a8a7a71a5432a5163a2c6133a958c06726352df631d8b7c95cf2644443c5cf12c91cd631d88870f6d0fae9588b5f0ba62b9a1e9c33b0842018c047818d0e6a49ac1f591ff07a6059493052a98bbe0a6a352c337008e1a92057c05f015d484e8c281f6a2cb024c13b80d291ab108419d838287bb03bc2168403014e007c1ee485f90be1cea45ec0e100e922be65e82cc914f189c16b43db81be0f6a44ec4e7257521be8be8865a2d60aaa431c2e90599217e39582cc90b712e48b24857a42601ca2a8d3d310ae190444e88d50cc2032c063885f179a1544662886f0a16043c27487ad06d222bc2e9916690af4f4c3218619113a032c063800510b622f442b8661179a1544432850b09d21eb41b488a70ba64bb242dd3d3000a216c06580c7179a1544662850b021e1eb41a583692552218c5d492aca5534aa445453d3a7a61ff49eac06700ca008c00b812702a9117627384ab08b94f4e44e93d300ce01940118017026a12e40928baca7a7190446553d185d20aca9e7c3690f59452e20d914a8527099c149503b826e40ea2e1c5cd0b8521ee277887aa43b177c90e4d518b9a3542660c5db198139b606d8e6ca79b1a54292539f8bba4e7a921c66124854ebe33093aea7970a8c16e5149830a45223cec6990f39002e030800aa7930e9c01f8072988b04f48a5839b22761f44008800318894f1e14b829501a501fe025807ea78b046c155437980b20de2645cc8b0c91459608a8fc6822f139423081170912459445153c393664e7228cc1a909d614629e0cb6f0b9e2ba29dfc04f01054ef6048809508254eee04a84daa733009c70b93991c65043630c861b021902a607580a8a77314e41b0855ca76f15e431453b588c2122a9d9c2e9263d4e7e29d81e10abd2c569cf8a94961f2c3c2f28b14a5c711b49715239a4721d329d8c4ff0a494ebe33386631479490e3328667143d418632192429ff3024c8a142f1a0c20bc47fc506ba0d641cc1138ea2a75302549d453ad833a0b5a7fecffd20ca3a7411490029ffb3ff4112822f1d2d3ff674482271ff94eae17582cc865f0cbc26c53458c4a06ec9a24c63805e318a9d4c34100692eb69d38ee3175a36529d3c1391b4a050c79f4139826e04e46e4427984f20882108c5bf042147668ec800ea74b0d1c1ee53a384fa07d29d0cf8506223d8a663c63b198d4e7e1748a42a73b0bac18a539b87b210329ccc3931c3d4e5e0978154a72b03fc3fa4b7d85522df466340fb811e109407d49f385da27ca9c9c03b00e54e464a382e912b129465288fec840b0754102538f833a127a990d073201608948354b8d80aa2e32528ca51203d24e617682f512712006319880093e70bd44f94a5183fa37720cfc131033d29265248a5114d612a453e4a49a64212bc2558a48a71b0ba447d43db80c60f6a9c5c2f513c94e1e55b843f15d5041e39187e8820b04140838628a66f4e1c80f4e659cca49f2998d33709ce4cc29c4c6290212128a9c3c2031bb91f1e3e38462a70b14142914f7d83ba3df24d5c597126523964d584af096623924d5c9ab0976239a9c1c693270313cc292537f8c8615f29bec4a317ba12729bdc7c50e2a4de63ff82aaa54707749515377817a02ec18545c38a5e170a5eac43517a9162e2c58b6aa6eb16542cb895ca6e713cc61b53718c662cf258bc6610cc62c5a9b7c2ed06254db62cb8956953b0d4c54e536b89fe324a9b4c6990a514d9e22683bea6cb45cc34851838c7e1a548c153638d2a0ad254ec35115391126228844901a54d8609582b6a6bf198c9aec46d25d90fbe0ee83ee95a3138c56851ada35a15329adc6430c5214fe29e853ea6170d2c98553598b2e26129abc30b050209f42bf444381d2110a9aac6250be94d4e8b0932ca6a312e4486448784c6121a3b9c77309154d3e1a9835115352f5604a8bd4a49f493c5ab493783ba24da973cc0525ce331297dd2fb0ba217344e8534d9cca30da4ebc5e513ad4d2e0ed910ca693198c89b510da35a4432594c6650cc62ca22e2c7690a5e17128bad175136733c415549b1936226ca9a3c27f21e14d162ae805b03c91fe625687f8a687001442d49c5857227129a0c43f153d4cfe63b855c99bb450c66e82d6a66f4cdc57e533d8c82445a99dc11922cd4ce60db8580a66f13b456953358cc2198c5b9533388660f7a998c4e9157d4cbe29b85f4836b06d42fa49af8a6e15822ebc9af0bae173c4df49af957a17444d7532d88c21ed2995c01d00660de259cc6631671443e230910ea6532c4c2e889c09ccb39943f3532783aa441a992cb0109722442990d32114c14c8e1448312a64312d4522531f862a399439d51198122025405b80c522314c7698b82d4a1b713d42f283cd21b54c6e16b82d901264c5a98cc09305b14c5e15182a500694a3e9478412a62b11bc63284db086612441b7931386820f7a988c62d0cd60a8c29d8628a61f2dc42e889de95cb2b942e785d11369276e5b785d113b926de4ed85cf0ba226da4edc9db0bae2b9a986c5d113954c2e22f8490a61317e413f8580a4d3176c9345177a4fa0bb48bb5307837a07924e7c1dd139d2ce6330866516714c1695582aaa607075415453018f2e1cec18b48778cd600d4151887695cb2b942eb89d8a5ff0dbc24843e386820f8a97ec46d24b94bee5ae85d513b1))) (q (q (ReplayFast.packedGroup 6 0x18449eed1d518b54f467f48175178930be33d85290a1a409c316862b27a230bc7f485b302ea2f8a617d3a5026a409c1c683bd097e34543ba81510dae40ec61753d18c5a18ac63883bd0b654e9631593a5028a0b0462d53c98c5a18bc57c81db12d54e96317811b12194d2630586110939180605888d488d7100c077842d08ad0ce62ea8600802b0ce42358014a35b19ec8d680d29f7b19ec5e082811f791bee3be86faa60f47243a15295880a0dfa827c3c5078e413c917c40918bd3d5e2968f56a3df038c9e451ed8cf647062828524a37317349a44c8b8c6e322a509c62b0c5e2c7417a8a12a35b140c7de5111a22219ec29285290a0a43ca48bc4ab0966245a8b9d3dd168d44ae3058611093a10bc1e350518c261a0c82851118c1618448dc50519ff208b2813c11b204d413e07780eb078d411e316862b1b2d409e316862f204e2c14315862f0b2e2c62813c62f12e11bfe33d84530a5115b631e856c840b1bfc10244d589de459a1a3c34709aa4712300c1dd0c013fd610c82da815b01440564fa384fa43c27cec5dd0abd3e2617a86370b220acc89592529f0711d49d24deb9bd63fd40fe90268fdb2f640fe87ec9ed318bc10ac6690d0d02a602480a883570b2421285bf042a27bc0d588f69ebb47641a0800e9e9b11b4662849100b22f7a6d6ccc500b21242165c2f5059536a67a68da91b593d662ed85649e9b05d46d64a8b82ea05ac73049ed95160bd44f64f3781ae01d279ac27b04412c3e5878b1c9dbf18f49e84edda06e3fb40ff901e9d9345cc4644e7d89de1e5a73cd04f208e15a48284e6b9cd605c40b58e7c9cd739ac0ba8f5c9b6f36dc7274daf9b5e390a733ce551d9e05b47714dbf9d9205b476e4db79dbe05b47654daf9d8205b476a4dad9cf205ac7334da982e23d626cbcda91b2e265a6d4cda9131216244c74da98b22165c5ad4d9d809a4c1a6cbcb630b1a2daa62cc59916c5077e020822f03be39b2179c2f301a52f6601e93fc910700f40394407880e178242bcd9d029204f47a647f3805e04823bcc1bd18b11be60a78bdc864706fc2b981f48007331400193ef02da1b6c42b838d26d21a64187862f0a4a10bc19186f905be3d1c17f833112ee101c06c850d1e6e132c0308187035e1bd437986bb0ef2101c2178dad262617e46db88831b7d1be642b93ef02da000c37c83191b5e05b488891ac8fdb4a5414646f98d321494317936910ae4fbc0b686db00061be4343477980b20e3401c87791f460e7c2ac93f106f600cc8f647799ed246547b946f9880e0674217838d061a02f422b44cba7f236ec09e8f3886470c6c5ec400390ae0e349b4816d27de1a6400183270a4a10bc7f783231f463e22191c0f523de115a001c69900061492016c265238100162b886288007331434c862f26d2215c1c693ef02da1b6c2178323065a01641718005061e14347ce802d06c2000c2658f8305c61a143f9853b0abe48bc7b944cb8a1a0c3c9f7816d10ae4da43178699071a1b6c2178323065a0b8c7ce802d000601645ef8f9b099604d409f81490242040c6cb44cb8d320cb4171817902da0364187850d09961bd40d7921503123cd2265c5870a1a11f43bc84c115ca498c9f9400380b203647d1855b1f06048409a814f1e6e1fb40c38003035e1bd437c86bb0d524fc41cf8dad1b5236c411784caa7e336ec7c293fd1ed51fce16f87f3006900b602c8005071a0364187837b006600b401893f1024204d415c814f1e6e061c0d786f50d763da42d98fa29f3b016442b838d27de05b4187836f2802048415c85b31f4636d47ce83b51f353e8e7d1839f073a36f27d1cdbb07423e8aa00c50d1f0703e408187ed9e6e1fb409e813f1b751fb606c87ed1e6d3da66da8f691f0600e49fec1fd00e13cde6cb8f39073e3cda191c32317b31a1c2038bd890af4ff43428699198a01640b680d927de0c3c286847d10ae5014a00832d066225dc6cb8f3927f6500ea0386bca803143418780d927de331402c940510ae4ff4342816d28024fec35e830f0dee06bc0c49409063a500aa04d4091f1d500634c9401063a36baa00c32b17be365a42bccc527de0c3c286847d030e04ac02c816d01b25014a008856a7fb331402c93ef061e1434a0293fca81311f4a03c77b097d50160b681350242040c9fc8856a7fb1a6406c93ef02da331431786db0d0e0164187850d08fa4ff49fd86bd0dee1dec0d78189030e501425f91aca80b0c64a01cbdf1e694ff634c80d927de05b431786db0d0e0c3c286847d1b764ff40c49401835e1bd43bc84bea7ff0cec2108384a7fb36c418c8daea7f700e403953f9829204fc6cb485781b236ec79c8039030e04f442b81aea7ef02ec0678456a62710b498953f583ce361a9f9c9df013a2baa9f8c05b006a0d840f645c1836608942e053ef8d32462c29453ed809a07ac0f285dd0ab94fae29b85a10abd4fa60df827718554f9e05e91ce9813484c0fc810b181149260789248a7cb012c8a353e3809604929f0d3e114fe069c47f53e18352069448c4bcb872e2f2a2f7c5d10bdd4f7e03082b691d70adc4758061175d148613f81f88a03140429084dca35b05b47c74601a41218048d641ed80b607b24ddc6950f5d23ae15982b70326485a473c9bb11d612ac47349cd9386273425688ee937712e425989baa7bb0bd451053db88f2) (ReplayFast.packedGroup 6 0x59e7398f5302e23b4a010c20b018603042c3802102ce200c185809305ba0b6430d93c882cf008410588050186030416382e906061ac4087880505561c4c38f9153102d008601080c1018a02dc06182f304160064015830b02ce4e9414c81e50419059e0b3858727ba025426d847527b9059e04a84d90416008406080c5016e030c179832f0616025404981671eda406c80c84c9104e0ba442241678416008406080c5016e030c179832f045a0c2c0c8805f012a024404385fb1eea3dcc7308f7108460e8406b826902cd17ee10580c301820c2c1018021018a02dc1798d4d053e4082197c0c301820c2c049901d207a35347bc420b9136008406080c5016e030c2c382f3012200a400c8093005637bc3c9861b1142195c15c831d0bfa048410581e5041a203440b880b0fe2179408a8ed0841b080c1008fea8417024400c80930056095410681ea841310844334161a3e623520aec15d02c2470a0c6c1711ce902662c38859013217ec06180b70032473c14f8587138a233a04cc32f0b0e02640c6820b04110f4e6cd8db68417082c10680c3018202dc00c91cf061600ac00c81e5018607d406289c51746231440e88d7117620540ea85e51fed083604880930bba2862105c0c30182226c18142098bf6063604c80c30056161c61580c30182024c4508792813735dc04d8d73044a35e204dc2270452374204cc32f012a024404380930b0e026440d88b30fde231442888c3106208b4419884f05d236c46f88d7b1c1637dc6cf820b0412083406d84210676063407f83d30136470a418c0c301260b6444986851061230e19788c50cc6214406180930056161c0fa88c310660b7416c93a50c4e1894342881d2776157c2e888950396139488348c385d2377a459c32f103617ec06280c30bf24962427c0931be64d946da4831a1ee47ea40dcaef109e161c4188b9f0f5e03140618091012619f433f825b0bf2496446982eb0126206c45c88b3118520c62c38831173f024c16c93a50d0a19fc5cf484f8132213a5cfc0190056079466b4aef81322bbc42840998122024c6f780990bba0b8c12d4aef902a18b42c3830f173e20cc1748aee973f008406080c5016e030c1798c6b01260b749d282bd0c4e186c6ce8edc95df0c3c01080c1018a02dc06182f3057a40a242cc0b70042030406280c305e617e42bf432f865e216250cc2e104b50cbe19788ce9143186c82c48938afe024c16e8a1915dd21b672085491c990cbe63580c50186030401080b70032024c015858705e6473c4e2830b053e0cbc9ee886d0c36224c16e8b9f03d6373c73b486d8b0e4f7404a809127a64ff44368654865f031406080950c824f4c1974893812a186426e863f0122161c32e912110db21b433e8411277a0ee488c486d8be622e4436809511a6228446190db112522ce2f2906e90b321642fdd34b018603142fd88b29a9b0b246a688209167030c01581f5012a37940498dd91bda15a44594dd99bb216fc6f653fd818a030c8c953f98ace0e2a42cc859119d4fbe8f98384a7bb031406089bb0a1521662c3863f018a030c42c9192a7a3024c11682d9279319fc32a4def812637ba9d2c09305c20b626f7c2df05b1373e048809304aa206e40d88c3041220c26bbcd771b9e08bc6f75365859238229a5c0c3005630ac6f14caf8bb632ba923c59703b6491c92952e58bb615727e0c36f1f82330290dc6630b9e13c43cb52098b9a4d2a012c25d04be00946664b2189d613bc5064a6189d62982505c4e509de282a50bc4e509d6285a537c4eb09ca29ba568c2e12635137e26f8ad1164147562ee8375243546ee12e80ed014d448e29d81e1198141461759365273940ee08982aa90bf0bac42f939ca04f19ec2944c8d976232346ac4d5ba4ca1f0265fc6130d061a0404980911ff2096c04c4c8d87363512587c6130d0600ac049801901223fe489180989427038c0708cee9393085c16a49738c6e4822283c507093924ae49592e513911bfe08d86fe8efb076c3dd46ffa74a043c3be815502b6409c37f903b1ab61844305849d09e618ac31789730c5a2c1c0ed813120a20af4033812b14260b9c39a8b1c94271844305849d09e618ac317860f0c261a0c33d832d191a2c7439a8a1305aa4fa493b8b0f197d3236316843704ea4f1c18381e7191a14546274d5ba74a043c3be8155204e04ac6ad51118c5a18ac2d5503b825618ac3178aff1ab718dc6ad82b6985f0cb415e46ff8a1a18b431586ff0b661df49d28135204e31c45d88d450076037c1cf940300e51bfe9d2810f0efa0554828862b02b60af433d85250a5210bc0cd850d00ce04d4813838d0dfe444425f877b0d7a30bc6388bb10076037c0394c2f8c5a183c341867b0c5616ac617832d24163ef613a9276985f18b4307860b0c563ef413e91ba8efb4e94813860b0c224ff49d2877d0906182c3088c1b07764754681477da74a182c30893dd185e1df49e493a5204e14549f881511a2a34341de8c1b8c5a18ac2d9477da74a04d481393ef27f2325463f8151183640ec36f877d27a20e341de84bf0a2a32329fcd3a5204e182c30893f927fb475468a53f9a7fa231c9fc53fd8c5a01340f581b903ce1a0c3408fe91246096a9fcd3a5026a0e341dd93f102a2340c6868d070a2a106c25f913527e747243ba53f18c16184425153ef8c16)) (q (ReplayFast.packedGroup 6 0x393c72d918b0d5a39040ff859c9bb310bc07980711cb200846294bbb81e610bc71f80711776391c6d48c53a416390a5ddd18b01e610bc727806500e2393419a83911776394404a80d31c920c8c71f80e5056238ec0c3800b0852396c5e3c27f1c85002e00583829777393c7268391064638fc07280f3011e108472482b11c76061c428493f80e209841338d9f1c8d24f61d88e548fc31d9c3ee450981ce38fa1a3c38f178d01c60388e42867f04d404242b182a20212115c40108ad073e0708bd880e301c41158d6a80e3376419f82b11c7e037c71e81991c96314c05d80cd00e21adc35f87010d5230ac9f481b1036e39147208f450fbe073c723433f819a00f42f842b198a638ec1588e5b045635ac6ec87e11c7d0ac60668c2b045638fc6b58e3b027a0d1a115ce3f18a6060c05d80cd177a2eec5dc81f918564fa487b8567003a06c40e181c11c8a39048e780811c9e04d41c681311c7637940ce8e4b1c7a346416e82c9242e1b6436f816f0fde14248ff9275127a24fc3ef838708c208ac19f82b09bcb033461580bb003a473c098849e98a702ec0668de51c7637ac6298c2b003a35366a691ce9bd702ec06681351bb245346b54de581760334615801d1bca04d48e78dd91ad5379694c8e4f019a30ac00e80bb18a602049f48e45011a070c0fc81831cb610a413585f5071a38fc1de8e5301ce2142629cd6b0176033461581b71c8207f4723829f1ad639240fe8e47063a314c71f4b7f83324e3a1a3cd6b030606dc720803d1bca0d1c72581991c7e38ec68c80df16fd0d1e71f82e725060d1c72c4de59c8208049418e589bb730ac7214dd99caa052471f47e1a7d23914135808d019a30ac0db8e41038600740fc85e3030602ec3f08081071a393c214885101ce394c1de85f48fc335ac3f08dd18852393a629c3471cb235ac06f8e4b0306033402f90f727d207e47208e450ae6393c72d84291b361aec6ba8882868f35ac0668dd91bb6374472d8d6b01be392c0c180cf019a017c5de8bb924aa390401e852118564fa403885670af2391435d91851c9e366c62984271ca20d1c72b4ddb819a391c10ecd6b1c960c4413280df21ee39043f68223044a39140df821c9ba335ac06f8dd11c79376610085f09ba337440c18d6b0116393c2b4842907421a7494d8201036e39026e8c0cd04d639140df8c2a9b6f098c6db8e469b9f4fa47224dcda4aa39026e1c41b0ec647cc89a459d9c9a0cd42ce492984aa08940fe8928851f098c112828e9b6b03d46da8e529b6f03d47298db51c9e38fc0788d6b01ea394c06a8c449b6b106c7274b8f84c608943f68b8f24c136c620e911c9b53006404a80b70042394472c8081077a394c6bd8e4e9b3f019407880d29b3b062413287409b37023413491e699fb0d0c67e4d7b8e8a039c0b08763129e3952191c26104c6099c7228e430646396a61ece4703fa03a41338829051e0894722492d9c8a39047238255044a07fc4964ba7877a02123d3c0e300e91e3607484448e8b0e5c72a473787360e2621483888b3b15a4726886d07260a84961859c8dcb4b2404045f1a1ee39022f7c0e51c7d167e6bd876289ef3934221c40126250bbe0458e3c8527062c71f429184ce03a420d80630732366c177829303fe390c72091951c7e392c0c4829105420ccc006833b0e8a2e9c728851307ce4ccc72b42919b360bbc14981ff1c8238fc72191951c96062407482670522088c20d806323e6479c04686e51c890bbe17781ff1c8639048ca8e3f0622392a177cd9b0ad20e6413380e90836018c5dd828f1b3a0e143a891f30f4e1e343b1859d0b3e30f42f885ef0886111427492d90faa1f9c39b8cd123ce0bbc27b917c9b3b099c0748d9b051e15a41cc841b00c600341c4875123e61e9c3c6876323ce167c2f885ef0886111417784f709d21f626cdc5690732106c3878d7ba3e60e226bcc1511aef35ac6bac39f1ca935ce71e81851c7d35360a88e4899e34c8c67893029a97352c70b839b218d352e1c783951c55350e6d48ec499af25d4175893c946f080c0fe901293db27b41748a3698d72a1c1748a3093530bb417a89ea93430bb44f6499b9342266c17a89a893430bb417489a097f7051409f8eb6973f4e3447f41419f96370c0a08f3c962b27cc58a49e993e60bb49c584ab05ea27a24e6c141028e052475748e791ce2732488c11b12212bbe89d86a49433058c449c8931a21271631683d6929f106c28a83970889237664886ff17dd236e06b90f491a7014409348b980aa18b431788b89187016409348b986824a52459c0e3076211145fd807291271bfc5fe486797561bfc5bd48599052352c12e48519a16002c0088382909f40dc7f682011bb920ce7488d7504063a2a418d337206d209e8ab8dc0903b4d140f34815902a069c0d2894e902b23740d488da858f3c241638d88841b37ac40a820d1b9901fe079807e903728541748a6c902f249c4a848159bd607fc1008dda902703c4405c04f01012016078808483db0df401981ec90070074019837c8fe3046c8b347ef88da4a5a010c58710b20084409859111711ac60e58bec89ab046c26a44d98bb6136232bcd431ccd17ee1b48ce289b30dbc9de432f9d9230da16cc36918090b1e1018efa853308a41138eea841705bc98f409989d64af2010c0990042233a0c8ce631d7d) (q (ReplayFast.packedGroup 6 0x9f4725819703d21c2c3ed41e9811a17bc0058d6b00be367471f419784fe374472d4195807a07f403a86bf0d520a3a085c07d04ee391413f8e5b047a17bc0058d6b0216396410181951c822e2414785bf0e1e394435d8443189639320cac23d021639640058d6b040601a400281b7032a4f5c72683ad12b9065611e800b1ad6080c03e82771c8a09fc72d8e510b7e393c1d0895a8217393c0858195088639420cac07d04ee391413f8e5b0b7e042c068823d001635ac0cb81951c820a7410e4197801635ac0fe8e41032b06dc684410b801635ac7268395021601f413b8e45047a0a1486589291c81042e03e827f1cb610a413b80d1047a17bc0058d6b0ace07c40ca8e510456393401f8335072a042c62841959cb63914142800b1ad616fc085895b072a39346848e4104aa0894498410b801635ac0fe8e411a1239346f58e5480fb01a411e800b1ad601c40f48e530d42394472783e903d2394c03480710216395c217916501a63914010807d05e5042e0058d6b1aea108404781e91ca601a411e85ef001635ac149807d1cb6099c085869d015e159c01e8d3f1c81042e0058d6b000a01c40cb81951c9638ec08581330d6e04d403b4293847a002c6b580710042034c2188e5b0ad2099c6b987e483d301a411e807103d2396401080d30646393c148829303e90c8e72c8e4f0ace002c6b583b3047a0a4472d8437086a395c7288c0723e61d8c3ee8e3e83d308f40058d6b1c9e0c8c2b385731cb6099c1c981e907d307f42f841e98bde002c6b58275006e001c01f803d0f92393472087510ab606dc35492a703d10e4e0058d6b0d6e472439b43239c9e08f4142800b1ad601c469f8e41007a07f413a86bf0d5230f40fa82931eb508f611e8e4685e7396c2df880c84570edc115429d801635da11ece43047a01c4134c06904e20bca125d3e924aa097211ec0d1053a105c068800b1ad6017c1118323053e08f41258e451c8202340d98e49063a38fc72580df031209a436987071be50c8e068829f177a2ee45f38e4884eb0e6c3d34211807a05a63008074801709d42b38323001605a4723400b8646084472d800b1cb2008403280710726394c2188bc701a50e4e19182750ace393c1088e5b00163964010806500e2106c1cc8e4304fe034c21a859d1ca21d8c19d93ee864709d40058e5901e2391c0798e531c9e0e6420d85671736167c3c642758646390a0b4ce4f0422396c0058e59004238fc032807102d209d45e1829f1ca6034c728830f0a12106c1cc84370676395c1c2818b0a261d3c8f986f70ec606bc220813507d20e2e02791ce864708442908e5a8423002c72c82110ad2393a108ce43042220a4722800b1cb243bc8658e4704aa39040ff8225125d08460058e590bc6008403280050afe084402681b7006a14f42fa42118bc6002c2bf83231ca6462c4d793e904210cfe13391e68423002c72c83231ca6462c4368e411c9e10a47268393066a0e143a591ff01e600840388e45125a06cc9058271085a394414e822304210c8e72a8e4f001639641cc8509085238fc2cf894e8017393c0058e4706460e2c72985091c7e2e3c71d8e55001b106c0c3813f072e0cfc0068850867f04fc1cb8744801738fc6d4833f0016396a19fc38b1ca638fc0388bc31c9e35ec728400b987239340788e3f1b522fd419f8e4f0716394c72a83a3083e142471f8b8f1c76061c6bd8335001624fc24f4bf5987239341c58e531c7e393c6e18d7b1cae314c728493f9ca210cc49f438b971e03cc1de833f07152f0e21a82751b3d2e6e71f85151ca92e3e724800500e205440994745830e002a380c41b071e2e6a2cece3f083610dc72b87450a261e32149ce5b086a394421b8e570e8a0cec04780630a12105c0df8e4504c60a4c8e341b18d6e1c040d88e4b017a34fc72086bf0d5220a47228f451c7d06c605e8d3f1c82035403881f5105206c45c78e448af300f46f24577826a04cc6924575a196390a10ec03d0bde01d472186b700d21c040388cf51c8a4594721407d9cb2087472180bd00f908762188e5900e208721c5c59d093d0876721827f0ae63d6a085c10b1c8a0874727410b884a20a48e485670216393a10ec27d0676472438084250b7e087467a8e4127f234fa10ec4250676472472393f921dd05a607a8df0821b0874086807102d209d4183410d812a043210ec0691c8505a671f8e471c8605a46b58bc7027a08720b4ce3f1ad6390c5e3838b00e22f1c68c8e3d17ea05a21c5c12b082e01c42248bc30af2393c2108e511f06128a0b4c0b31b4213140b487d0821b39442108e4e800b001408693da82170cec1c540059bee001472382711c8500167278e430bde35346b5802f0212042c0028e3d0212042c705802f0aee07da002cbbd1772080c72c81f70aea00126a6cdf7017a006c6a647db8fb638fa715c4c5238937de6fb8e428aef2ee45de85771cb610a42b3808b0c8618a42b88e59074235cc34e4e0b9c8609846fbc02f185515de2bb93b69b63062c6d8493d8a1224f40394df38fbe38f26e1ce4f071a39546e187dc98a7025403884331be603c46294df388760f026f8c275246d37ae19a84290722159c1c292750d8200fc6f2ce3f1bb3037c0a4807297770e3c8fb421184d608422cece5501e610bc03280711776396401080d31bb22f1c7238e5901e6) (ReplayFast.packedGroup 6 0x12449d8810f080a0a0c4d485cd149a2acc5668637096a3f1a566c9f316e52ace5a98981248e2d42526ca4d05da2aca503c47519da334c26d810f0cfe4ec4602835915da1ebc98a83f505c20b8c5038acd1412278c96989fe959b0fd41718ae114ae2b7c9e181a915992b86155871d0f9e0fd423a85cd255a4ccc93d8ae099db4c5497590fa95db19fc17182e107ea161c23a8cd32762043c56a8a5b140d2b563208a1b1e9a128a52dc637240d281e5038a5b15aa33b45764cf598be09525e1c2ed14f52d1e8d38b5487eb11d426d8b4707ea0f9c24883612666324a432c2e305791c1e30d84a287eb2f0c17182e10b9e2d1c4328a391a3219fc67483e708aa1c1c1fa8afd19ea2a92383ca6919ea293a1fac70707ea0c1485d82eb19ea2ada1fac3f505251c1e3389341035214743cc87071635346633f8bc3162633a468c8a4f154a046c0d493c3156d3466254811b14f60aac38a872122a62d5a432c2e10cfe34644328a11147e12ac9d88a2690cb3464171867f10ca2c64548811b16ea4f0c0d493b116a921961718d250956324c27984ff14f62d5c08d886523d1349623a82e314d22c6c4b88d2505d613cc27f91e915fa1fac39f916c9a4b49ec6924d199a32173c6904d259f122c32690d227162534661f393c099fb2c1495c8b6299eb0d341494ced83524f0a635d2c5161126a64d48c6a968f0b8c2e98b47192613fc659ca8316ca2c145a18c878352046c95a4c558aa2466a5a3c67f2762324c27985d305c6334c0878b471686334c08782e315060b840d493c314592d1e2e98671150e2d1c0d482ab0e361bbc3ca818107f2146a629c11d023e00d2006c0e70019253e073894e8fdf18bc3f74c5189de321a1a3c41b068d1b9607886e4989702448d04c4581ae4fea61ec14d27c92fd601c8f3697e311b46d64be981de48ba5f3c62f25c52f663308e9290130e3c4044bc78b9a443231ac1bf2795017631a805c978719fc9d8413b81c2315209cc13b02712ef6270910e977713bc96044f989f2408a5dcc05722f101fe0a9807e80ab01541a0840506f50c8606d8e2286370c6c190427b84f631ca177c2ef1a960e7c1cb83911c290bbe1778bb907560e8c70e4bb9a17a0ec470842ef85de42fa13ec27d03f12e8e4b7859716051be637c8a1a97371c8c1594b8f8a8616aa5c4c63d05652cfe31f92591132083c8fd4aa98256129a4c3c1a9065d256e08f836b092924fe1ac8490927b14dc660492f8c8646ba496c64308da1272494c5df191d0bbe17790ce92131694500486d823613bc0bd485782ca2cfa428cb6b0bca2dba218c43108b5203608d8a6c8fcb023491047db89fe30c422185228f4f128c081937c8f471e8c6764751860a42223a5cfb11e8604f46ee47458a5a104a37cc46d198a124402c837b0062127437c84a28e6f45c4159470f8c6e311a385c1db220d1c1e39f939c8d9b1f9c3f587150e561cfc36682aa8da713cc64946cda73a1b2e0b593aa8d432f344f1469d8f5e0af2300d34f153e0d3c55f45f188363112191c3230a824564834442586ca3d620cac425032917be04b822705e117160178033265632bc1be45c182360454484459f8d323d1a213c4270a220e0c9f984be8b3b19fc292458b81ca0c4416485c08413023c10445798a06127a2bbc6c917460b522baccb7114514f602880a6821b043429e8595130d14f62c58b6287d3076c1f482ae8a433ea47d781fd1b811426026808289ef17342e24417a0be37b41008ff688270d4c36643e99ece153a1c9c47709450cfe33f91c0864700c400f812085e7113420a42ef9a960e9c70f419780d2065a14ec0f5223d050642b8140852713bc08d92ca846708cc36582a885231864659428fa2d61eda13bd359168d08f6209823b81de0292115c62f0d0d087620283e283d3039419f41b181ce2fc20cac3371a4104365548d31156902ae076823b1a6901f620180aa800b390c0ca8e3b000a01f46db8dce8017055415d4005800a393c0ca8e3b0016106c21484271ca6396c0868e56800b001472181b1032a38ec03e80d5001635ac8ca8e4103fa391c07a8e531c7e311472741b1832a38ec0058d6b036204f471f41b185de065471d807d1c7e061c06a800b1ad6017c6be40059c8600147238e4b001635ac92a8e41007a01f40ca8e3b1c7e04f407a8e530326035402f93e91c8a366c35d893c800b002c6b5800503fa06c472081b71c850016721800b1ad6001401e8e41036e01f4038c0bd185500160ca8e3b1c96064c0058d6b00be01f406a82ef000a01c42bb91a8836301f405e8dda832f06dc67e41959c86065c8e4807d032a03d4729800b1ad643bc2b38e4f1b6a2fa20cbce5500fa002c6b581951c861adc07a8e53076215e46e641959c86001403881331c9e04d4723807d01aa02f40058d6b032a1adc5ec85f0832b04d4723807d01aa02f40058d6b239239246bc90f701ee23547208e5103fa2f640d88567209a13da085c03f074e1e9a03ece43047a17bc0058d6b00be01f4130827f04ee396c722808d0216394c20f8e4f07360a440ca8e591c8206dc0cb85671a1235cc5dd8e4c832f002c6b5823d0bde01f413b8e450216394c727839b032a432c720410b80fa09dc722827f1cb608f42f7800b1ad6042c1c681951c82065c1018e59076e393c72a8e4d1bd615d20cbc2771c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68408882088227018c08d811311fa068c10441a5822a046c48240fb85c20b8c182859d0a0a140c33f852905c2017409182e30cae02441ee824504a2093407781a501a6098426d827f01f63b8c7678f1d1d763ccc77b8f291e1a01840d981aa81f703ec0b58fcf1fbe3efc7f382c90b7e045447b40fb9ec63ce47cf8f851f4a04dc07d44db9e0e3ddc0b58fb6834b048c0348f7f1e0d057e33f852500ba0b84171867f044614a40af84db034a244c0b28551180a048c4888ece8aa3244c272924322161b545f48f9f1b7635bc32b8e7100b2048407c81031e721f4436c86c50f82132e1f99166834b069408a8a7702ca3b3c091846d09222fc436a81210206132a26dc15f05c201741718f6302ca29dc174860482bf19fc294805d05c21414171822313ea23ec50f81a5022a3d8c771815f024611b4248910b0daa2fa47ef8dc91d06035c01c84db0aa20f3451e4605860a3f3a2a8c83b106e20d4504806d04c2112226dc4211fb5123627292f502f508fe0798ba6846344c4415420b822a046c487405d8cfe4ec4105805d047e2894118420b80ba0b8c170823f0416123411886930c8629ec176866108ea136c51192ed09e227fc24892ff069619b451044db9286136c15593c30e2605bc9ec44db82ee05cc42f405d85c60b8411f820b091a08c434986430c6201745158a7f169a250c1748ad7179a2a9c2c7920702ee322a02ec48d05c60b843218475047e082c31882310d261b344f6855109d64bb442d8605173e3314248810f09b6047408f834b240e4ea402e8587273e26a2366c6cd13ea13ac33392ec8d9b0c140d48c6101311a4e3498b59152a290c27581a914c91a4e3498a2914fa1b4c36646938cc213ac9ae4231891a18c410582e305c208fc3c8823109d622043698692910319844f989e91a4d1e46171820b05c208fc11886610f221354506479185c20b8c105823f0462198426a848d05c6082c170823f0c8608c457f8afb1f1225aa246c20b05c60b8411f848d11fe08c6440823114561e44580423191ea199c27587970e76328c5368a15149208c2488c115122123fe246820b05c60b8411f895514c24f84669810f11fe29e451582ab15031c5439d82e9062929e627585ff097249cc47d48ff94fe23fc27584b90bfd298617182e1047e082c87d847509ae12343418679198a047408f8c550922043c9d481c7037a298453f89f509d649ca532c66705d22e12530c2e114c228ac33382ab05d2459c3898715241e1cec166816f0629298617184eb03524bd40c0809704aa0a1498082bd18b925565ac8a4309d6250e3338954891b11d426b820b05c60b8411f848d1286298453284f3130d299627986cd1451298653e8a258cc213ac4aac6ab22b64b824a1c2e305c2082c56f448d8cc20b8c11f86851286289453086ab22b61dbc4aa92030b0e29a408d848d055a0d2c0e585490aca2a0a4aac2e3128628944aa84ab14d1289696f895509d6198411f916692ab0b8c53d894392aa13ac23a84d709e628948f482eb12861f9c3f587150e7e0aac0b58314944b0b84513495588ea135c11f84f305da1f624a1d1e924b64eaa49dc475094122065218b1d0f23199c26a46cb81b2027a105d36b05c60b8411f820b0d9619fc3c88881142a0b8433f8791164208fc33086730e7e0b8c4f292db1419220636589f10cfe1e443658b2108ea135408d92f50cc2282451582ab03521c6c95581810f2a0fdc44084d68d9719fc333879126621f543399167241e1cfc26a86cb14d11e4623a8ad48d9708c43658a4884634e7440d83148417190433f865505c60b8411f8cb314ca1684649936b09e64ebc10582311506255c38581db25ce2982118ca8112aa2b6453c420b8b0e2d4c9d7820b0d9a28b2105c231041606a4275870b170a0bac4a1420b9302289438581db05d6082c9024231846248244c14231835213ac5c282310f221c2c8dc82eb074624ea5a9cb65275e13546928b53130a2c040ed92e69a4b13ac385899895b313ac3854a658cfe4dac320847515aa127427990fb07924ebc6928a6509aa29b2532ca61275e19cc38e8a6515b22a32532d3c514c934969d78d24996719fc9b586d30f5e161c6748bcd1965254e4a9895925aa2552530c4ef14c132ce9d78cb31a4a255c9048a8c9a4b135450886cd163534668e783c4968f2d542568b1895bf2d1c5488b75147e2b7c58c4b5181b601b256fc11b278529260d48b0089f310ac27c4a07a5ea21b247aca151776290a1fac11b022a23d211fca0705c20b8c11f89f126d60fd439ac11b14210fd651392d3148108fe1718a0707ea2d44549823f05ea294c649811b09e60a3e14782aa847f0b8c5a88a9305ea11d411f861723f21cd424e423f940e0b84171830515be2d4454982f50cfe4dac68c8685149233a41b282bd0ac617cc11f908b20ce16e45464a49940e0b84171830516a22a4c17a936b08ea2924320849d09461cd6279812b0e693466171867f0c8649a488b8a49857a29248444ced825e47e25a8cc9309e61b3427f8b5116ad1b363668c3696a30ba464984f3140e2b3458d8aed8352046c3574adf85c62b7a507d3c5141d2b7e56f8ae196e217345b24adf95661b4c566cc37249a1fa2503c4750cfe2b545034ab3950629362e68a8c940f0b8c15e8a0705c60b8498a867f21f60c145e68475198a) (ReplayFast.packedGroup 6 0x12607c820905d201240e7805d04a20aac389871521da1c7c907873b21ca0b344088857278649f461b8cc724be10ac135813f2729094607c82470411093633f87e7270247a2123c2e905561c4c38f873884731c4c29290ed26e5073e0e780f900ba082411c897d02ca218c396915b05564f140878cc512e908e617489bb03421c8476f8b3d02ca218c3dd872d03b6456c15593c5021e331458485a11621068638a872b05560b340878165198a0682104c1cf05c229020e7c67f27022b3407c41b3827e36020d5c16502362bd20d2c3152456494a0d0c11b15ed05e62e6926282bb03cc8e740f985c60b8407c867f00ba0444662810f044605e40ae82ab0e261c7490787cf03420694155871d0f9e1c4c8b0925314ee059429284f3099e180c90341a193ea494c4d3415d85c619fc170805d01f2044411181a1134e3314087817924860aac8b3871321da05744f585950ba61a844f041a185c60b8402e80f9198a043c33f811105561c4c90781a1034b29d454a816513e60b320d0c0f9198a043c33f82e305c20174088817905561c4c876924322ce05740d08bcd1506165c2e9894a834306842cb859b149506864a4895082bb00842c3815d0cfe19e417180f902223014662868505b24e7c2af8361107a314c12389f70a120b143f7852503ee13cc418895282bb19fc171805d01f20444662810f02ba05e60d0817909ca13c452a8bcd25f2291c2ca8a7082f313940bc41a189ca29d20bcca7502bf4dc4903415d82ba03e430b8c050cfe0b8c170805d022233145f8815f02f246747a6852917d2365c2d58ea51f9a05b47c841798c2e469464c810323f1057e1a2802b018603140108821108a215442388490a8217f40b285e50aaa3e9a0aec0f905c60b8402e8cc50a6e490c0878ab322cd04462368ad481f303e42ce40ff82ca046c50340fba73e4cfa07cc04900ba0b8417184f301f229cc09192430cfe03ec4f288fd02ca139408a80ff14d612ec1559167148a1c4c38d82b522c21bbc52984d107e605fa07fc1150cfe26ec7f7848d029204fc2948d831d5a03cc1de82b081f703fc4f840f9826a0174170924309e60124171811101f6219407c89e7141627949e2863b08c21c4c87691610c12133434785bd13dd03e628680f881ff046c07f40f98c8a0bd40ae8a5f108220fc4a684c109ca05943bb80f90f7611a423381d9039a1a7a0aec2f502360a3a07dc4f30cfe04441828f5113e203ec53a8a5f05ea046c43740fb89ca05947c3938b08c2133c08d80fa822327d453b8a6d101a03fe23084e101fb059426780fb99721e0a07cd163059901ae1708734809319fc294833f00d6012407a867f0a4a140c1348f76809303ec170806b1f0a0b8c1828f931f1e4e84132813500ba0b8c33f869d01f236ec5df81530092195a07cc2e3057a1a0c33c867f0d0a088c07087ed1ed63ddc12990f704fe432c0db80bd01a2169492c845703d6007c02d928e80d719fc292815d00d63a8c07d811100d619fc0af815902b604bc469406b82ba140c282808b022203ec09a805d01fe017c07e806b1d063b8c1ee824504a209344698be91fbe3efc7d58fc301f23f5c0d9803d1a1e073a035c50d01f61414281815d01fe03f409a82e105c6088c0c280df02f201ac72e82590db247ac8ff86f5035e068474e8239048e3a5c74481b30fbe3a3c75382710611068617082e306220c14753406b81f603fc035815d0a1a141428180fd02f2055402f8111026a017417082e3044602441ee824504a209344698be901de008c07c80d304c206940d0830500be022c7a790b920da403c8598259066e06cc01e8bae834b022c832900320fa41ec7a481b315de09620d0c0df030a0c440d787ed0dea3d048f5825882f30b84171814f060a001478e824504a209347868ef71e2207f42c540fd80d6017417082e3021e03f401d815500ce08b4182816b01163f6c7e7818f1d06017c1ee824504a209345f480ef01a609847ef8fbf1f563f0c7eb8337084206cc07091c281ff03ec0ae80ff02f205ac6e481511e7d05e608780fb0cfe04ac0aa865702bf310c15a8fe881ff04d402e815f04b244ec07f817902a635fc12282511bea06cc6ea4179800a09141288f0d03663bda07fc15f01fe018404581a102a605e20d0cd7f07ba09445f48e271baa1a9470b41798116195c1ee825117d23ca477b86a51e45057608880fb044635940b6815c82bf057c0a781531b49057e75d81511b29057604b8657026a053c0a98f3f1b92096436c913b0d8a1af43e08c4507ce0e340ae8fd7072a3f6a0aed1511185044607d82e3180a2fa40888f4d1cd23e3a088ccc50222054c7c78c05198a04440a98be91d4633140a98d648227035c893411182b219fc2368ad5057903ee02e867f0446057c33080fb17e233146028121021e03e408181111e7214a488586d517d23e7c6dd8e711ec600e43e881790db21b1426586ca822303ec171867f180a14a45f4846d15aa0afc73440fb80ba19fc11181230b3a141428180fb00ce04447678f270116018c29486571dc60f741228251049a2fa40c28f291e1a3bdc7888f2308420cec13181b3008e03940ae848682230b841fa81a502ca3e6c03182e107ea06940b287f702460b8c33f85290cae0f741228251049a03bc06982611ec63e7c7c28f811ed6039402281b30226)) (q (ReplayFast.packedGroup 6 0x174c332870a819722a4063806700ca055408782bd0196203c45a852d07d1032e2d280ca8aaf161c106880e8aa311f49ea414180ce01940a0430b80ce01940ac40c78192212c063830b00d2234417690288197032c06480690c7e464a2a7c1fd1bd11506312861b0c42189c2c0934726a914764fd843f140914662d383690caa19f467144fb8c5a19ac9889244891f18bc082848f177113e629d81b70abd0e066a883810b850646025808082cf059c0c844db89b605c40b68ee089b700140b58e8082cf059c0ba816b1cbd133e2608d14899b07bc8ec44c18982132e9ba8aab0b362622260cab518b2265a246c2251d090fd602681b707ea01c2243c9df05122a4a234c2e105a9119e14489dc88470cd423343f5a196108c1fa446780c610a48fa4423a1960134211445ba37a096a222c4ab12e10fd61fa81b7009a07ac29b93ec884706dc8e842f38bbe0bca209c4ef09e22afa1fac3bb07e90fee541936d15210fd610781b7219601340f585570be90fce20f844487e301340f5417f97ee03440bf43dd9ada230c2b143d780a607aa1a2d3c516090cfe330866714850cde277811b17d90c862d3865a862f13c42758ad2861310d41ef42d18176033c22d406b8a5a076c03542cd85be0b5215fc661220d01c60388080856319042d54299883e48ea147c299000909a6182931719b9094689e8258848f016c1eb41df811a098c8f3417f81ea116a0bdc67d0a5104464288b7481ff13b41a987a1082501ae2c6854e80bb4bfc3118cc080930124004805d00d609a417080ff145204440ef810f02fd044659281650236094207fc00900ba01ac59d80ff02ca0024035912c81ff03fc08d82690352281a07fc0ff0222331408782e100d600241238268822301ac004805d167605ec13440ff80122c64035c2690092017417082e30cfe1a14111811110f601ac14780ff142209a4035817b051d03fe0d480ff0236118415881a90cca19049e2871b0e3a1c5437787710ce61cec0c0886d1056122c18b809701b612a41a5804307f63d4432a809f11b61b1c8f58259057e0b340a781531b310b366c681511b090afe09188f31b0a08fc20a42b1835204d408a812305763b62147c67f02220174579806b04d206a402e82e1143a2a049e241a389523b8a035c05d009219fc170806b022221ec1348223164619fc0888a2702ca068c0e78afa83470594230811b01fe4f140d187130e36458490786ef0ee231a426793ab18a2122c21183f100861b2c27d87890d8509a602482e314f609a402e82e314e509a6004826905c62a42134c67f05c60a3c17182e104d227c40b280ff278a14449a9871284d3046c1184117834e12b408b41cf90c621e476f406b85c6002403581cf1521091e9698a4283bf09a459241cf839e0124004805d00d6088c89782ab0e261c6c90786ef03be059459d41dfa75647f45ac41cf801201ac08d87ff163105fe6628afe80d7012402e82e30cfe1a1403581df048e05fc134810f0236331457e82e3009201ac0ef867f048e1a1402e817b02ff190c32a85a102ca139451981cf05561c4c38d91610dde228c0bf809714f63d44288932d0f6a134422f83c914d23d3437c84a122261042123c06b05c619fc12382b1039f043c0e742b184620a3e0888a68848f01ac0ef824704d30594128c2ab0e26483c431424780d6077c0b280490cfe043c08d8cc5048e1ebc2d0896b05d21df457c424780d6077c0bdc165035205ea0efc67f0c8619542d0806b09ca19941708945145a1c2c2e68a3882f70ba4394886280d70174171806b14e5052e25b814a80d7012433f82e100ba1ebc2d08b23165606a450e897903b64eca004c00903be01ac0bd84b523be166c1718956801301ac123800883bf0024035824702f601ac024805d05c629bc0ef92bb149e29a40358009009201741718a6f179a0aac38d86ef0e264584333916705c618dc7e3825114e2295c0b288a302fe14441f984d084a3174c52c41df809201741718a6f02f6002403581df05b2293a0efd2bb14be0aac38d87710dde1c4c90791610cce459c1348165114618dc1688fc704a21444268417b80920b8c53d806b00120aac389920f009201744318165164500261708049144e0b840bd805d00d6012450b81df001212ac5084009835200220efc17b00ba0b840248a1700d60b8c95d89e482f70b8c17089f100ba0b840248a1700d606a41478009a47a0b841588009252218cc52040098bfe06a435782650a8e07fc155871b0dde1e540bd818118da146428e818f083a0fe4190800903bd0ac60d486af04ca17fc17082230c9a2b1c3e287cd0dd21e540bd81810a3214740c7804101b610741fc882d00d90a3e25a806b051e26cc8b6428f88da01741708049142e490c158828f25d90ac617689fc851f0b845e682d9145a0b842e98a0484d312ac41542518b76299a126c5a323f503e658985cf157d01ae0878cc501f201aa104c5310ad9073e662811b14d103e608d82e301f21ffc53440f985d218dc07c81ab8e6e0c5207cc2e901f21cac0b582cc83430af40ab40f985d209a2024c05d0a1a03e40e7820905d201240d581a1049a1cac12882cc834306ac17481a104d31c8439c42518c6e45240b2816b022a414419784f91f2906ae0878cc50cfe06ac08d8b1c83570ba429284f3186e1f9c39581ab0599) (ReplayFast.packedGroup 6 0x19943318b290b122cba0c6cdaf151606347aa473788c23ad21bac6450e6d07961ba81e48fb3190c3ddc46d0f4e331239dca5d05d2282223bc03108ee4df21e7c643079d116e33480210b0e11d42a092a508b63b5a39bc4ef09e2451239ac58f0b0e1cdc3ec85e309e624ba2c7c735101a0ba42c747378c66462439ac9390b2e26a213bc80d04ee20840d484ab243e163e4a385971461132e99c85ba8977190c44c445b825e1b621d4c6610cc649fc3ef431f8b1e12ec39b8645063e0af42c385371f3a132c9cf802123aa11cc2ee855d2772201c28480b50c86005c662431f8996161c25d8737273e008429b91d508e617749dc8f9d10ee0ea422d87350042132c25d87370bba161c9cf85371f3a4ee48ea847308b60c7c33587ba88b718bc32288071d8e0b0428480b4863f12ec17184bb0e6e161c29b8f9d0396132c43b83a901720aa438e8673063e161c25d87370a6e3e740e582a90e3a1f3c38990ed075218dc26591d5273e00842ee93b908e621dc31786450e7623c4160850905ea02d434885e308b51cee01088d08e6f0ea4322873689770ea42c384cb0c8a1cdc43b84bb115202e42368c050fb61cec97648f58c6e4b747e348f389e22a6a25dc3a9099622a42c386450e6e21dc39a80b926b90ea626580210b0e166c2ca83a911ea12ec4c485dd273e4ee446888e08457177c11544fb89e2139456443a98b2a166c2658021075213ec4c443a9a75e23d41d783a90b2a166c265858711e625941ff893289f714dc321846d17e230141b084fa91eb132c3ff922491e7262443bc53710ed116e321937f24aa43c422d80bd257d1df6317877c91a31bd4662485f89ca2b12265c4cb0a6e234442f8a9f099614dc468858710be3e740e588f3149e0aa4389871f0e720bb455b48f3899614dc468858710be14dc2ee855d06960b8c277811b244e4f14938871b0d321dc4245846121fa19a4551485f8b0e3e740e5859b10be3ae2468c8d1153e23442cd897091e327e488288f091a3232c45484ef01721fc2465c4af244d22d6091800491532ac42e889ac9147072c75c488f8e261c7c8a9488d869a2b6a440c35f25c920ee41d88988b2325c42c88b0c90fb255c2c88a8890f321e42c88ae690f32da42e78ae290ef0dbc972486f8bba3b1a436c6610cc62dc2434c91726a22bf2432c36526cd1406618850107bd217e25789708ac31584311849090b7216c222c44513052106420883690b716445a584ab161903ee2ee80fa90af18142b248558b22212e5a58bbb161921263318994906f20dc4b848419082164458684e71695211e1388c189083260c2738970907f439c4994837a582260a41ac0bd01a211622c7c58f12ba1644557458f8b36163c4c7431f96e2173c575431986320c7a24ac4950b222ccc5889181123d12564ba88e3230225f21bac01b06ea20fc2c393b90c5a00842ae86230c3a185c24a48319062003a276c4ed106e139c274859112bd13b6420883509da16445674845817a029a420cafb0b2225aa41fc0210b0e15942af83750d9520f61b78cdf25fd20ee1fa83c4906f139c2748aba88673194219912882af055c0ac804b251120d627384ed12c520c621c9238905b36b401a482192ea165c584480f803607ec68c480d92b2165c543437188e211cc37a8371092d201e37a84928ffb095c1eb825a8ff3166c2ca898c8fef2ae45d144958e5212523f7c5bd0a511fb634f832c81fb139407e47e79a2631ba3efc6610cc62d823e8cb0509de2d0c32284ab19f91cde26087368f8338cc82d8a37146a41fa39bc58b0f8a1c5439b8aaa8f771a3c3f747738ee60aaa3d0c2f521da1e843db47b589ea474a3d0c4f318c91e260b284e50f111e7608d92068f2313fc6a947898faa483c3dc458b8c6e1922269c58b155505f60be84d28f070d2c8ee477d88da1b623bbc47309251cee27284f1152d1cde8f2895c8e6b13c42758a988e5b02f460e448f8696154a1e8c3d104ad01ae7b3806a802f005c24744fb802e13ea394c01717711bd600b8c5284d3005c13440fb802e03ea2e2c0170b8914fe00b853e8db3005c9ad46d3802e46b2366c01715a11b2e00b8c988d5f005c92246a1802e4c7234fc017278d1a7600b8be68d27005c9d44449802e1122347c017262d19b600b931a8c9b005c43b4625802e32ba302c01718ed180e00b8ccc8bff005c68d45fd802e1e722e1c017178116fe00b8bd0860f005c18340d3802e034a2dec01721e500d600b803488e7005c23945bb802e43aa2cec5cd1561162e2ea89ac8aaf177c09445519902240a1c0c3cd07010d562558c3a8193433486284c91f3102e63308ab680d32a8454e8aac80cf1994880406586ba1242011c0f52415005e1aa801701720324640802323560494033806500d23acc9d34355819202e464087fc86170cd41aa429f821e481a064c80f01924d0a0a0c115240d03260a082c11f16043c14f88cb175218dc32485870b2e0324454429f82824f541604141861605043fe406980d23acc78340c7904e05d441940b9818e02e415d40cb89ce1fe205cd3430aa221f405c80c70aae032205cd15501710326032888c8173032c2a880c901720a7c2c5806900ca083444688068b17032c06385578b4e0af2065c55110fa2f3406480b900d2019414f855727aa22a4065834b0f5a203c434888f09e2))) (q (q (ReplayFast.packedGroup 6 0x198c35284130eba1c3a3d5c10f0c6e002490344818cc617342408d2a8ebb4f1407c47398c8a16c239acfe91872097a240c481188d10962128c4685470b847fc82a30de91be69e28a6886e31364891837125fd1ad69e28a628d630b84151454b8cc614bc2a586afa6161822151c2a30432450a31ac5db23e23d620e9c6370cc6311a022c00902821a9431b86490f8a1c5431a40158c6e19243e28715055625cc02287c30e3e4f7c3d586630b9a14bc6688d2b03a639f438787bf2076139400a4141801218dc0a046a580121a8631b937b0c911a7610c844c8ce32c0c8f2896e8cdf176c1af939a8c6b4f14486462598da227a2fdd0610db117c69f482568bdf0974945825e8b8b046c08a890c8b2f17cc85445918ba226921f9c3951c0903a607483f2892b00ac24a444f81ce113a2c7c0df0be116262ba86248aff168c99744bb8b4612ea2bac5391101040633c867704be040412e45618cce15d22a2c05f235113ee33586ae89ef190437c429984ce0a62276c5a1167d137e33184f689ab0a142f74495803a171222dc0e51b3906c60c581b0889f106c5e5444da6321a82222c0930182030c96744338bb6157a212c4df1aa24bcc97743fba25210cc1ef43a980b20dfa1bac009188d0c5e73e8b0485b7002438741b5905633540b58bbc82f719f433f825681a7230466888aa8013034c2c381b5063e00240bd831f0c6e13ec9e7866f0ce212520f2c4f110bd034e18f81b50012161c069817b86c60efa069c6450012034c18f81b526d2161c0bd83fb10da18dc6ab85890f2e1c840f2417b82f617ea0dac1b505b613bc2c842db836a034c18f86450b0e365c2c893c50e3a0b6c432887885b721b433941b5863e0b6c9348413063e0b6c29b92690b0e21b40da897101f219cc38e82a92606072c7ce89c0836b135493481b515c90b6e16d86710cde18d42cb84ef12e10b6e16d8597132225c433185cd0fe10b6e069831f0c8a2c145ae93c50cc613543898d570e3e066c1fd81e596ca0bb439c41d188ea13fc93d419b8d320ad2069c19b03a2034c16c831e81a7066c0e8831f089e0b6c0698869033607443168009063e161c41b81b508b62b9459c83a903aa0dd2069c2db0336074418f86371d72192c0e587c5049a172c069879683370c7c0cd827683a30c7c0e88bcd1aae07440f2886d0c6e1aac8ad82a90a8a13b20f2c1d126be2d720e8c7d10b2e20da0cdcbcd062d00260cd831f03a20d942c392e50a7610942ed800903ca066c18f81d1089a113a1d4c3a916264b045a743a9a20e4ca45dd930c83a3066c18f81d107524f3c27d43ff89e213944b043fd89de13c455e43a9882607460cd81d100122b94436831f06d2161c6648561021e1ac20e8c31f00120ea421d8ae510da19cc38e87bd0eba1f5438f850d0c6e0e34693916705524f7c08a93c52076270443f8abf097e07441ff809d0ef61a941fe43a990da2b9469386730e3a4f144e0930308890dd63f889c0833718dc1d4831f03362f341d486370336002497d8375092b16242788ada86eb0ea431b819b00124bec21d9167021e4bec24b858906962b6c1ff89d08337002497d819b0c6a0dd42cb92d71265066e18f844d0afe09dc0cd444b8cc22122004c31f001212542c385dd0bf6113443681b510f213542c84009892a0c7c225844d00121a6417180210d3a11b48e093b10d3e0cc47a68ed70b1d1a761d4831f092a11346ab86350b2e13544b8463589aa2c122c7c8071aae13ec97645898b2e26444b2852f09e213b635a92ec892b0c7c2c38495036a0b6416d4495863e13b45e688350c8a48fc24a8d968aff1f442cb844489db1f442cb8277106d125632185870bea4b442bf86230c3a43c2227d26905b72154420427789de13ac57e40d38cc63482004c31f0c8a161c06980090bbe113413b883d1b2d09de18f858704ee109442d88a284ef212c2c487d083372034637400981a60c7c32285870012365c2ee85fa8013034c31b86450b0e365c15e88790bba066c13b8413001109de61884ff088649b42ae400981a619146cb85dd0b0e2ce4339871d00120d2c772856480130c7c32280d31b2e177431682bd0012161c13b83b90aba341488a926c84ef1914069887d16721f5438f831f0b0e365c9cf85dd0c5a0af40048637016a445413b8495093e04ac66342778042161c0ad87511ada215a0cdc87909da216c3f340d381a600842c3846d0c8624b425184a7085e066c9ab8cc517e230143ec811d1eba1a72069c645057a0c7c2c38009036a09dc22385df089a113c069869b060a163c68090e284ef161c18f81b50c860b6c13b84530896203c9be8623261217d213bc58704ee06d69cf8537036a12ea16dc31f026a191415e8567071a161c1d48d5706ea09dc28684530896034c182858f0e6a19cc842871d05b60ee4841904d0e9e1dec25f848305550b6e1e2904f03f6230c74f8f1302e23e1a13bc0090b0e20d413b923f05b615fc9ab863518551d460ad810302b1034e2c384a701a64a643a840d385c200842c393571392034a406c64519fa151c75c47f7892624fc37a45bba78a2c5a2a0c9a113d90b6e16d84a78c26150216dc643275a0b6c10c85bb094e06660cc82d68ea34d542bf93e905b51cd62c7875084ef0dd432282bd0752163c182908904ee1cd43fb84ab256626042cb8b40900f) (ReplayFast.packedGroup 6 0x128c24f8475228109be12e825f04de34b24cfc3bb277d26562d08f9c89b313645414993a59a26f24c2c009242126062ed922c80d701ac8f2497d83ba2f4a4bdc6430f4d25d624c849b037906ce01f807323de037c7da4139975a27340d98139028a36620d9c9cd0366361249cc939272125ae0688c20847f08fc84c4969a7d243bc12a475d80361d721b7c36f1eb1259e7e081d2886f10dc2c2496393120a244e8423d847a115226dc4db1ec2136c79d8ecc92c34e7c01a81e30b11257e2ee853b03c2158a4acc1bd12312556334855692a733548b7882a92a30dbc31a494b8452418a2c8c5911519252608d8b08928f45740c049458236270a4a1c5d5139d24fe0ed92a091b307740ed8932851f0014147822f1e151f3e0ee81db11b11efe3e787be926b19f4342833092632d542748ae8925f12c48df491f8a5a2e4a222cb55088a2ad248cc1c7101d201e27884e5100d0c2e983830a91c73fa435682f381e61052051c0a306ce0bca239c4730fed20ee027837c8fe349945fa47a18fe24c922f7c3c10b65152e2d98d5c82f300cc9184013802600520b9c52d21d1004e004801312e6076c4cc4013a4a61f1441d854b03a6177c38a8173002618bc2cf817925c217ba009c83b0b9a494c3e2852f0e2a18cc00988e282e718cc41d8d2b0696152c92981d30b9a1f1439587150f8619849318e7d09d605cc48c87a10bdd2466171869921f212420b9ca110f7205cc155483ba4a61f1438a91e51321152e2a192fb254620ec92987c50e2a1e6c3e186330a96239241dd2a324a61f1438a91e5126117be27284eb164513660d48b4285cb01241724221844217ba238c36f09b10196238806485230a4428c45a38b4620ea0bec4e502f9245e0738db0922712bc1ae490f83aa2742482c7c50e2a0d1247fcd57188d23f62798aa891f726ac4e848f792560aa2110c051044123c641084af09011eb62de93688c8f049c0ad43fba1f61eb41a083fa882704141ee429f8c6e002414f8cd286bb046c6a48ba90c8d074e352841300120d7458980f903a51dce08d877291cb4f144e048e3a78a25c2464c5a3135d22a68058e0303fa41ca3d0ca270f422d5a089cd5b0225228e7f48c3904a922660ea89728fe312ac3f84221901e14f405e82208f13335c4a642158d320852280c6990a01119e233899683eb1e244c841c383861b2c06181f4911b024c04880b70186446a1f2ca8f07ca096a440c83517ed21f64b3809d1269119e2338a90879b2b7459683cd16bd21e61af863490ef06f4607486390c62622432c4f109ca2b2a3f7c2950fdd218e2e9896490bf139427789688ac32dbc2e68b62869f13942b04069869e01a21a9c35315d1216e4e1809d1581215e7358dbf000909d601e827490ab0a3c774484b87761242424c4ef09ca26e2420ca2d0baa267a41ec9a50baa2a0a3f4cbc30fd106660cc8cdc906f31cc8a147d78fae2772419c3b70a51209e17a82ed13c5208658d924b16251fa651582e914fd1a4631d869117361fa2407d1bb04ad0d3e1a7880f160d206e40d82ed2715203e1a6835115b90d3e1a783511581203634a8658900f13ac56147f582923f323f8c4b312311f9e5a3892486a70d4c58c47d78baa2d8a3eac88d160917a63348677001e3d742f4411792ea251c4c288e3022e25f20c2c1850db51f4648d83511219122e24589928b7713247144027a732009c6b885ba818f031c16347cfa3b63c841ca8f248f7f475c6c9479d91ca270c25888ee8f1317344c4475d80620df239fc983087e2592387c3e3001e472c8cc92be8ce3490c5b98a3b0f122cda26cc49109b211ca240c481156118666f183911bc1153e812854f1fe507b62ad81ec8c0f3fb47468229202d179e2f38de88bd3105463d45e7a08a0e5482541af81be06ba2ddc0271c35132e31186190995000e41380031065165e3ac8753071e1d522a2c0f30109122e4b383cd12f512069288ab6888b10fc57443fd81a248321b8c1110b2d0ce62368cc50c821e9a18bc4ef09ca2bc2022c1fd0a89005600a800912e601140ea8637240e1a9408d896e808b00540048637008a481c087811b198a26fa0d2c09301223b6a022c1a5002a18dc0228009062e0dc492b9206862f005418ac6370012192490387c50e2a1a9408d8670834b18dc00486490f8a1c5400a86a507fa4f1407c8637001219243e287150b761c3a0b7c607091500560228481002a1d7497c8135001205ba00ac01525f618dc00486490f8a198c38786a1062e13bc19c89c0802b00240228135090200543ae92f902df05bc31b879c82df18dc32487cf0e7e1f0c38f90ed0f8a1c5443f8b1b05da4dbc0d2927d198e17a481d85e70fe9005600a86370902002432487c50e2a198c1ae816f0e1e4de48c3416f8c6e19243e7873f0f8a1cac3508a1110c605bc18a4015802a0d7631b80090f390a8e38a93c4802b1d7424080090cc6011415191870e1e18dc00486490f9e1cfc3e28715055605dc00a88c916110a8e024846d092636b4602844506ba1a3c1514315862a232440d46f98126024412e46b58fae16e416544858fb63012240c75d0012120497c86370c921f1438a86f88903002431b86490f8a1c5435086b51a5629a43df8481090a48923dfc6630c6e192462387c50b9a1c5435a47bd8a6217942b6475d8c6e002432487c50e2a)) (q (ReplayFast.packedGroup 6 0x40d4050850f20650286050823681d347cc1c440a1a05a40d40509035205e0cec7d8818b01da407c03182492062107413580d501d2405c3bf81de81d340bc07680eb049240c405e80e902160904639410b9bba294413a8fec81d30cec1249031083a09ac8e640a181da407c1249031083a09ac06a80a10d6e1b048e4876702161104074833307ce0c2481c40a181da407c1249031083a09ac050878c821709ac1249031083a0e0a050cfb100c60924818841d04d61d8c3af91f3014243040d840a181da407c0758ddd049240c405f826704c640e480b80a107be1a340198333048a3cd43e485670aed0286076901f04c6405c133903901d6377412490310142101413d902b14a2042a000c05f0ec61d7c35d81b1000201ca136c26b04921e34818426b849240c481983972059092607782379d1a08767d8821382da3dba0f7c149206507867d88ddd0e96050c5cb8efc833b1d7c68f419598263044343418592be4e7c2d3932a830726644b888e11306134c4bc40238c3a48742ee80230aea15741b2818308123fa43ac86cf01320ebc3c541838cf2060c0408813017a131c12d41838cd2187430a86cf106210048e287550eb210d41cc857b0902208a011c66b07ce17741118023237a060c0f082370ab6090413c8f35082a4a7c4638755236a1d4c36d874d0dba208c214804304922d420c1c66b004646f433c86210c3a185430f85dd069e0d9439a833c8047187490e86790cd21774011825d19ee1a2c10e8c390871008e33c85dd0ab64ef40c1818504b6310420a842d118e008c19e4185814246dc0c186790bba06540f7832d033a06147f492690b4e09ac00a8110833b19e48db85dd030602840ca81ef065a156c206819d04260cf4135c66b1fd249a42d380150be62c54613421384260fd4411419da36e156c140819d07ea1d4c36d87110da2165c1368755059234dc13542818e9a0fd464e41ef8ab610348db828103de32748cf86690b0e187430a865f0c3e16140ce83ed244616e40c28fe91096169c15a887b104204441aa924e830b061438442818cd20a045ea419d8ab646d461a861d0c2a187c1f385e30b0a0fb40ce8fe910960e342d382b510420a64088924f095635520cec59705321d620cad1b72366231c007924103de0cf20c1c5dd0ab64ef461a866907ce033405d80cf03060d24018928f23b247148db819d17d6103446392410ea61c443a687090e06207c3ab8823099a280c0ca80e500c2468c17e4349819a17742ad93bd0c3a487433c86150c3e26cc29791b706921294196923523610d2630e861f23660d22252c55b236e033c05d80cd277a19ac2948551094a2fac2ce86db0e221d34368881f0eb21c241888c1e8b3b02ec09891ce894b12942a8c6150c3e1a9a297c55b0bba105446386dd0db605b438444d3834e24ea17ac63b05ea1ed2235c4eb022a3d940d3894682df1dc40b743ef8b56365c856434f8c5a158c33b8628865f241c009820a858b15cc13f8d3e855b0b1478b428f851e21520f9c01d0fe507760ee81f31b8e0e5c6e441f387360e7c7f041dd9fb237141d88fda831f4bc44c581d513a5007e00f81dd067a026400f81dd0cd200c40199267146a30b461587110e9a07cc368800f01a209fc8f1869318f6208c3aa85970ea61b6c1f38063085211ac0c792010db907763358fe9010202fc07991970bd102e6322887903a5026604c8ab503a6026455a80b9153e046c0ee917b156d077604c8009156902e605c92f9155502e604c80131569026605c8551155607741568aa5065e293c2ce8098865f1a5c1f7832f12060ab45528551155618ac0d3811509a625544948aa313f616741a744d3865e240c08a82ad154a13ac2a88aab017226b426992ae87df0cbc48182ad154a2a6c27485511556174c05c933b1392459a197c2ad154a07741978a9f19022bb4527432f855a2a9455b8c81149e4b4c0d4810f065e334c27a8aa2855b26ec2c3855115562ac4904895c83bb2ac42a88aab156e0bb45278875135a077417a89fb05be18ec42e80b911e62a944938a9f055a045448182b90bf90ab629781dd055a0fbc3578712924f046c15687190f3e249c73f48f38aa22aac43a89ad03ba134c05c84eb220d21d655b82ed149e25742a88aab23ca1c740ed82f513f619ac16f86970172167419b8673153e08ac47947eb8b4228022a8c551149e21d43f584f3156e1a5455284f51546190423a849c8fd71fac7a84875959a2ada2a8c551139e2a943f58ab713c221d4176895290eb21d42368a4f0926043c8ba49e1956e273c55287eb153e04644f08d63149d041e31d82b3020e1eda4f0c2ed22e9273e3f58fee92a721d4527493b895a254a3f5c7eb12762abc4818641156e02e45588f650a6218ec38990ed0e3e43a496a82b708be23f23f5c93b156e0ae452791530d661fac240927c939b075494249c98ffe2a7a49dc63f0b42195431f8ab70cfa1a5c34a93eb149e2a940e5934d16fa13cc27a812b12762a8a102d303051208124dfc5a1137526f617a8b88886710cc0e9496392c62a0a4dcc9c7051225e24d9c1e303c200d216ec68f05b926be06f8076884740fc6ef8203204109ae046826b084526ae1fb89a7871e1b1c3a391f3066a1c041ab8567171d0d0e08183430e51268e33e8414924f161c4dd4817924e205c0ea89a29343) (ReplayFast.packedGroup 6 0x4427c802d07ea46541e280430c0a4f4424f402d8aca4fac2af836d0385004632085190cb61ebc33f867d0d2e0044016803b23f2157402883650152063201dc65b0f5e19f40088151007601348e780bb026500ee2b2855f06da0e2c05b86ca805b012c0a9812480231ebc33a867d0c82146432d89bb008649b424f855f0022053c6914011878e26ec1e283650c821ebc33e86750086497423a86970cfe49b4028855f0396189c440843b0a3200b43e9813515ca2ce413b80110076205408b8b8505d61e24065894080870f141b68365078e18b42178459016e268430286cb093206f42af402d8f5e19fc33e869724da497424f855f00a2189c0e587d30f5e1a5c1e383c506ca26ec44086410a3200b41e384bb13760f141b288350f5e1a5c1b68cd9110204c418680c71272010a03bc12f057501460d280fa808717cc2b590112196410201dc337129900b647080118b8a0b1a003c39f00e6001c35b400180023bf47d8816b1edd0006000902c801b00fc6ec4001800200346024001843a3a3400080511e8500060958011005a087474692f70bbe003481580010076327c650849f009244547b781ef20610046016853d046d00360069031205a40cc8c58ddd073e0034818918b1bba2fa474680590076311435b86bd0dae1dec008847d024e040c0598f42802340cc000850d007612fa006d02d206600ec016841b072e00443b1875f0d76003481780431d1a31146ee81631e863ec40c380068087101429e4011a05a40cc4a78fb0801b40cc1cb816080030034000802d0022100c29e401180020034008902b028a0e3474680771bba0ef481b902d1f6203640488fed0a920cd47468043085a00b422c83e706ae1d0c3a391c90d8e0a841c3809f2072159c6d18606812301dc6ee802d028a00040b183bd206e012c006842d012a004464f8ca108b2196c8fc92e51b2e228426585fa80ef3a3403b8f6f028a0e3401d8c450d6e1b5c081821a80ef0004006842d028a042c6b6838d1d1a00ec62286b90d8a00b47f6845907ce236c73682230c0e407c95b860280a3040c469400d805a01dc0b18ddd205e05141c6803b205a0034028810b182a01de7a1902f028a0e3401d81df20590046000802d002210040f04011a05e0514000902d077237741c6803b17d2003609b8e8c800340c48198245206640c40a2838d007600b47d880e70002058c8168f43083600340c38261000e1bcc3af92150f1a0c3c696901e800f472436b83830022485a000d0311f62000481a8249205640cc0a2838d1bba001c1098e8c800f039c01d802d01224bdc29e83e7080a40bc047841908821d8c3b086bb0e0a376444180071fda0f548db8241115a407c2e1819d205100067d884f3093e40c4819850f028a0e3401681631bba1f740c580e700761d8c3b280010d761bdc6228077110606bc74682871fda46dc80f42498696051401682491e86058c1e042499ede40c401d902d03df09441a34159911e0aaa0a2c14502b240ac8198ddd03230eac04c4145a05a40cc0c88ddd03de0f9c0a290311f62106c1cf844f0ec647cc35d8383000e37620a2c03b081210047468145205d07be816810b007600b41bc8341205e051462f8e8c83230164016808082b300b40c8410ba05a40cc0ac903103de40cc0ac9031072e042c7a1849f09e63ec428a800d154e0be408341ef848a40cc0ac9031072e042c23e803b120212fc0a6877b22963772085c159021640b45e6838d206640c423e803b005a14f474681ef20560eec6ee914b0ef612fc122c5151f61086e12c8f4283df0d1c02183f70615042e0ac810b0cb611b481b83bf078e0da40a68ed71b2d06ce20785272465042e0ac83c7021630120acc159005a06cc0f0c42d08b106ce0d9838d02b200b4816903308fa40bc0f09035085e11620f0c33b0076109c7d841b388aa05668168c05206600ec20484011d1a40bc0ac81b3029a1b520acc401205e1024746903307ce00b47a181e1073a40dc0ac839f0dfa37720accf43007600b40ac899d18723fb480f8e6d0d8e47ac05941e18076077e46a874f227602ca0d9cddd028b0e7c09bc33b08424734622403b80763ec2085c02d071502861d9809880bf21a43f3403b826a00b40f78ddd00763d0c09b8b791df900ee0f78ddd005a40cc0a281631df900b605d821d1d1a03ac085821d1d1a03ac6ee80ed203e028481a8fb1049240c4135803b202e00b41208a51135e1f84360403b80be02341318916805b087474680eb1bba017c076901f014240d47d8818b049240c4289841d0076035405e81c504360b4c7b7902901160c44016410b826a0782050c2492062028481581b3021637748f786b723920d1c81641b3821604d401d874b036304245ee40a1849240c40509033021637740d881491f6106c601d826b049240c46ee8fb10a2a06c47a18109185240b402c914b0ef612fc23e8126836309248188fb101661b7c3b38d1e816709647b7403b849240c401d80a1883640b201dd033021637747d88149049240c428a88b3016640ac7d8810b1bba02841249031016e327c650803b007a3bf47f6902d0b1e3d0c24d84990685067602f845b033902ce819810b1bba08747468fb102920924818851501da407c13581b30d7a1b0437b876704da02cc0d7830f06224ddc814410b81d608da050c2492062)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac0a582af0e321c6c3cf8771164e07bc11f8ec727e902960ed86970c7e19542d285871ac60ae404c806f178e248203ec90d0fa213bc0a0403183b616343d140079ac60ae432087bb014e029434b8ce90f5e358c15c8123000e2a3c4cf83bd04fa029434b87af000e0ef46b182b9133e2a3c09180a70599001e6b182b9000e048c05380a50d2e33a4320862b0dc6302403e81e7061a4adc099802f006211e40848c0e80fb18ac6b182b90c82001c05381230dc630241218697014a33a402480df063a03740558eff1d823be403e82c911f101f603e8d8881bb358c15c81230c5619043718c0901b9037e19682df24510376091818c80fb3c1c0a48ed4800f358c15c8123014e1a5c0528ce90c8a0c3c06e800700fa0b4c0c6407d9ac60ae409186e30d2e18ac12980490dc60bfc1278128800f04e41c681e700a2361c77b8ed31d62037c0c38167000e3bd428a84c30df606ba003c23b00fa3bc401b8ef30842001a06ecd630572048c0538697014a1ebc6748a8f133e0ef400280dd059b001411182cc85ff0c3441481f703f20b4c345801d10890b7e01790d703ee0c32166c3d310ae202426d427d800a03760f383d302ce195c42b84db01ba0142121cd6305be0ae434b80a519d2190431582431bde11dc1a388a726f9090e052869719d21ebc0538d630572048c166827d05be1904315831d06020bfc19e90d7245219ac9be849f0c4e11d48a787931a1207ac121804d078210bc88a8d90867b088c1868a8f133e0ef41a442cd9ac609f434b8ce90572079c166831d061a2a3c6d742cd9ac60b7c32082b905ae189c152937c84fb20a48af827d059903f6414915f04fa11a2052c0a5014f358c15c810f198a1712052c6411ac60ae419e882922be07dc13e90cb03f243bc00e802f03e60b3405e80cd010604cc251849f08be11d427980a505a60a3c09c88f901fa23a2052c0a5014e0124345434f88f24e2219ec34f06790d561d88098869f358c15c93bf0c820d3c6c48f071e060d361cf8098867b358c15c834d067a02621a7c2fd02450d3640291331d8614242a28efb000a0d241178ee6834f3c1478383a31e01052e0d3814a856f0424830412b8c7a1c7c87482b708be04ac25143499e0a001478188091e010d1e017801b22b213ea1a1d0d71a450cf62f3861907560e7c82143378b860cb200fc01f23b10cce160832f1e310c3677d8d8903fa3b9a062c0c50a7e10da185c20d01390c2614489ca85fb11b43d342919f523ebc0ff8fb883eb493c5a441a38aea05e20c1c46f0e4e0fea0c0cd8f1e420ec4791416f89de046c0a0c1db055e0fa40b7871a80bb01740e94115896e12c457e410194a2027207fc1cb021e259a04ec1190492320412481190d2e040449980ff022a260c47081231eca11ac38c809d08da1ebc3cf896525f212442c38783131104061248115130604040d388e1190204664cb87ab01fd040607f810f0556092407f810f022a260c08089710232048a080c0ff021e04544c184eb0e361bbc0c08097049207d40d18183003a047c08088e10aae05020d1c71d0e3604544c184eb03a6265c148886303450a461248697022a260c3ca82e30bba0a447b4809912f21cfc892899883eb03fc0878115130613ac38d86ef03021e5402b818312ca07d41fc851b09e631944bc84f5133107d638e8115130613ac0d1c44b0ce5060e08a898309d603fc08789990cc2459c0fa912308e1046644e8c81132d03fe6628971022a03fc4cb8bbb130503fe17e8c8103460bf434b8999022a09dc4b8898311c2046425680110f5e28cc4c48587131e14b407f894312ca24cc4aa81828347068c64082fd92ae25c408a8983190e26620d1c115130623840d381a301310bce2e59166834723844b88119022a068c4c14115822a09264ab899902b20964087824885d7138c39b41df8d2a077a16ac5d512f90b4e865896880fb03bc03e400d87560032163c53713290ad627093b4853315843384287864a1fba140c6690e1d011601e804484f711d4280427987761cd213ac3bb114509b6277877284d70e343ce41ed80b607b2130c5a31191096608d8158849333144b841158492112c08a8971198a1e44087897909ca459a08ac47d04b2265c640811511c109662778249089626144cc4251869a026208ac123022909260fa8249016620fa124c991107e008c44341418282265a08accc512e2045415587190e361e7c3b889bb0b0e1e444bc882b096202648c1801126c6263c4c4874512c9008e33a8022848b09dc4898afc84830d6c3ad4237890e266210ec57512c1086e48d84b11609084e8998085277e0bca0f7cafd04ee0d4449741e19a8e09720efc6970fd1070e5ba82eb152106764778119138500462d3801082c74fa48ca825682c322ec46b85e511890516424889910bd04de29c8562824b18b494e4117926e26340ea89d480a31f3c028410b8d0e184c16a40fb80ca20b2073c6830c26450a06cc4ef06b9032e10588b4816718b443740a9887619ba048c1650f7101de0bb86aa80a323b40ea88de808701440218077131222644e8407780a2010c46c897280a30024021c29b08ce079c0c782bd1ffd00ee3138792805b00b401d8e3903fa405201dc20303fe375a016d0811bf6080480240118f5e196c3208697002201dc9ed40118f5e19d433e86411376) (ReplayFast.packedGroup 6 0x29c03282e100d60a949d68cdc80cb029c27988cd186a0b842ef9287015209dc03280868153023c046889f1182189404381a90de2171c3cc88ab0152146a053c8cd186a0b842ef928708f613741ec8087919a021c047808d113e230431284eb0dda171c3d488ab0b9226cc16388b6812732f4408406b800e2332007c0490456000c87e84f68007000c3ec806b001e004c6028369000604442f982c107dd003e0358c0506d2060c5b18c0506d218dc3ef8009001e2f346ab834b0c921f143cd8424805349e412f400f979a30141b48d570fbe024c035836b06b2000c007862f198a09ec34c85252382140c090832303ca00a4082869f014e18c41ba8b6a814f07940f983e30be6012405385ab078e037473c81d30799029e31e83e30d3217cc6ab87df076e0cb49d18e7906ea0f32049c09300d6000c1618c05179a11f4286838d002a0dc408885f3097a1dd48e487db07c6427c46a909c81270054049806b180a0da41a59335179a0fac5b589311b2e3d5a049c06b000630141b4836b06b22f34236809307d62a1456e891d168a06b42748a65145e4b748ba80a585ce1b32049cb43123612e447a406b8672000e6028049179a000c0e9806b000e233c0498d530d32141428187ec81272f3423680a506d2074c035800707d6060c92188650696024c7a680a681272f34236895b012602941b4800303a601ac00383eb0306233c239802f10ca003c05b8207038a1df405582990222137a05bc049101e19f419540a79dae2dac6cb8f5701550296001835908da256c366406b80060d64236895b0092029c34e8183179a029440383e3014e490c049800306d20d2c236895b001e0124317806b038e203c2e5935c80d7074c320864300d5029605380030196029432180b6814b33140a78fef179a024c0e9846d029a003c024862f014a461433e8833109e265a065c00308da3b5c25180b7979a060c1f181d306d20d2c320806b80d62daa053c09306b22234468409380060d641b4846d12b60124049918f0899024e007836908da256c3178bb30c8619043188bcd03060f8c9218049001e000c04981cb06d20d2c053886507d62dac03580cb016e14140cf406b962a0af4843848b00d60f32065c6430c822dac5e6886506d20d2c02480b70bfa1a64143832c816f247c055cb45165a2d9c17a8a2e814f490c009800903ca23fa049c35906d20d2c5e6846d005600a43fd9319045a3b5c04980a711360052049c46d0c5e024a053c0210c82058443888b1112a0e044624093854e21da012c0350d1e3fd2001cbcd16fe000c04983fd0049024e5bf8003198a2f340e980ab0126029c00388ce81570d6435886f4814f4ddc6058cf480070d641b4846d12b6003c31780030c863b5c0de812f006a02dc1164003998a029c00183b716fe0da4236895b015602dc1fe830526d2142a05bc6b103d502ae08e800306b20da4007846d0c5e1fec1588728814f000c1b492fd0b55000e00191910001000e2368cc517c21c1c1ac8369001e18bc23688770c8218c48ca8b7f12b62f34024815317c20f1c73d904f093e10bc05385bf03720af412d85cb0306365c59c850b00060ffc6238996814f11b43fb4025a32e1d2462f85ff04a9003e5e6804908da19ac33b8669092630141f1800f07fa4664053853d16fe0092053c66907c6003c335828116fe1d22052c221003a2462042c5ad0cb5009e0138098807700ec06e80ab014a10f404283f5000e4fa4547868b014e037c93481150716267c05b80bd01761eb4197833301960a3c47d4115810a2a3c21e8327126a30b420a801d02b9037e54793bf0a8a268c19840a7892e0d8c9df403b814a037c01d8c2b0186029a01dc0a5087a4fa406e8085003a07c48e780bb064e00ec24940df887a0fd49f48a8f04aa001c04281d301ba029406f801d005607c48e78083017624d43d6824d0195037e00383f5087a021405293e9151e09540e980df015630b4194869900bd032e19780cb1e1e3c5c776822f11cd04265fe8c010d0d037e78b9321033903760fb81f9003a4f9a055c2e3246602940428d42814f125c0278776814b10f4042832703e630b2042c007058101f64d58c2280df06dc1eb402d882e43bc016401ba7d243bc12b4007813a001c34b863f0caa16946b182b900fa0264052801b277e021476180830a8a02f400e8c2b034d006e31f801b233a029434b863f0caa16842d280991ac60ae409180a700de086c6ca40a79ac60ae434b863f0caa168448d401b814a1a5c31f86551ac60ae431580a702461b8c05580dd0aae14a42928bdd00360adc11d8571031903766b182b90d2e18fc32a80a5014e16842d2862b02461b8c04c80dd17ba435c3ae82b70f7e15c414e830c81bb048c04c8c9324f6037423c813305a2077479885110a2a3cb206ec91515fa2c7c08a8230815716842d2809906ee02ac22a87d5030102ae31f85a10b4a18ac05586e317ba140c1a787bf21ae115c2b880f5061902ae29193f7026611e492e40a79e9a358a052c6970c7e19542d08d630572043c662890680fb001c0528d63057218fc34b86550b4216943dd81db1ac60ae409185c500fa18041bb8d8f0a123bba03ecd630572171409180a700fa19dc10986e2814f161c04c835124122c4a03ecd630572161c04c85c500fa048c2c38d630aa6076c2c186e10572)) (q (ReplayFast.packedGroup 6 0x8bc089813504d508b65c38c85073e3242115c6ff0329042e0fe87f11cd9035e02880e101ae2f3a006c051222233e45d880e7192a07f40708d29045634e401f862d0d0619ec3158c71065a003435f86a9008f1a241118042801b01d4006810a807f00fc5ce8047170d08ae316862b04560edc2d4422b81ce32546948d45015f2ec401e805119f207f4132862d0d0619ec317868118e2062405784211a9e22e41a0840117c60ea40ba8194815f2ec40288cf901c202bc1cf8d5c8453161c1e2420f80a218b43418681033706dc9f481438ffa079a073c62d21ae18bc6b6862b0c5a039c0f380510d0619ec3408143057a0cb40b18bf28287039c31681e700a21a0c33d862b0d020af419681630dfe32d209ec62d0c561302094c62d0c5e0d04200837e81cf039c681805b00a218b4341862f0d02079c0bc8c4d06fe102401440e78c5a18ac5ca81291a2a16ac2b38d071a22039c000412d8d6e472482640e780a2338407086830cf61a0416280e71a2e04242148147189104a60288ce104060272085cd33075a357201fc03f007a320a073c057138902ae2c08d9680a3042c107860f161e02ac95b8c1700a204b47de8d9e80a3014409a862d0156079c115810b041e18ac3178611025204e40c781d3002618cc92989930f86039c876838d24f6066c279827712561edc23184ab08ba145c17c82fb083e35041ed8baa827308a463f4129841e18b43158587098208b442383c681cf18b431580990b6613042578d5c80a318b405581e70c5618bc1608c7f031e0144009899309663442055c10b041e18ac31782970156033c16081231125033e3088ed702a22862055c2330462042c14b829504561984587820f0c5a182c315862f0c2208d406786d304ee04f409c927b225604a49f483070b0e17bc2b0834b01ce0a6489b80aa827b08d406782310c560b044928b9518b61a0c33d8681028604f40848b97184908d6118810b052e0a54587820f0d0619ec31586110d3e0f3c1608925172a0cac62d8beb027a3092119c10b052a18b431585b309820264107860f0c1608ca118c10b052a083c316860f0c1618ac0048231013216cc119c5810bea48fc3728c8c8463042c10786830cf618ac3088231079e0b045bf832a8463042c14b8b0f041e0a543698013001208ac31686130c5e184493d84f30fc60b9c89f9173160a12ac0e2422d8c1e161c7af422b8456004c3168b64845718ac5ba41398216083c307860b0c220f3c09c42298c223b5c0a788dc8217042c11486810d06083c307861104e60bdc1259277170249ea085c96b041e18ac15e8cff0c1e1a0c306867b0d02005458a810b27d20f2c93b4229a50218ac15e862d03ce31fc40b8c0b022e0bb467f420f8c5a18ac2d5862d0c56365c107862b0be604446b3422196ba17945b2420f801217cc6b3820f0c5a004c5ad420f8c5a083c2f2821b80262d92107c62d0629081e0c78bee83e73fa46a1419f833e19ca0f8c5d5221103fe4b980ff14b507be13b82da83d70a6c7ff4065895e019205bc2f1016e123474c41ad835a41520f4c4af01b107963a8864683bb01ec16041c581b22c120d7c5d111c906b682b85692091069e60192b0833f1acc8a940a9815237a200bd3b90dea14ec2ae80170abd067601180b2831b18b42094065896a2bf2022c0650089061e03281e88307019447540af80ca02ba0c0c0651a1505f6032926a82cf01943a0416180ca43fa0afd08f0ab640220aec51d144d052e84983f32135006e865801a828314447dd41398d3e10dc93d412988ea141a090cf5f19da14fa08ac0f32316115c3568634820b26e453940df82561c4a06ec11b02bd034e113822f1ff5032e0658229045e330a065cc79044e31f205bc2f109aa08a47ff40a9a04a080c82d4093a136024c07990a3214e029e1cb80988127426c4059093214e023e1c88098811b0e3c04c408b80520fc2044c98103a5021e258809880d715fc10784ba80cb019403586370c920024032406b80d6019400988aa80d71f1438a86e900ca022c04482a90556072c08781d31f82314443f406580d6213404380651031021e043806b0491021e044808d05120754119406580ca022c04780890126225c043888518d21e1c3788c50810f23340438093114a1a5461a800e8127021c44f88cd0d2a0194047808d01261ecc3d887330f0a02a405380b709ca4a4a05bc065119a18ac035808b011e02344218889059e171c41284f112522182053c5dd119a1a5404987b30e6618ac0358c8f014d02a6045808f111613949c084d08127034c46088cd011e02342e489bf116d021e275806b00ca2334045808f0112021c44b885318da06a4373817d22c21184268888509e64bf2043c08b011e021c63686e722c232ac448806580ca233403588530152229434a8092815331b4375915b05564f140878cd31109024e049806510720b84466862b186a4a1c494823509e221ca049c0a919a6043c04940a980ca022c044888510221cc43778c5080cb019446040a78116023441782cf109901960538065102220ba053c065011e023439787a919a2172445b882f11562334045808d0bba4fac0e5916880cb021c03288c105c2029c43588cd015230d4047808d09e2171c87e88aa81531a5444f40a78cc213ac43585cf196e31b2043c06b10990196035884d08ea) (ReplayFast.packedGroup 6 0x65203ac62d0c5e16545824073801a1a0410981d280df4d24279862f007a178c00686830cf61a0401f8c0d00be00240ca87c7077a14a43d0405f807a003402dc15127e100fe006862f02a6048a01ec03d007e011c02d800d00f63454316862b019e365a02dcd110c5618bc02f4047801a182c3178611008e128c449810327c5011e00683bb1a0634441de8d0d0c161a0c33d862f0d02184462d851515fa120c1f08108807f00f4006803f1a0e343404c8047071e340a023c00d0c5a18bc340804f06ee0df41a08fe9082100fe0798430807b409c006862d0c1e182c3158039077a3454055800d00720ef468a802104fe47b42de40398c5a18ac2d9862b0c5a133a01bc3a3013100363158119006e00f401c800d008e016c5c5868100a21a0c31681e70ffa007412d90d70c5618bc5098203196232ec2d9803f026a0d0c5f98147196900fe1c68567007e32948f786b723921c04654403f8c5e22e46548cad180e049c93a803f17e5016e0288039193500fe3609392806f0034028862d00de079c0dc926f0446313402d8057006e33bc5c88bcf19ca2fe41fb83a711b6051c6794037807e01bc0dc8c4d00b600dc31681e7044649bc01c800d0c5601cc1018cb11792329465d8c2307ee269c654407380722e2a037c62b00720464023c04718ea07f45c5404780a2326a01ec0390c5a18ac2d58d97197500e6028862d0d0618ac34080390b56365c4148bb119f200f40238c9504ae07f4499404780a218b43418681036e050a01ec62d0446079c0288cf9192a089466d40398c5a00e40f3803d170e010604e88d9121d00f601c80470c5a079c315809d03fa31fc09c82c0807300e400680510c5a1a0c3158681007a2ec42d98073078100f6023803d013a07f41078c84807b011c01c8567001a0144341868100ea15cc6ac8c8d01320f0c020825f192a22e401e812d00de353a03ac00d0c5a183c305862b0af616cc1e080510d061a04039c0410be101be0588c06808f0144006856700722e4467c8ce70ae633ec677806f179e011c63e800d00a233bc5c88ce7073602641e08cf3117233ac19d823080df014467c8cef01c6011c63e803d073618b4341862b0d02025c12f818f03a60f9c03793e9019501be04f80e90d8d011e028862d0c5601044e2806f03ce339401b8bcf044601f201cc0510c5a1a0c340819b00a200e45c8862b18fa080408c404180b6271201cc039040600fa01cc0510c5a1a0c340809d03fe066c5c3400d808200e4114800c807f18ac08c4039807200342c3904f008100e603980af008e039c0068041007e01d41c6805107ce111c20480d70072339c63e8201042100e606b820301b632145e2803902d1036e01e812d0d721b147368bd70276159c2b485f717c902be0238041071a039c02880af07ce10042048c8919d6042c5ed40af801a01042c3904f00e718b431781fb008e039c02886830c561a0412f88c303a601cc5e78bf90236216a039c0e703a61a04028868304be18b43158073031e2f12039c00d0406074c315887c808f039c0238ba51172100403940758b0e183c305827f0af6411a023c00d0082161c827804701ce01ce5c3805117222ddc11786810d06097c316862f03f618ac46181d3128a2dea023c04117420cec05780e7170e01445c8803f071a00341f3840916ee39b436391f305424ffc5da856704fe17da020c13d001900fe00685870c5a183c305862b0155003602080e70c5a18ac0068d5d1922036c2d5400d808e0104073811302520edc01f800d071a01d435b91c9071a32a48268ca4801b039c020800d008e044c09483b7007e01cc0df8c2c80eb01446ec8c57025a313a039c38d00ea1adc039838d1bb2014462b812d83fa22f203ac0510d061a0412b83b7071a4724096807519964134667412d871a32148268c8280eb47241c6805100ea339c8268ce480eb0e34316862b03fa0384131822500ea1afc354828d061e010a094c38d00a233e464a83c51a8a07f4070803d00ea1adc8e493ff0886353a089c04700820e3407380510d0619ec340811319f232541e28d4503fa038401e86ff02d206546a780590251044e2b39110815f182c308842f0939011e006862b0c5a2ec42d5861110ce3b5c4bb8b948083039c316862b0b662ec464a81131ab90036006856701ce01041c68047170e325464283b7007e320c096807380a231f4070862b00e604d41608c7e808f011c0208bb1001a2e2c5d083b7173a0cd40318b99071a159c2b98bb508520e148f98051172206240c38b82808f01041c680510c5a1a0c33d862b007a02bc6738d1d03fa038403a86bf0d520cb40238c66815f010411683b7015e34a2116c03d001a010406d838d0ace01441e2822d19ca07f407080750d6e47246528573071234ea116c335045a08c601e838d0ace014411886b723920e142148c9b0ae633ea118c38d00a2376462b422d866a00f41c6856703fa038403a86b723920e1a06dc38d0ace01446ae8bab19e635041db803d03fa03846998075066a1adc8e483850852357c036c57319690106073862d0c560264116854b0132039c028862d0c5e044c5c88b99174209940318391173a0ddc200840907ce2e945bb84210082036c117806d031306245c141138132014431686830c5618bc34083ab073e34bc6738377081207f41f3825f17ae))) (q (q (ReplayFast.packedGroup 6 0x71e1cd8098838b0e9c04c41c3874202620dec39d013106d62c98098835f166404c419f874a02620cec3ad0131066e1da8098832f12a404c4195898a142a01cc4d70071063e27f8038831311d401c41878d2a13da0b4c6430725038687d850a808b038402240d382d2034c74a82251d35034e069894a8307060c27280388307061c2428182830f13bc045418389d603fa0bbd1b900d505a67fd8e87044e40020b1c43f013100260048b6282c30024492414b8012070a0a3c00916d50516004921882870024222413d80120d4a09dc00907d504e600487d6826f002419f412d8012082a088c009022104a600488508233002499a41158012276a089c009136d0436004856082170024467410980122a42082c0091581040e0048ae881ff00245aa40e980122dd2073c009147d022e0048b18811300249e0406b80122dba02ec00913b900ee2ed835f026d00b61108b5a802b0a9466e40139fd2248c04540098026002416c802c8013004c004805d0076005202ec53700d6022201dc1cb00b90026004858b0f8a1c549e2803a80bb00244b9403b8012162c3e587a50be6208401d81350f861c7c3e287150c6e0274073805d161614cc29a82a903b240ec0c140e784122c3201dc0090c8a048c1608f1b0b82242c3de89108027074c0098bcd0075004e004801301ce03a4277926316c903a60098b0481cf4bec10d800924a61f1407380e900260a8c58140e9800600ea073c03b0012494c3e280130e2a486c1a28bcd15b5038e0e8803881bb319401c40db904e1cea034c03b00d1036608d88ae8123177c04840d782362702067cdb30992384a065c2ef07820262006c00d12b102e600689748163003436c40af801a065a055c00d0ef1027e0068fa2812f00349094093801a1932048c00d1d8d01fe006918480fb0034878407b801a071a03ac00d037901ce006911480df0034343406d801a18a2032c14b013100b600480ff0075005601d81d3002a24f439c836e802b005400481e90131005604e800d0076002404c80b90c8a074c2ed928d06e600b403286630c6e19243e2872b0e2a47ec00a8b1b260627040ce82e304f2008c0f786b514221b3418d831902c62942032c8cb162500b601d80090c8a16c431b84330a56019432487cb0f4a00b406c805d961620842b6402d8c8a16c42f9803b013212bc478805d005a25ba032c06d0076074c32285b1002a0b8c2ed819d01320194004928d092a07dc219861d013a01bc12f88130f8101be1718fe9041a213c19290fc80db002431b86490f8a1c5433181af0f2e09dc9b5814480bf03940b0403b802a00ec14f803b0132017c3c8806480bf18dc00989050c9500ee04c80130d4a00ec635863300ca017c01c864b0f8a1f343b687810f2a06d4582403b80261a9401d80991aa613cc03684af160901b60068013062e48944a4917f0b961c5c2cf884080bf489c57e403b802600ec04c805f00de01b44c6406f813201bc01d805f013212d49bd8ca680df026401d805f002625fc036c59b0d41017e009805f12fe166c122405f80ca004c5dd896d0b36071201dc69905c6004c004805f0c6e481c08789490076074a02fc00d00121a64171801303a6177c01e90f9042a00e49298a5b0f8a1c543958091021e124c507405d8132017c032805d0a120c7c04981531989017e18f8645002a024c16081510af204549b440518cc2067a023c2ed263d00fe678809c8073014459d803f0d2a011c01c8b3d05da18ec9c18239055605dc0d5403980be00e40828a73167a271c4e6809c80bf014401f805f0d2a2cea02fc00d00be172c647405f807229cc02f80511675017e02f8b2b0b9a2cd202fd33d167a2874598863b05d2073c0ac816b0355016e1a8809880a300e400a4047807229ca01fcb23167a00e453992d3021e046c6628af2807b0034494403ba1f2124a01cc00700722cec0098b2a8073001c59d800901fe0374579400da7e200e4006867b007e0ef401d81510a52011a01dc00d0c1e00f401f860b0c5618b402886810b5616141fa8683151e097c01d8042807f00fc01e862d0d0619ec315862f0d02016c09192d11b2e08aa02dc03d001a18b4307860b0c56054468a857b1b2d00e6316862b1836130401c800d00b601fc01f86830cf61a04115405b807a026401f862d0c56306c968810d1a8a0e5c6ac403f807a0144006862d0c1e182c341862b0d0200fc2d5809d0b0a0fd464893e903aa076c12b89d0807f18ac6ae862d1b2e00f40288cf31aba0034307860b0afa0fd464881ff013900f600686810d0600f402d862d03ce0134626861100a200a427e860b0942003401e86810d06016c31681e7009a31340dc83e502a601d401f405b80da014431686830c561a0402d8c91196a17c40c7405b8dfe18bc02f81230d020144341805b04be01b4316862b040d016e02f8a8f001900fe006803d00b601b401e800d00a218b4341862b0c5e1a04284913304be082c01f820680db18bc2f1934909e601bc03987c712224d24037810f00da01d6006807b007a054402886830cf618ac0d08cbf066d01ce0369349007a003402886830cf618ac01081dd0b8630ba036c06f269213cc2f1862d01321bfc03688010ff101b603786ff0c5a18ac6ae806d0b5d01be01e800d0c5a1a0c33d862b0d0201bc04c807302a6303425780750b66) (ReplayFast.packedGroup 6 0x6f41a68e01011e423c750880b000e428c8478c3920e216dc2d690a502be156c1178001105209d411b89d713b101760da8b6c80b34fa400c404b8d1e08642344041800e08dc0f5403d807a09dc2728054807b00f40208b048087029c7f840419636001c53482ed0d22178c4109259001100f601e8afd013a00244dd8587127e2c4a01ecb1b000e29a40d4854317b2461c589403b9fde0022003c0070011007e00f803b007a01040ce80ad1b71010686184c91f2d00f6050819f019d00ee01d80a1033e386201dce2d033a432200fc1c30192071400f40398c760bb40d54031806200e47048191216d00e604781cf1c1d00c68598e07069a42ba012d0d121ba0d3471640159c0642440e790968013000c0748661002a02240868025011600c400480e702ca052c06c4009822a00940044031822a0124011802521fa062401c869a804b045407480230122051404585cb0c7600c429b92690c8600940c693c505261c4c1a5871f251a238c78b82c126c20552018c06b01d2008c04880ff0092022c2e585f30252051c00d93c50e2643b496a814120b900960f480fe80331ff40db817a802b060c0a2916680130024086818302120144074400980ba19ac17090fd0d36002415e8009002a0104024804b19ba2dfc16b40158082012400184f3031e1994230801500d6440c018851f0079005604480410092172c0858505003200240218003014600540d0812f004a043401d8241039604440848e6501d10066021801903e6056a01ec461220619940c186ab00ce1dbc1e4810303660d2c0a282b48063060c33590fd007a043401891668097189c09d40198032000c02080490012010c0328015009601640654015802a049a00cc04300ca055c08780410086060c0248003025e234c0938d6d0032046403685250cfa097410b844924da02241ee8069260901b60208183009219ac179807280cb4e1409881568087000c004812d0246058402180870559010e0018009025a048c1618f1702c2010c6c581491db1010e1618bff02c201040c180490086473c05180892675010e78b84530a463b645fd81b103310026020806b0cd602cc00481d90122000c6a984f3031e04f415a876b0086040a02ec003011501560c48039831e00e2021d16105d501060018145030604640ee403182360412007c0c707a6369c0f681cf10ad003631d81aa80070034007800309820034602834b0306003c0bb8008803f3e8487084c921b1003e0078cc4802f3a847c681711e29003e97c800d003e058400b8057000611b44fb91471d860b0405a8125028e16c40e9806503a2003a00fc017001a04746028361003e042c4d9401f801a005c97c81cb021e046402e4017800600344a8800d0306043c044811922cd003e22a81431e96428409f8fc88007003400782d9002e00c40018042802f003c16c8cc5021e000c5e6800d01c61994020805c801f003c321801706d2098200bccc508da003c4bd8ed7187a047408f80030082079c38680170b0e008425380b0802f11b40078643198a25ec08f811d125a3b5c61e800303ce0034020870d00fa0024007800d00063314236897b023a047c0c1892d0c862f340898c05012a0d2c1ac8093026e44e2007c00d00062f34089814705b200242d58d970a5a0034004804103ce153464b879f03061da2006ccc50c820bf400b800d000e01b402a8695030e149401e800f0a060c1400f405580da012408e811f08da005c0068641010a49ec76b8bdf02623d4433e8675015601f460280e10d2601540f04085823e11b400b800d0c82128c5ef8084815b38942648e2c80db01b404e407d81a201f4062409b9ffa026c1a680d2812b0254060406d88da190403680ad1fdd01b6003800d021e11b406e80c300da03ec32080ac81f700340f380070cb63ffc2c38963091e301206ec8171256045c4c384f309ea0372061c007053501b6320846d07c200340f3811d002e1904236870d029a01b40a7807d00fe030c07d872c829f190423680ad14a1053600681e7029a153c290851513950536386811f08da005c320809700fa01fc06186f502d22f7c80380a7115101b62368641015a402200bc641002e11b40368a1b015b053c251406d980a19d4001800d0c82079c003829b08da01b4484865b012e0eec080406d8cea000c0068641002e079c003829b08da194c0a781531dae025c18540178c820bf2006c3390c82001c006933d0b4214dc33e86750cfe331400b855f034a3582006c46d25f219046028cc51b5a0d8408e84a317be3d4432d867d0cea19fc2ad800d000e30141b0846d198a36b432084a317be04c47a8867f0cb6155433a806d034e025c2ad814d25f20a6c0568a5103f5069e662811d11a20a9c06181a683f700ac988826912720a0a006c6f9001a00d20f7ca590b9e2a32060c0c101c107a60cb808a8277186c24e4139831200e202ec11303062fb2018c0310b56365c02e8091022217cc6b4405d9b2e051c00481d902720172018c009027602740a381d9006101762968f7d00b9077608a9166836706cc06541d98ffe001c0a241c39c6a16ec6de409981323f647f181c31b8d02660ec81c70132372a0eccdc501423f720eacea120e208bc80441d3836a02720e8c65d02c2074436a8e050fea429a0e8d0a3214e029c84d4099873202620e7c3950131)) (q (ReplayFast.packedGroup 6 0xac347800f000603ac078883b0ab61b2c02781c90432049c01b8f1102ea3a7201bce8f006e05d477b4037845e035c7834031801e000c00580311fb602347eb804f1f6d00a6005800f000600a40218031806e029c7e9804f0061010e0078003001603ac07880d500663f6c7e18f3f1d06018c046841b04ca064c7eb816710764cac2ad86c307ce39b47d54029805e000c00e800b01e6015c093800f009603ac035808d0052013c021406b9d5605d4793404b806e029c28a802f003a2bf4093804b0236013c78f404b95fa046c78140439e0e05d47474031814e3eca014cf231fae05d47544027804e42dc85d808d2165009e01390b5011e42c200fc00b003a020c00f8151001e030c07980571341009e01b80a7215d007e069800f0006002c07580f101e600cc33e867f018a031c0148277002e007c098883b134626c40ae86670ce61c7447b8163013a02b44da80db03e22b6a00fc00f018e000c05d80bd014607e481981492051003e029800b003a020c0a88069018a03044d0400b8006007c00585ad004e0074015802f0d9600c42b1804b001d00c6019801d001e06e401580e705b9009e05e800b004e007c2ad8101005e0074007932b00621144093801f0ab60d2c01586cb004e00cc34780bf001602f40ad815501864c440fc845f0932072408686c9013a14842a78ff1069a065c28888211c6d00c600f855b004e002c05e81f90085009e00f800f01ea03b406580031006156c2ac808b05c24ba2012c355014e37fa00fc027003e000c995401f80d200bc00f801d001e4e7c01580bd0b1200cc347867f106d007e0b08026801f00cc05f801f232e47640058027017a00bc015801d000602d403289a1092a200c06480b9036e06ec0dc89b30bf219fc093802501de022c007809c804b022c04c802501ba144c04e81190845007e00f80bf006601ac06585590062007401780bb017a028c8ec8003016a2684099812902d101ae00f8031003a00bc05d8003016a2684099806b018e0792035c01f006211542ed8033017e02ec05e80a323b204a403740318006031429480bb017a028c07a845102864cac018813b020a042c06d825102e20a240a7401f8b5a002e00581c1005600bc00e853f017e02f42fc92768017043c00585df003e024c0f3810f0016177c05e806b043e007c07480e7012600ac017801d0a7e072403a80f70816032a03ac0bd01de101c04d810b006101ae087804b81ce1a1400e80330cd9002e073810f003e024c019802b003a002c02585e08017007c0498033003a0dec059810f0cfa021406584550a4a01d4017801d093201ac0054075803e024c019801d06f6032c07780f501ce00c40878677016601fc03d80750922057c09d825502e214840bc83110211043e00f809302c2032c07a80ef021e0124014410f819603bc07a801f012602f4073803102ee04ec087810b03ae026c0f381799fe2153c1a6808f1ba5026e9f490f7013505de073802b005e007429f8033187e49dc9f482dc82e337e483c834d20f505a60f280c700dd007e05980c90cfa19d433f801f00fe01ec03a80bd02a6022c185401f816600ac017801d0a7e007c0df8580803f02cc015802f003a14fc2c080bf017602cc06480c503120654001867f0cfa02f4019801d09f243dc40181531c5608f400f41498292065c0824165a70e2d5a021c043013904060fc80890201009601281651c42029c718416586aa071c86a41618006200a021c1610086153a086c26d15f903760d680dd2286414c0868165033638320b2d0d3069a38ba0b0d0531fe20d346f3415f820a016c0874007800e33720abc00703dd054e00383d081b7001c06d4009937e00220a7c0070d45053651980088297001c11b414983be0022005c0070015051e0038c0a828b0b1c0044143830a00220a0c00712c504fe00384d8827b001c4b5413b800e24e209bc007250104c63f58008825f001c0bf412d800e1642094c00705c904960038a4c8247001c0d2411f800e220208ec0071079046600387e8822b0c840044113800e2aca088c4ed0011043e00389a8821b001c2a0410b800e266a084c007102d0416003881a8207001c92440ffa7d6002207dd3d3001103a600392a881cf001c9bb40e3a3060022070c78f001103760038c0281b34f3400440d39ea20022067ca010011032632a8008818f194c00440c58d2a0022061c651001103063278008816b190400440b38c7e0022058c00714d102b60038a588157001c54140a3800e0c0a050c007151902560038a888127168400440918b4a0022045c0070535022600382ba810f169c00440858cb2002203ec007134901ce0038a7a80e3001c549406d800e27c2035c003024d01a63d7800880cf000c0338f2f1e563c941a68d9300d23c14027c009186602f4027807103f2168440140699e563c840478f2480cf3c940de8f2a8023004400440659376002202bd0990011014e32d8008802f002432d809d0012005c80480650b4e24242f990a503b600b200bc00900ca169c75e90d702f2005c01a81b70001005e0298057002d0196004800700ca18fc3f586590cfa19fc0338fe9002609bc004800700ca1fac033863f0cb219f433f801320123fa440690a1053624ac0ea819700062702009c01303cd019e8508e01069a4252032d0a1212a0d347008fe92142) (q (ReplayFast.packedGroup 6 0x161c04e800700b605ba007c0ab013a00042c392090141002e005800f0cc2000400e8003016202849e2853101bd003e038800b8006000400e803d02364f140ac871316e221b4298812a801302440004007800600f2002c01b00a900060018005000e02740008009001a02c2004c009000a001c04e8001001a01940394009800a001c2738001013a19840068022800b000c04e800b0116003c03280090026172c00285d68027000c03282770016072c15f8000801f000c00581e70bb6022c04e803d00ca0024002c81d1ac2318c0f380b500d2004433a8005032e02a405780e12195002604e800b03960004013807306122eda003c003000e00f4277811b0016072c15487130e3e0024000866102ae2fb2004d1530001001e001800f007a177c00581a30396004c154811b09de1c4c876871f000e03840049269069601cc0cb92ca800f002c0f18001012a001c4de8d3d014a01b2009c003007a002c1f382230396000401286610c762b3473282a9250a2df402384f3031610ac133871322b60394030802b02fa1aac2ec85b50c1211940c0400f8016072c00080ab159a011c27980d9027d002e00180170a86002c01080010cc202740d7801f029a038c13b8013001e00a403e811d264d00a604e800d0001007e04e858d0002003404a4017803e00a400f80b301f6000405580171685007e00f8001005a2d6c0038690805b002c016802f012900b6000809d001600e456684f3005601442e5855f0c2e03ec016917703fe3992016c001000e06a40fa402b8006036413b401f801600ac01680030002198404e80ab005e0254004814504ee007a017c01103a500b6001802b001600043308543013a47940d7858d22b60254071827702261aaa015c2ed000100a68fd867d00d1004e009812100f20f14952820d06ce047a005c0650015008e092870a803f04b4993807c8017000c000800b15fa0964039400b800600f404e827700d219f4005801f027e24fc0d480a0803f01a433a80b501fe157c0088623032e025c82d400b8006027401e800100163eb47f281db032e004417680aa8017000c01e809d00d219fc7d68fd11fca076c00581971f8a0a44008805902810006436800300ca09dc000809d16ca076c570910680030194014809d0056007c0088029273e00ac0fb802d004602d4014802b273e004c0fb802d0bba032433f8123043a33b4000402d82ca115482a4001800600a47ce81cb0bba004c13b818d05521c74339800100061774064867f02462d5c10e816508aa437c0cb80f880034e5c3568001134100ae2ee81108053000c04e806504ee277c9879326803f004402e4015816a331c47e8c36801b223c8f240078052001c2f585ed0cc200541769153003e056400687210e461c54154854700ed00a60038661258e175438c871322b61e7c38f817305aa117c1a591530d5611fc24880b0800f001c00ac5e50141001e176803f0bca17ac2f68567013a004c09a80a105da2b348a9800d0e421c8c0c587150e561cf415483130396073402281ff005a0a2c1428acd05da00340c58159002a177401480fd05c2097c0b58dab000e3dea014c8bf14721f941654025826a004a00fc52d05da18e400682b3020e062c39087250e461c543d2873d23ca15bc189806300bd00060a88000803b030c000401b88c2031400d8b6504724f1200dc05b04d9005600a80171396006656684f301b1005e56684f309ea04e200ac2890139004e0448000801f19fc33e93e9003209c492a8152800b1ab46b0918d18c601340028034801704dc0a34007810e3fa2000c0d30cfa19fc000800727d2002c00d8131003204f4625824a801700049f480530076000c0458015002e002c0cb800f002602dc4e540139fd2004c012801e801f0fd40f6800e8017000404593e9001641ac8f09320801701f401d80011396034c33a80b500162b3417684f52112062404f40178006270400180b100a6161c102809c802b034c33a8001016a00bc04b8189001600ec0038115000609dc330805325f61aac8ad88f709ea07e406881950116161c0189074800f02ec066800100a600ec00181f9185604c4048801d10060b440034013801e0052005c013001600bc09b813d0116034c024867d0002312c42c400b8076004c0978017006e002c0819032802700cc06780910166021406280030cfe19f4098809d16ca00a458d801300b600ac848403380a60004021827f009600cc01d8040806720a401980d28097432c414814b02f6034a019c67f0cfa021c00c8032808341dc839804116ad010e0fc80008083000c0cb8820806f000c01d80288067079c08b8040806342ac04381e702822364806402f8122033a015d033048e22a2009d0731fd2004c805825f11b20502014cb57032e2c6a013c2ed00e5007e5c68016801f003c6ff81912119003e047834d1bf9002e0128e03038e425a003c081019500160078003001603cc00280071fc23f640478fd5009e3ed2003c00b01e6000c01b800500ce05d400580f3000a03ac7408003006e39bc03340058176002c07580f3003e000c01b800700ae00a401380050062145408d8afc800f00cc00e802b0d1e00bc09980b502a2021433f8006806f00bc00e81268053009c01880a702da05d476540278052002c079803701ce009a01bc031005e002c00f8033003a) (ReplayFast.packedGroup 2 0x40048003001600140078003013a00345ad40038022000600580030002024c003809500322db2003c01300060004049800b012a001c6438b4a8027000c0008093000b002c5b640038006004c01e800f002a065c0028b42802b000c01e93c50e361dc4389871f21da046c277848908be00545b240138002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31474 : (runProg 6 (evenMask 217) (s31474,get4 s31474 0) p31474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h19 h26 h27 h28 h30 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4046 u127 127),(R Z7515 u99 99),(R u1 Z4 1)⟩,⟨Z986,Z5537,Z986,Z986⟩,⟨Z1951,(R Z6132 u28 28),Z1951,Z1951⟩,⟨(R u57 Z2939 57),(R Z6843 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4580 u56 56) u120 120),Z7732,(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z5639 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2147,Z6368,Z2147,Z2147⟩,⟨(R u126 Z3204 126),(R Z6941 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4842,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1582,(R Z5773 u127 127),Z1582,Z1582⟩,⟨Z2429,(R Z6536 u28 28),Z2429,Z2429⟩,⟨Z3517,(R Z7099 u19 19),Z3517,Z3517⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5174 u84 84) u117 117),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1764,(R Z5968 u77 77),Z1764,Z1764⟩,⟨(R Z2663 u99 99),Z6731,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3735,(R (R Z7339 u77 77) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4372,(R Z7579 u19 19),(R u65 Z24 65)⟩,⟨(R Z1075 u117 117),Z5566,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6866 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,(R (R Z4664 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),Z289⟩,⟨(R (R Z1234 u84 84) u120 120),Z5670,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6412 u19 19) u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3320,(R Z6996 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4898 u56 56) u117 117) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1641,(R Z5819 u117 117),Z1641,Z1641⟩,⟨(R (R Z2501 u108 108) u110 110),Z6580,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3574,Z7147,Z3574,Z3574⟩⟩,⟨⟨(R u14 Z759 14),(R Z5234 u127 127),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1828,(R Z6002 u99 99),Z1828,Z1828⟩,⟨Z2694,Z6756,Z2694,Z2694⟩,⟨Z3782,(R Z7390 u77 77),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4431,(R Z7604 u19 19),(R u1 Z41 1)⟩,⟨Z1108,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1108,Z1108⟩,⟨Z2052,(R (R Z6268 u77 77) u99 99),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6887,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7801 u99 99),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5715,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2265 u43 43),(R Z6448 u19 19),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3359,(R (R Z7055 u19 19) u77 77),Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z5108 u84 84),Z555,Z555⟩,⟨(R u65 Z1692 65),(R Z5839 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),(R (R Z6638 u99 99) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,(R Z7211 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5274 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6040 u77 77),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2738,(R (R Z6780 u19 19) u80 80),Z2738,Z2738⟩,⟨Z3854,(R (R Z7437 u80 80) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4523,(R Z7633 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5610,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6315 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6919 u19 19) u77 77),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4765 u56 56) u84 84) u120 120),Z7846,(R u7 Z340 7)⟩,⟨(R u126 Z1535 126),(R Z5743 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),(R Z6494 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,(R Z7077 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z605 14),(R Z5140 u84 84),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1746,(R (R Z5859 u117 117) u127 127),Z1746,Z1746⟩,⟨Z2610,(R Z6700 u108 108),Z2610,Z2610⟩,⟨Z3690,(R (R Z7302 u77 77) u80 80),Z3690,Z3690⟩⟩,⟨⟨Z897,Z5509,Z897,Z897⟩,⟨(R Z1921 u117 117),Z6092,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6810 u19 19),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3879,(R (R Z7479 u80 80) u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4160 u84 84),(R Z7526 u28 28),(R u1 Z10 1)⟩,⟨Z1032,(R Z5541 u127 127),Z1032,Z1032⟩,⟨Z1963,Z6148,Z1963,Z1963⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6849 u99 99),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4627,(R (R Z7737 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5644 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2159 u58 58),Z6378,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3229,(R Z6955 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z427 65),Z4863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1603 u127 127),(R Z5778 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2440 107),(R (R Z6544 u28 28) u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,(R Z7105 u19 19),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u43 43),Z5976,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,(R Z6735 u19 19),Z2668,Z2668⟩,⟨Z3750,(R (R (R Z7355 u28 28) u77 77) u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4393,(R (R Z7588 u19 19) u28 28),(R u65 Z28 65)⟩,⟨Z1082,Z5570,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6200,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6872,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z296,(R (R Z4682 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),Z296⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5693,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,(R (R Z6422 u19 19) u99 99),Z2253,Z2253⟩,⟨Z3326,(R Z7012 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5061 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1654,(R Z5824 u117 117),Z1654,Z1654⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6594,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3589,(R Z7159 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u14 Z774 14),(R Z5246 u127 127),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1832,Z6012,Z1832,Z1832⟩,⟨(R Z2713 u120 120),(R Z6765 u77 77),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3801,(R (R Z7398 u19 19) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4456 u117 117),(R (R Z7613 u19 19) u99 99),(R u65 Z62 65)⟩,⟨Z1114,Z5591,Z1114,Z1114⟩,⟨Z2058,(R Z6284 u77 77),Z2058,Z2058⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4720 u117 117) u127 127),Z7809,(R u71 Z328 71)⟩,⟨Z1461,(R (R Z5729 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2310,Z6460,Z2310,Z2310⟩,⟨Z3380,(R Z7060 u77 77),Z3380,Z3380⟩⟩,⟨⟨Z564,(R Z5115 u84 84),Z564,Z564⟩,⟨(R Z1706 u99 99),(R Z5843 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2576,Z6656,Z2576,Z2576⟩,⟨Z3642,(R Z7244 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z859,Z5292,Z859,Z859⟩,⟨Z1871,(R Z6050 u19 19),Z1871,Z1871⟩,⟨Z2745,(R (R Z6789 u80 80) u108 108),Z2745,Z2745⟩,⟨Z3861,(R (R Z7448 u28 28) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4542 u56 56) u120 120),(R Z7646 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R (R Z6324 u80 80) u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6923 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4776,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1554 27),(R (R Z5750 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 Z2362 62),(R Z6508 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3452,Z7083,Z3452,Z3452⟩⟩,⟨⟨Z625,(R Z5149 u84 84),Z625,Z625⟩,⟨Z1752,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1752,Z1752⟩,⟨Z2619,Z6712,Z2619,Z2619⟩,⟨Z3706,(R (R Z7313 u77 77) u99 99),Z3706,Z3706⟩⟩,⟨⟨(R Z913 u84 84),Z5514,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z6104,Z1925,Z1925⟩,⟨Z2840,(R (R Z6814 u19 19) u108 108),Z2840,Z2840⟩,⟨Z3883,(R Z7489 u19 19),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7538,(R u1 Z16 1)⟩,⟨Z1046,(R (R Z5548 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z1974 u110 110),Z6162,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6856 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4639 u56 56) u120 120),(R (R Z7744 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5650 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6386 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3233 u64 64),(R Z6969 u19 19),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4867 u127 127),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1614,(R Z5782 u127 127),Z1614,Z1614⟩,⟨Z2461,(R (R Z6554 u28 28) u108 108),Z2461,Z2461⟩,⟨Z3550,(R Z7124 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨Z2675,(R Z6741 u99 99),Z2675,Z2675⟩,⟨Z3759,(R (R Z7360 u28 28) u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4412 u56 56) u120 120),(R (R Z7592 u19 19) u28 28),(R u65 Z32 65)⟩,⟨Z1095,(R Z5576 u127 127),Z1095,Z1095⟩,⟨(R u71 Z2013 71),(R (R Z6236 u77 77) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6878 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4688,Z7771,(R u7 Z306 7)⟩,⟨(R u27 Z1360 27),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2257,(R Z6430 u19 19),Z2257,Z2257⟩,⟨Z3337,Z7039,Z3337,Z3337⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5069 u84 84) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1658 u80 80),(R (R Z5829 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2518 57),(R Z6604 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7167 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z811,Z5262,Z811,Z811⟩,⟨Z1836,Z6022,Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6770 u77 77),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3808,(R (R (R Z7413 u19 19) u28 28) u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R Z7622 u19 19),(R u65 Z66 65)⟩,⟨Z1119,Z5596,Z1119,Z1119⟩,⟨Z2071,(R Z6296 u80 80),Z2071,Z2071⟩,⟨Z3106,Z6895,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7824 u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5734 u117 117),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2319,(R Z6468 u99 99),Z2319,Z2319⟩,⟨Z3386,(R Z7067 u77 77),Z3386,Z3386⟩⟩,⟨⟨Z580,(R Z5121 u84 84),Z580,Z580⟩,⟨Z1726,(R Z5848 u117 117),Z1726,Z1726⟩,⟨(R Z2585 u58 58),Z6672,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3649,Z7262,Z3649,Z3649⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5300 u56 56) u120 120),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z6795,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,(R Z7459 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z162,Z4548,(R Z7692 u28 28),Z162⟩,⟨(R u71 Z1161 71),Z5626,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z6342 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R (R Z6928 u77 77) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4814,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u27 Z1564 27),Z5762,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6516,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3458,(R Z7088 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1756,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1756,Z1756⟩,⟨Z2643,(R Z6716 u80 80),Z2643,Z2643⟩,⟨Z3713,(R (R Z7323 u19 19) u77 77),Z3713,Z3713⟩⟩,⟨⟨Z956,(R (R Z5518 u56 56) u120 120),Z956,Z956⟩,⟨Z1931,Z6116,Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z6820,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z3980 u84 84),(R (R Z7494 u19 19) u99 99),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4243 u56 56) u120 120),(R Z7569 u19 19),(R u65 Z20 65)⟩,⟨Z1054,Z5561,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z6176 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4648 u127 127),(R (R Z7751 u28 28) u99 99),(R u14 Z261 14)⟩,⟨(R Z1229 u84 84),Z5656,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),(R Z6404 u19 19),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R Z6982 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4888 u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1633,(R (R Z5786 u56 56) u120 120),Z1633,Z1633⟩,⟨(R Z2477 u64 64),(R Z6568 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3568,(R Z7135 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z5994,Z1824,Z1824⟩,⟨Z2682,(R Z6749 u80 80),Z2682,Z2682⟩,⟨Z3764,(R Z7375 u77 77),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4419 u127 127),(R (R Z7596 u19 19) u28 28),(R u1 Z36 1)⟩,⟨Z1104,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1104,Z1104⟩,⟨(R Z2024 u99 99),(R Z6252 u77 77),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3029 57),Z6883,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4700 u56 56) u120 120),(R Z7783 u108 108),(R u71 Z319 71)⟩,⟨Z1439,Z5711,Z1439,Z1439⟩,⟨Z2261,(R Z6440 u19 19),Z2261,Z2261⟩,⟨Z3352,Z7044,Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z5102 u84 84),Z548,Z548⟩,⟨(R u1 Z1668 1),(R (R Z5834 u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z6622,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R (R Z7184 u77 77) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z843 65),Z5269,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z6030,Z1857,Z1857⟩,⟨Z2723,(R Z6774 u77 77),Z2723,Z2723⟩,⟨Z3824,(R (R Z7421 u19 19) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4500 u117 117),(R (R Z7627 u19 19) u108 108),(R u65 Z70 65)⟩,⟨Z1125,(R (R Z5605 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z2080 u120 120),(R Z6308 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3120 u108 108),Z6899,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4751 u84 84),Z7835,(R u7 Z336 7)⟩,⟨(R Z1497 u77 77),(R Z5739 u117 117),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6484,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3424,(R (R Z7072 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5126 u84 84) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1740,(R Z5852 u127 127),Z1740,Z1740⟩,⟨Z2598,Z6682,Z2598,Z2598⟩,⟨Z3670,(R (R (R Z7297 u28 28) u77 77) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u26 Z878 26),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1902,(R Z6076 u99 99),Z1902,Z1902⟩,⟨(R Z2795 u56 56),(R Z6806 u19 19),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3875,(R (R Z7469 u80 80) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z182,Z4564,(R Z7705 u99 99),Z182⟩,⟨(R u71 Z1169 71),(R Z5634 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6354,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3199 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R (R Z4823 u56 56) u120 120),Z387,Z387⟩,⟨(R u27 Z1571 27),Z5768,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2423 u43 43),Z6526,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3473,(R Z7095 u19 19),Z3473,Z3473⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1760,Z5956,Z1760,Z1760⟩,⟨Z2657,Z6720,Z2657,Z2657⟩,⟨Z3727,(R (R Z7329 u19 19) u77 77),Z3727,Z3727⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5525,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1940,Z6126,Z1940,Z1940⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6831,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4018,(R Z7502 u28 28),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4136 u84 84),(R Z7518 u108 108),(R u1 Z5 1)⟩,⟨Z989,(R Z5538 u117 117),Z989,Z989⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4582,(R Z7733 u28 28),(R Z191 u84 84)⟩,⟨Z1177,(R (R Z5640 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2151,Z6370,Z2151,Z2151⟩,⟨(R u126 Z3206 126),(R (R Z6942 u80 80) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4846 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1600 u91 91),(R Z5775 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2432 107),(R Z6538 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R (R Z7100 u19 19) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R (R Z5175 u56 56) u84 84) u120 120),Z705,Z705⟩,⟨(R Z1787 u43 43),(R Z5970 u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2664 u99 99),(R Z6732 u77 77),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3737,(R (R Z7346 u77 77) u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4390,(R (R Z7581 u19 19) u99 99),(R u65 Z25 65)⟩,⟨Z1076,Z5567,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6867 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4666,(R Z7761 u28 28),Z292⟩,⟨(R u121 Z1279 121),(R (R Z5684 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6416 u19 19),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3322,(R (R Z6997 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4900 u117 117) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1643,(R (R Z5820 u56 56) u120 120),Z1643,Z1643⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6584,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3575,(R Z7148 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u14 Z761 14),Z5241,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1829,(R Z6004 u99 99),Z1829,Z1829⟩,⟨Z2695,Z6759,Z2695,Z2695⟩,⟨Z3783,(R (R Z7393 u77 77) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4439,(R (R Z7605 u19 19) u99 99),(R u1 Z42 1)⟩,⟨Z1109,(R Z5586 u127 127),Z1109,Z1109⟩,⟨(R Z2053 u56 56),(R Z6272 u77 77),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6888 u19 19),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7803,(R u71 Z325 71)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5725,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2267 u43 43),Z6450,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3372,(R Z7056 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z557,(R (R Z5111 u84 84) u117 117),Z557,Z557⟩,⟨(R u65 Z1694 65),(R (R Z5840 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6644 u99 99),Z2560,Z2560⟩,⟨Z3632,(R (R Z7217 u19 19) u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1867 u99 99),(R Z6044 u80 80),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2740,(R (R Z6783 u28 28) u80 80),Z2740,Z2740⟩,⟨Z3858,(R (R Z7440 u80 80) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4530,(R Z7636 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5611,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z6316 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6920 u77 77),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4767 u84 84) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R (R Z5744 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2356 62),Z6500,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R (R Z7078 u80 80) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z606 14),(R Z5141 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1749,(R (R Z5860 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2611,Z6704,Z2611,Z2611⟩,⟨Z3691,(R (R (R Z7303 u77 77) u80 80) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z909,Z5510,Z909,Z909⟩,⟨(R Z1922 u117 117),Z6094,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,(R (R Z6811 u19 19) u99 99),Z2825,Z2825⟩,⟨Z3880,(R Z7481 u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4172 u84 84),(R (R Z7527 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z1038,Z5543,Z1038,Z1038⟩,⟨Z1969,Z6152,Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6850,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4635 u117 117),(R Z7740 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R Z5646 u127 127),Z1199,Z1199⟩,⟨(R Z2161 u58 58),Z6380,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3230,(R Z6960 u19 19),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z428 65),(R Z4864 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5779 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6548 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7107,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R Z5181 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u43 43),(R Z5978 u19 19),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2669,(R Z6738 u28 28),Z2669,Z2669⟩,⟨Z3754,(R (R Z7356 u28 28) u77 77),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4396,(R (R Z7589 u19 19) u28 28),(R u65 Z29 65)⟩,⟨Z1083,(R Z5571 u127 127),Z1083,Z1083⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4683 u56 56) u120 120),(R Z7766 u28 28),(R Z297 u78 78)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5695 u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,(R (R Z6424 u19 19) u99 99),Z2254,Z2254⟩,⟨Z3327,(R (R Z7018 u99 99) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z493,(R Z5066 u84 84),Z493,Z493⟩,⟨(R Z1655 u80 80),(R (R Z5825 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2507,Z6596,Z2507,Z2507⟩,⟨Z3591,(R Z7163 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z775,Z5248,Z775,Z775⟩,⟨Z1833,(R Z6014 u108 108),Z1833,Z1833⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6766 u19 19) u77 77),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R (R Z7407 u80 80) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4458 u56 56) u120 120),(R (R (R Z7614 u19 19) u99 99) u108 108),(R u65 Z63 65)⟩,⟨Z1115,Z5592,Z1115,Z1115⟩,⟨Z2061,(R Z6288 u77 77),Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4722 u56 56) u120 120),(R Z7813 u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5730,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2313,Z6462,Z2313,Z2313⟩,⟨Z3382,(R (R Z7061 u77 77) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z572 u28 28),(R Z5116 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,(R (R Z5844 u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2581 u58 58),(R Z6660 u108 108),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3644,(R Z7252 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z5295 u56 56) u120 120),Z864,Z864⟩,⟨Z1876,(R Z6052 u19 19),Z1876,Z1876⟩,⟨Z2772,(R Z6791 u80 80),Z2772,Z2772⟩,⟨Z3862,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4543 u56 56) u120 120),(R (R Z7648 u28 28) u108 108),Z141⟩,⟨(R u7 Z1145 7),Z5615,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2105 u43 43),(R Z6328 u80 80),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6924 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4777,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1557,Z1557⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6510,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z653 14),(R Z5150 u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1753,(R (R Z5866 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2630,Z6713,Z2630,Z2630⟩,⟨Z3707,(R (R Z7316 u77 77) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5515,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1926,(R Z6108 u77 77),Z1926,Z1926⟩,⟨Z2842,(R Z6816 u19 19),Z2842,Z2842⟩,⟨Z3886,(R Z7490 u19 19),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7562 u108 108),(R u1 Z17 1)⟩,⟨Z1047,Z5549,Z1047,Z1047⟩,⟨(R Z1975 u110 110),Z6164,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),Z6857,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4640 u56 56) u120 120),(R Z7746 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6392,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R Z3234 u64 64),(R Z6972 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4882 u127 127),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R Z6555 u28 28) u108 108),Z2463,Z2463⟩,⟨Z3563,(R Z7128 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5188 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z5988,Z1821,Z1821⟩,⟨Z2676,Z6743,Z2676,Z2676⟩,⟨Z3760,(R (R Z7366 u77 77) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R (R (R Z7593 u19 19) u28 28) u108 108),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R Z5577 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6240 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6879 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4696 u117 117),(R Z7772 u108 108),(R u7 Z315 7)⟩,⟨(R (R u27 (R (R Z1363 u19 19) u25 25) 27) u28 28),(R (R Z5704 u117 117) u127 127),(R (R u27 (R (R Z1363 u19 19) u25 25) 27) u28 28),(R (R u27 (R (R Z1363 u19 19) u25 25) 27) u28 28)⟩,⟨Z2258,(R Z6432 u19 19),Z2258,Z2258⟩,⟨Z3339,(R Z7040 u19 19),Z3339,Z3339⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1659,(R Z5831 u127 127),Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z6614 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3596,(R Z7169 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z5264 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6771 u77 77),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,(R (R (R Z7416 u19 19) u80 80) u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4467 u127 127),(R (R Z7623 u19 19) u108 108),(R u65 Z67 65)⟩,⟨Z1121,Z5598,Z1121,Z1121⟩,⟨Z2074,(R (R Z6300 u19 19) u80 80),Z2074,Z2074⟩,⟨Z3115,Z6896,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z7825 u99 99),(R u71 Z333 71)⟩,⟨Z1484,(R (R Z5735 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2320,Z6472,Z2320,Z2320⟩,⟨Z3388,(R Z7068 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z586,(R Z5122 u84 84),Z586,Z586⟩,⟨Z1729,(R (R Z5849 u117 117) u127 127),Z1729,Z1729⟩,⟨(R Z2586 u58 58),(R Z6674 u108 108),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3651,(R (R Z7293 u77 77) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u26 Z873 26),Z5301,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1893,Z6068,Z1893,Z1893⟩,⟨(R u62 Z2789 62),Z6798,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3868,(R (R Z7461 u80 80) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z163,(R Z4551 u127 127),(R (R Z7693 u28 28) u108 108),Z163⟩,⟨(R u71 Z1163 71),(R (R Z5629 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z6348 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6932 u80 80),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4815,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u27 Z1565 27),(R (R Z5765 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,(R Z6518 u108 108),Z2401,Z2401⟩,⟨Z3469,Z7089,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z659 14),(R Z5155 u84 84),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1757,(R (R Z5871 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2646,Z6717,Z2646,Z2646⟩,⟨Z3715,(R (R (R Z7325 u19 19) u77 77) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5519,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1934,(R Z6118 u19 19),Z1934,Z1934⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6822 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3996,(R (R Z7497 u19 19) u108 108),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4244 u56 56) u120 120),(R Z7572 u19 19),(R u65 Z21 65)⟩,⟨Z1070,(R Z5562 u117 117),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6178,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6861,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4660 u117 117),(R (R Z7752 u28 28) u99 99),(R u14 Z265 14)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5660 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2234 107),(R Z6406 u19 19),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6985 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4891 u56 56) u120 120),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1634,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1634,Z1634⟩,⟨(R Z2478 u64 64),Z6572,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3569,(R Z7136 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),Z5222,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨Z2686,(R Z6751 u19 19),Z2686,Z2686⟩,⟨Z3776,(R (R (R Z7379 u77 77) u99 99) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4420 u127 127),(R (R Z7601 u19 19) u108 108),(R u1 Z37 1)⟩,⟨Z1105,(R Z5582 u117 117),Z1105,Z1105⟩,⟨Z2030,(R (R Z6256 u28 28) u77 77),Z2030,Z2030⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6884,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4704,(R Z7787 u108 108),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5712,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2262,(R Z6442 u19 19),Z2262,Z2262⟩,⟨Z3353,(R Z7049 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z550,(R Z5103 u84 84),Z550,Z550⟩,⟨(R u1 Z1672 1),(R (R Z5835 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6626,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z7185 u77 77),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),Z5270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,Z6031,Z1860,Z1860⟩,⟨Z2729,(R (R Z6775 u77 77) u108 108),Z2729,Z2729⟩,⟨Z3830,(R (R Z7422 u19 19) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4502 u56 56) u120 120),(R (R Z7628 u19 19) u108 108),(R u65 Z71 65)⟩,⟨Z1126,Z5606,Z1126,Z1126⟩,⟨(R Z2081 u120 120),(R (R Z6310 u28 28) u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3121 u108 108),Z6900,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4755 u84 84),Z7841,(R u7 Z337 7)⟩,⟨(R Z1498 u77 77),(R (R Z5740 u56 56) u120 120),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6486,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3425,(R Z7073 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5134 u84 84) u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1741,(R (R Z5854 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2602,Z6688,Z2602,Z2602⟩,⟨Z3675,(R (R Z7298 u77 77) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z879 26),(R Z5308 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1918 u117 117),Z6078,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6807 u19 19),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z185,(R Z4576 u117 117),(R Z7708 u108 108),Z185⟩,⟨(R u71 Z1171 71),(R (R Z5635 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6356,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z6937 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4825 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1572 27),Z5769,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2426 u43 43),Z6530,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3475,(R Z7096 u19 19),Z3475,Z3475⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5170 u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨(R Z2660 u99 99),Z6722,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3729,(R (R Z7330 u19 19) u77 77),Z3729,Z3729⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5529 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1943,Z6128,Z1943,Z1943⟩,⟨(R (R Z2876 u120 120) u127 127),Z6838,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4020,(R Z7505 u99 99),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4140 u84 84),Z7521,(R u1 Z6 1)⟩,⟨(R (R Z992 u19 19) u28 28),(R (R Z5539 u56 56) u120 120),(R (R Z992 u19 19) u28 28),(R (R Z992 u19 19) u28 28)⟩,⟨Z1957,Z6140,Z1957,Z1957⟩,⟨(R u57 Z2943 57),(R Z6846 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4587 u127 127),(R (R Z7734 u28 28) u99 99),(R Z192 u84 84)⟩,⟨Z1182,Z5641,Z1182,Z1182⟩,⟨Z2154,(R Z6374 u99 99),Z2154,Z2154⟩,⟨(R u126 Z3208 126),(R Z6949 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5776 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u107 Z2434 107),(R Z6540 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,(R Z7102 u19 19),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5177 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5972 u80 80),Z1788,Z1788⟩,⟨(R Z2665 u99 99),(R Z6733 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3739,(R (R Z7349 u77 77) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4391,(R (R Z7584 u19 19) u108 108),(R u65 Z26 65)⟩,⟨Z1077,(R Z5568 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6869,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4671 u127 127),(R Z7762 u28 28),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5690 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6418 u19 19),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3323,(R Z6999 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4901 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1650,Z5821,Z1650,Z1650⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6588 u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3577,(R Z7153 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z5244 u56 56) u120 120),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1830,Z6006,Z1830,Z1830⟩,⟨Z2700,(R Z6760 u108 108),Z2700,Z2700⟩,⟨Z3789,(R (R Z7394 u77 77) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4440,(R (R Z7608 u19 19) u108 108),(R u1 Z43 1)⟩,⟨Z1110,Z5588,Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z6276 u77 77),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4716 u117 117),Z7806,(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5726,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,⟨Z3373,(R (R Z7058 u28 28) u77 77),Z3373,Z3373⟩⟩,⟨⟨Z559,(R (R (R Z5112 u56 56) u84 84) u120 120),Z559,Z559⟩,⟨(R u65 Z1695 65),Z5841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2564,(R Z6646 u99 99),Z2564,Z2564⟩,⟨Z3633,(R (R Z7223 u19 19) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),(R Z5288 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6046,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2741,(R (R Z6786 u80 80) u99 99),Z2741,Z2741⟩,⟨Z3859,(R Z7442 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4534,(R Z7639 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z5612,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z6320 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6921 u77 77),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4772,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6502,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3445,(R Z7081 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1750,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1750,Z1750⟩,⟨Z2612,Z6708,Z2612,Z2612⟩,⟨Z3692,(R Z7308 u77 77),Z3692,Z3692⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5511,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6098,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2836,(R Z6812 u19 19),Z2836,Z2836⟩,⟨Z3881,(R (R Z7484 u80 80) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4176 u84 84) u117 117),(R Z7528 u28 28),(R u1 Z14 1)⟩,⟨Z1041,Z5544,Z1041,Z1041⟩,⟨(R Z1971 u110 110),(R Z6154 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2950 121),Z6851,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4636 u117 117),(R (R Z7741 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1203,Z1203⟩,⟨(R Z2162 u58 58),Z6382,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3231,(R (R Z6961 u19 19) u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4865 u56 56) u120 120),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5780 u56 56) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2454,(R Z6550 u28 28),Z2454,Z2454⟩,⟨Z3546,(R Z7114 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5182 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z5980 u19 19),Z1818,Z1818⟩,⟨Z2670,Z6739,Z2670,Z2670⟩,⟨Z3756,(R (R Z7357 u28 28) u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4409 u56 56) u120 120),(R (R (R Z7590 u19 19) u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z1086,(R (R Z5574 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u71 Z2007 71),Z6224,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6875,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4684 u56 56) u120 120),(R Z7768 u28 28),(R Z298 u78 78)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5696,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2255,(R Z6426 u19 19),Z2255,Z2255⟩,⟨Z3328,(R Z7037 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z515 u43 43),(R Z5067 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1656 u80 80),Z5826,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7164,Z3593,Z3593⟩⟩,⟨⟨Z777,(R (R Z5255 u56 56) u120 120),Z777,Z777⟩,⟨Z1834,(R Z6016 u108 108),Z1834,Z1834⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6768 u77 77),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,(R Z7409 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4459 u56 56) u120 120),(R (R Z7616 u19 19) u99 99),(R u65 Z64 65)⟩,⟨Z1116,(R Z5594 u117 117),Z1116,Z1116⟩,⟨Z2067,(R Z6292 u77 77),Z2067,Z2067⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4723 u56 56) u120 120),Z7815,(R u71 Z330 71)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5732,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2316,Z6464,Z2316,Z2316⟩,⟨Z3384,(R Z7063 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z574,(R Z5117 u84 84),Z574,Z574⟩,⟨Z1723,(R Z5846 u127 127),Z1723,Z1723⟩,⟨(R Z2582 u58 58),Z6664,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3645,(R (R Z7253 u28 28) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u26 Z866 26),Z5296,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R Z6793 u19 19),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R (R Z7451 u28 28) u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4544 u56 56) u120 120),(R Z7656 u108 108),Z160⟩,⟨(R u7 Z1149 7),(R Z5616 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6332 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3181 62),(R (R Z6925 u77 77) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1560 27),(R Z5752 u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u62 Z2365 62),Z6512,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3455,(R Z7085 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u14 Z654 14),(R Z5151 u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1754,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1754,Z1754⟩,⟨(R Z2635 u19 19),Z6714,(R Z2635 u19 19),(R Z2635 u19 19)⟩,⟨Z3708,(R (R Z7320 u19 19) u77 77),Z3708,Z3708⟩⟩,⟨⟨(R Z915 u90 90),Z5516,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1927,(R Z6112 u80 80),Z1927,Z1927⟩,⟨Z2843,(R Z6817 u19 19),Z2843,Z2843⟩,⟨Z3895,(R (R Z7491 u19 19) u28 28),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4184 u84 84),Z7566,(R u1 Z18 1)⟩,⟨Z1049,(R Z5550 u127 127),Z1049,Z1049⟩,⟨(R Z1976 u110 110),Z6168,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2954 121),Z6858,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R (R Z7749 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R Z5652 u127 127),Z1210,Z1210⟩,⟨(R Z2187 u110 110),Z6394,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3302 126),(R Z6975 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4883,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5784 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z6562 u28 28),Z2472,Z2472⟩,⟨Z3564,(R Z7132 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z5990 u28 28),Z1822,Z1822⟩,⟨Z2680,(R Z6744 u108 108),Z2680,Z2680⟩,⟨Z3762,(R Z7367 u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4417 u127 127),(R (R Z7594 u19 19) u28 28),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),(R (R Z5578 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z6244 u19 19) u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6881,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4698 u56 56) u120 120),(R Z7777 u99 99),(R u7 Z317 7)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5705 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2259,(R (R Z6434 u19 19) u108 108),Z2259,Z2259⟩,⟨Z3341,Z7041,Z3341,Z3341⟩⟩,⟨⟨Z546,(R Z5071 u84 84),Z546,Z546⟩,⟨(R u1 Z1663 1),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z6616 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,(R Z7179 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5265 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,Z6026,Z1838,Z1838⟩,⟨Z2720,(R (R Z6772 u77 77) u99 99),Z2720,Z2720⟩,⟨Z3811,(R (R Z7418 u19 19) u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4468 u127 127),(R Z7625 u19 19),(R u65 Z68 65)⟩,⟨Z1123,Z5600,Z1123,Z1123⟩,⟨(R Z2077 u120 120),(R Z6304 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),(R Z6897 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z334,(R Z4730 u127 127),(R (R Z7827 u99 99) u108 108),Z334⟩,⟨Z1495,Z5736,Z1495,Z1495⟩,⟨Z2332,Z6476,Z2332,Z2332⟩,⟨Z3390,(R (R Z7069 u19 19) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5123 u84 84) u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1734,(R (R Z5850 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2589,(R Z6676 u108 108),Z2589,Z2589⟩,⟨Z3663,(R (R (R Z7294 u19 19) u77 77) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u26 Z875 26),(R Z5302 u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1894,Z6072,Z1894,Z1894⟩,⟨(R u62 Z2790 62),(R Z6802 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R Z7463 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z164,Z4560,(R Z7694 u28 28),Z164⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6350 u19 19),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),(R (R Z6933 u19 19) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4816,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u27 Z1566 27),Z5766,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R Z6520 u108 108),Z2404,Z2404⟩,⟨Z3471,Z7090,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5156 u84 84) u127 127),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1758,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1758,Z1758⟩,⟨Z2648,(R Z6718 u19 19),Z2648,Z2648⟩,⟨Z3725,(R (R Z7326 u19 19) u77 77),Z3725,Z3725⟩⟩,⟨⟨(R Z966 u84 84),(R Z5520 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R Z6120 u19 19),Z1936,Z1936⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6825 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4010,(R Z7499 u19 19),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R Z7575 u19 19),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R Z5563 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z6180,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6864 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4662 u56 56) u120 120),(R (R Z7753 u28 28) u99 99),(R u14 Z267 14)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5661,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6408 u19 19),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3318,(R Z6988 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z470,Z4892,Z470,Z470⟩,⟨Z1637,(R Z5788 u127 127),Z1637,Z1637⟩,⟨(R Z2480 u64 64),(R Z6574 u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3570,(R Z7141 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),Z5227,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,Z5998,Z1826,Z1826⟩,⟨(R Z2689 u56 56),(R Z6754 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3778,(R (R Z7381 u77 77) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4422,(R Z7602 u19 19),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z5583 u117 117) u127 127),Z1106,Z1106⟩,⟨Z2035,(R Z6260 u77 77),Z2035,Z2035⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6885 u77 77),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4706 u127 127),(R Z7798 u99 99),(R u71 Z321 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5713 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2263 u43 43),(R Z6444 u19 19),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3355,(R (R Z7053 u77 77) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z5105 u84 84),Z551,Z551⟩,⟨(R u1 Z1674 1),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R Z6632 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R (R Z7192 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z6032,Z1863,Z1863⟩,⟨Z2731,(R Z6777 u77 77),Z2731,Z2731⟩,⟨Z3833,(R (R Z7424 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4504 u56 56) u120 120),(R (R Z7629 u19 19) u108 108),Z88⟩,⟨Z1127,(R Z5607 u127 127),Z1127,Z1127⟩,⟨(R Z2082 u120 120),(R (R Z6311 u28 28) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3123 u108 108),(R Z6913 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4761 u84 84),(R Z7843 u108 108),(R u7 Z338 7)⟩,⟨(R Z1499 u77 77),Z5741,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2347 u77 77),Z6488,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3427,(R Z7074 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1743,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1743,Z1743⟩,⟨Z2607,(R Z6694 u108 108),Z2607,Z2607⟩,⟨Z3677,(R (R Z7299 u77 77) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5310 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1919,Z6080,Z1919,Z1919⟩,⟨(R u126 Z2816 126),(R (R Z6808 u19 19) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,(R (R Z7472 u80 80) u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4578 u56 56) u120 120),(R Z7719 u108 108),(R Z188 u84 84)⟩,⟨(R u71 Z1172 71),Z5636,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨(R u126 Z3201 126),(R Z6938 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4828,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1577,(R (R Z5771 u56 56) u120 120),Z1577,Z1577⟩,⟨(R Z2427 u43 43),Z6532,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3491,(R (R Z7097 u19 19) u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5171 u84 84) u127 127),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1762,Z5960,Z1762,Z1762⟩,⟨Z2661,(R Z6724 u99 99),Z2661,Z2661⟩,⟨Z3732,(R Z7332 u77 77),Z3732,Z3732⟩⟩,⟨⟨Z982,(R Z5531 u127 127),Z982,Z982⟩,⟨Z1948,(R Z6130 u28 28),Z1948,Z1948⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6840 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4038 u56 56) u120 120),(R Z7508 u108 108),(R (R Z4038 u56 56) u120 120),(R (R Z4038 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4150 u84 84),(R (R Z7524 u28 28) u99 99),(R u1 Z7 1)⟩,⟨Z1023,Z5540,Z1023,Z1023⟩,⟨Z1962,(R Z6144 u99 99),Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z6848,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,(R Z4588 u127 127),(R Z7735 u28 28),Z194⟩,⟨Z1187,(R Z5642 u127 127),Z1187,Z1187⟩,⟨(R Z2157 u58 58),(R Z6376 u99 99),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6952 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5777,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u107 Z2438 107),(R (R Z6542 u28 28) u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R (R Z7103 u19 19) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R Z5178 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u43 43),Z5974,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,Z6734,Z2666,Z2666⟩,⟨Z3741,(R (R Z7353 u28 28) u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4392,(R Z7586 u19 19),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z5569 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6870 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4674,(R (R Z7764 u28 28) u108 108),(R Z295 u78 78)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5692 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6420 u19 19),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3325,(R Z7005 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5060 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1653 u80 80),(R Z5822 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6592,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3579,(R (R Z7154 u99 99) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u14 Z771 14),Z5245,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨Z2706,(R (R Z6764 u77 77) u80 80),Z2706,Z2706⟩,⟨Z3799,(R Z7397 u77 77),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4452,(R (R Z7612 u19 19) u99 99),(R u1 Z45 1)⟩,⟨Z1113,Z5590,Z1113,Z1113⟩,⟨Z2057,(R (R Z6280 u77 77) u108 108),Z2057,Z2057⟩,⟨(R (R Z3092 u58 58) u64 64),Z6890,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4718 u117 117) u127 127),(R Z7808 u108 108),(R u71 Z327 71)⟩,⟨Z1447,(R Z5728 u117 117),Z1447,Z1447⟩,⟨Z2304,(R Z6456 u28 28),Z2304,Z2304⟩,⟨Z3375,(R Z7059 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z561,(R (R Z5114 u84 84) u127 127),Z561,Z561⟩,⟨(R u65 Z1703 65),(R Z5842 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,(R Z6652 u99 99),Z2573,Z2573⟩,⟨Z3635,(R Z7228 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5289 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6048,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2744,(R Z6788 u80 80),Z2744,Z2744⟩,⟨Z3860,(R (R Z7444 u28 28) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4540 u117 117),(R Z7643 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5613 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R (R Z6322 u80 80) u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6922 u28 28) u77 77),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4774,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,(R Z5748 u117 117),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R Z6506 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,(R Z7082 u19 19),Z3451,Z3451⟩⟩,⟨⟨Z615,(R Z5146 u84 84),Z615,Z615⟩,⟨Z1751,(R Z5862 u127 127),Z1751,Z1751⟩,⟨Z2613,Z6710,Z2613,Z2613⟩,⟨Z3696,(R Z7309 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5513,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,Z6100,Z1924,Z1924⟩,⟨Z2839,(R Z6813 u19 19),Z2839,Z2839⟩,⟨Z3882,(R (R Z7485 u80 80) u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7535 u108 108),(R u1 Z15 1)⟩,⟨Z1044,Z5545,Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z6160,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6852 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4638 u56 56) u120 120),(R Z7743 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5649 u117 117) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,Z6384,Z2171,Z2171⟩,⟨(R Z3232 u64 64),(R (R Z6967 u19 19) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,Z4866,Z440,Z440⟩,⟨Z1606,Z5781,Z1606,Z1606⟩,⟨Z2459,(R Z6552 u28 28),Z2459,Z2459⟩,⟨Z3547,(R Z7118 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5984,Z1819,Z1819⟩,⟨Z2674,Z6740,Z2674,Z2674⟩,⟨Z3757,(R (R (R Z7358 u28 28) u77 77) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4411 u56 56) u120 120),(R (R Z7591 u19 19) u28 28),(R u65 Z31 65)⟩,⟨Z1088,Z5575,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6226,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6876,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4686,(R Z7769 u99 99),(R u7 Z305 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5699 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z6428 u19 19),Z2256,Z2256⟩,⟨Z3333,(R Z7038 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u107 Z523 107),(R Z5068 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1657 u80 80),(R Z5828 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2512 57),(R Z6602 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7165,Z3594,Z3594⟩⟩,⟨⟨Z783,Z5258,Z783,Z783⟩,⟨Z1835,Z6020,Z1835,Z1835⟩,⟨(R Z2716 u84 84),(R (R Z6769 u28 28) u77 77),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,(R (R Z7412 u19 19) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4460 u56 56) u120 120),(R Z7621 u19 19),(R u65 Z65 65)⟩,⟨Z1118,(R (R Z5595 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2069,(R Z6294 u80 80),Z2069,Z2069⟩,⟨Z3104,(R Z6894 u99 99),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4724 u56 56) u120 120),(R (R Z7823 u99 99) u108 108),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),Z5733,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2318,(R Z6466 u99 99),Z2318,Z2318⟩,⟨Z3385,(R (R Z7064 u77 77) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z575,(R Z5120 u84 84),Z575,Z575⟩,⟨Z1724,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1724,Z1724⟩,⟨(R Z2584 u58 58),Z6666,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3647,(R Z7261 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z868,(R Z5299 u117 117),Z868,Z868⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨(R u62 Z2780 62),Z6794,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,(R (R Z7457 u80 80) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z161,Z4546,Z7659,Z161⟩,⟨(R u71 Z1158 71),Z5625,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6340 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3182 62),(R Z6927 u77 77),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4782,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1563,Z5761,Z1563,Z1563⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6514,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3456,Z7087,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z5153 u84 84) u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1755,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1755,Z1755⟩,⟨(R Z2637 u19 19),(R Z6715 u77 77),(R Z2637 u19 19),(R Z2637 u19 19)⟩,⟨Z3710,(R (R (R Z7322 u19 19) u28 28) u77 77),Z3710,Z3710⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5517 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨(R Z2848 u56 56),Z6818,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3966,(R Z7492 u19 19),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4188 u84 84) u127 127),(R (R Z7568 u19 19) u28 28),(R u65 Z19 65)⟩,⟨Z1051,Z5559,Z1051,Z1051⟩,⟨Z1977,(R Z6172 u77 77),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6859 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4647 u127 127),(R (R (R Z7750 u28 28) u99 99) u108 108),Z247⟩,⟨Z1222,Z5655,Z1222,Z1222⟩,⟨(R (R Z2188 u108 108) u110 110),Z6395,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R Z6978 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4886 u56 56) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5785 u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6566 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3566,(R (R Z7133 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,(R Z5992 u28 28),Z1823,Z1823⟩,⟨Z2681,(R Z6748 u77 77),Z2681,Z2681⟩,⟨Z3763,(R Z7372 u77 77),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R Z4418 u127 127),(R (R Z7595 u19 19) u28 28),Z35⟩,⟨Z1103,(R Z5580 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z6248 u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6882,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4699 u56 56) u120 120),(R (R Z7778 u99 99) u108 108),(R u71 Z318 71)⟩,⟨(R (R u27 (R (R Z1365 u19 19) u25 25) 27) u28 28),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R u27 (R (R Z1365 u19 19) u25 25) 27) u28 28),(R (R u27 (R (R Z1365 u19 19) u25 25) 27) u28 28)⟩,⟨Z2260,(R (R Z6436 u19 19) u108 108),Z2260,Z2260⟩,⟨Z3351,(R Z7043 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z547,(R (R Z5072 u84 84) u127 127),Z547,Z547⟩,⟨(R u1 Z1666 1),(R Z5833 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6620,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R (R Z7181 u77 77) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,Z6028,Z1856,Z1856⟩,⟨Z2722,(R Z6773 u77 77),Z2722,Z2722⟩,⟨Z3823,(R (R (R Z7419 u19 19) u80 80) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4494,(R Z7626 u19 19),(R u65 Z69 65)⟩,⟨Z1124,Z5602,Z1124,Z1124⟩,⟨(R Z2079 u120 120),(R Z6306 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3119,Z6898,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z335 7),(R Z4732 u127 127),(R (R Z7828 u99 99) u108 108),(R u7 Z335 7)⟩,⟨(R Z1496 u77 77),(R Z5737 u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6480 u108 108),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3422,(R Z7070 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1735,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1735,Z1735⟩,⟨Z2596,Z6680,Z2596,Z2596⟩,⟨Z3665,(R (R Z7295 u77 77) u80 80),Z3665,Z3665⟩⟩,⟨⟨Z877,(R (R Z5304 u56 56) u120 120),Z877,Z877⟩,⟨Z1897,(R Z6074 u99 99),Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6805,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3874,(R (R Z7464 u80 80) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z166,Z4562,(R Z7696 u28 28),Z166⟩,⟨(R u71 Z1167 71),(R Z5631 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6352 u19 19),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),(R Z6934 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4822 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1568,(R Z5767 u127 127),Z1568,Z1568⟩,⟨Z2411,Z6524,Z2411,Z2411⟩,⟨Z3472,(R Z7091 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z5168 u84 84) u117 117),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1759,Z5954,Z1759,Z1759⟩,⟨Z2652,Z6719,Z2652,Z2652⟩,⟨Z3726,(R (R (R Z7328 u19 19) u77 77) u108 108),Z3726,Z3726⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5524,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,Z6124,Z1937,Z1937⟩,⟨(R (R Z2874 u117 117) u120 120),Z6830,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4012,(R Z7500 u19 19),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4369,(R (R Z7578 u19 19) u28 28),(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),(R Z5565 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),(R Z6184 u19 19),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R (R Z6865 u99 99) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,(R (R Z4663 u56 56) u120 120),(R Z7758 u28 28),Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5669 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z6410 u19 19) u28 28),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3319,(R Z6992 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z481,(R Z4897 u127 127),Z481,Z481⟩,⟨Z1639,Z5817,Z1639,Z1639⟩,⟨Z2488,(R Z6576 u99 99),Z2488,Z2488⟩,⟨Z3572,(R Z7145 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R Z5232 u56 56) u120 120),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1827,Z6000,Z1827,Z1827⟩,⟨(R Z2691 u56 56),Z6755,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3780,(R (R Z7384 u77 77) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4429,(R Z7603 u19 19),(R u1 Z39 1)⟩,⟨Z1107,(R (R Z5584 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2041,(R Z6264 u77 77),Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z6886 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R (R Z7799 u99 99) u108 108),(R u71 Z322 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5714 u56 56) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2264 u43 43),(R Z6446 u19 19),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3357,(R Z7054 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z553,(R Z5107 u84 84),Z553,Z553⟩,⟨(R u1 Z1675 1),(R Z5837 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),(R Z6636 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R (R Z7198 u80 80) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R Z5273 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6036,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2735,(R Z6778 u77 77),Z2735,Z2735⟩,⟨Z3835,(R (R Z7430 u80 80) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4506,(R Z7632 u19 19),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,Z5609,Z1128,Z1128⟩,⟨Z2083,(R (R Z6312 u28 28) u80 80),Z2083,Z2083⟩,⟨Z3124,(R Z6918 u77 77),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z339 7),(R Z4762 u84 84),(R Z7844 u108 108),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),(R Z5742 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),Z6492,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R (R Z7075 u80 80) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z603 14),(R Z5138 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1744,(R Z5858 u117 117),Z1744,Z1744⟩,⟨Z2608,(R Z6698 u108 108),Z2608,Z2608⟩,⟨Z3689,(R (R (R Z7300 u77 77) u80 80) u99 99),Z3689,Z3689⟩⟩,⟨⟨Z887,(R (R (R Z5311 u56 56) u120 120) u127 127),Z887,Z887⟩,⟨(R Z1920 u117 117),Z6084,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6809 u19 19),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3878,(R (R Z7475 u80 80) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4579 u56 56) u120 120),(R Z7728 u108 108),Z189⟩,⟨(R u71 Z1174 71),(R Z5637 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,(R Z6362 u28 28),Z2141,Z2141⟩,⟨(R u126 Z3203 126),(R (R Z6939 u80 80) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4837 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,Z5772,Z1581,Z1581⟩,⟨(R u107 Z2428 107),(R Z6534 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,(R Z7098 u19 19),Z3512,Z3512⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5172 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1763,Z5964,Z1763,Z1763⟩,⟨(R Z2662 u99 99),(R Z6727 u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3733,(R (R Z7333 u28 28) u77 77),Z3733,Z3733⟩⟩,⟨⟨Z983,Z5535,Z983,Z983⟩,⟨Z1950,(R Z6131 u28 28),Z1950,Z1950⟩,⟨(R u57 Z2938 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4042,(R Z7512 u28 28),Z4042,Z4042⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31474 ok31474)
