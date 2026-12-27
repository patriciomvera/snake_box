import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967482396) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 7822320301741961707564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1130507969201946632) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344681134) (lf 7674593206973476683784) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 86321394720901) (lf 13690830859) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040583343) (lf 1053965465221333044) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 1130534358286712852) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284712) (lf 101164465717260) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3557007381) (lf 8486421093999130017820) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 8634112156672061128762) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 1103496269055787046) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195173) (lf 7231916392896497319958) (lf 3195173) (lf 3195173))) (node (node (lf 516127) (lf 954873077803057192) (lf 516127) (lf 516127)) (node (lf 97926090784102505085681668) (lf 128656551526476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365787996326) (lf 16442392646) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342673) (lf 909818389160575014) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 1105960) (lf 1597587) (lf 1597587)) (node (lf 12550774947) (lf 119858310889516) (lf 12550774947) (lf 12550774947)) (node (lf 12249124496039062568972) (lf 1103463281961631756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 8560145008904202862600) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 128649974808587) (lf 385035) (lf 385035)) (node (lf 105564995944592) (lf 105565330604086) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 1103509462121775126) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 6051225691885624573972) (lf 2105589) (lf 2105589))) (node (node (lf 188437) (lf 126454307012636) (lf 188437) (lf 188437)) (node (lf 12684992669) (lf 8265123235300205346880) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1103492971191943216) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 7674638252865355120666) (lf 3260721) (lf 3260721))) (node (node (lf 532497) (lf 14227767336) (lf 532497) (lf 532497)) (node (lf 12027628456416746422278) (lf 9150593986731289870426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032745) (lf 1103509466014089296) (lf 8121032745) (lf 8121032745)) (node (lf 3342687) (lf 882802289893998640) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 105557411659787) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265060642828) (lf 100062269456436) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 5436465227) (lf 909804098797781004) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 954848888546983964) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1008906378800791606) (lf 1499191) (lf 1499191)) (node (lf 16510599378) (lf 1130531060154433562) (lf 16510599378) (lf 16510599378)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 105557411659816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 9150503904843137646664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772475619) (lf 134704134553680) (lf 15772475619) (lf 15772475619)) (node (lf 3211583) (lf 792723699068698660) (lf 3211583) (lf 3211583))) (node (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1117019159478976612) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726115) (lf 6124985639985762959368) (lf 15906726115) (lf 15906726115)) (node (lf 3457387) (lf 130854232637510) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4899282953) (lf 954865384644313146) (lf 4899282953) (lf 4899282953)) (node (lf 1433647) (lf 1053952271081603124) (lf 1433647) (lf 1433647)) (node (lf 1071978771065200842) (lf 1103478675661520916) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 10469408796) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 8633941019886220738618) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987481672) (lf 1130525563267301412) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3244303) (lf 882786896731209748) (lf 3244303) (lf 3244303))) (node (node (lf 1946378261) (lf 1116992771199516712) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 128656283091016) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1103509464806129726) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 8781695104366632828964) (lf 3293511) (lf 3293511))) (node (node (lf 11544076420) (lf 11543150636) (lf 11544076420) (lf 11544076420)) (node (lf 127556839309448) (lf 1130480481410842632) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693613) (lf 7453178234893030866952) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 999906875724726340) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 94560953106443) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228418) (lf 137997836664840) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449944145) (lf 8781397851398063046664) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552868493) (lf 1117009264881107028) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 136347495727156) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1103473178237517846) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 8560145011103226118156) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 8634031075386093895708) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414197357163462682) (lf 7822320312737077985344) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12913153249393756454942) (lf 1130525563401519142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 13422362664) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 138004279394374) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 8560226090190170095654) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 900814492534374444) (lf 872488965) (lf 872488965)) (node (lf 15772016803) (lf 123156845821996) (lf 15772016803) (lf 15772016803)) (node (lf 114912724082829) (lf 1130488178260787212) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 8560172030501967134728) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 1117019160485757030) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 8486421108292781178934) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 1130494776270176282) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007229) (lf 7674539170375017906196) (lf 2007229) (lf 2007229))) (node (node (lf 729111) (lf 819749693805658152) (lf 729111) (lf 729111)) (node (lf 11732417495893935505438) (lf 8634085138372831739968) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457315920) (lf 134701986283568) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 8560226083593100328986) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 1053962166686400552) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 9150621008329054142554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093896) (lf 134706147213400) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 936845485422542896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 9060515892) (lf 11074183301) (lf 11074183301)) (node (lf 11879686285) (lf 1053944574500094004) (lf 11879686285) (lf 11879686285)) (node (lf 5302214727) (lf 1130517865075179532) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1035913683047612444) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 1053942375477182518) (lf 65425170161703) (lf 65425170161703)) (node (lf 16510599318) (lf 1103478676735262756) (lf 16510599318) (lf 16510599318)) (node (lf 3178761) (lf 8560036929110215540756) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 6711312424) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 9150539933640156676168) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 138003608961118) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 29139809902597) (lf 16643981352) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729259970569) (lf 16643981412) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 666607516339306504) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 127555697705048) (lf 3408241) (lf 3408241)))) (node (node (node (lf 900799099506311300) (lf 1053944574500093963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 1035940071326974004) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 1130507970007253012) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 7822257242551085383708) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 109963645616186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1130534359360454692) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 8191291198819703324692) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 1053944574500093992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 116561923440716) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 134703328313412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 8560081975002093977638) (lf 3162443) (lf 3162443))) (node (node (lf 56628540137507) (lf 8043600165833586163756) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 1103464381204840456) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301)) (node (lf 3391869) (lf 1044949469739221062) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 116553870016519) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 9150503889449974857772) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 7047094321) (lf 792708307113869320) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552966797) (lf 1053962166686400523) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670225) (lf 15704342580) (lf 3288670225) (lf 3288670225)) (node (lf 1745107) (lf 134702523662358) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 1044912086343942156) (lf 2056427) (lf 2056427))) (node (node (lf 116558232961156) (lf 9150566931048665137180) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325083) (lf 7822338327135587500096) (lf 12819325083) (lf 12819325083)) (node (lf 15101321435) (lf 1130534359494672422) (lf 15101321435) (lf 15101321435)) (node (lf 3522857) (lf 8560172038198548529174) (lf 3522857) (lf 3522857))) (node (node (lf 14966579355) (lf 1035940071326973992) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1117009263874310228) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274537) (lf 1130517869235929162) (lf 7047274537) (lf 7047274537)) (node (lf 3359067) (lf 8560289140584953397286) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 1008900883591462956) (lf 1409392645) (lf 1409392645)) (node (lf 128654538801314) (lf 9150620983040286703660) (lf 128654538801314) (lf 128654538801314)) (node (lf 130306155323533) (lf 1103478675124649996) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 936823495189987336) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 15704342535) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 954863183272247350) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 1130511268944838682) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249018049) (lf 7231862348601457147924) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972860937) (lf 981879282806915112) (lf 5972860937) (lf 5972860937)) (node (lf 106115691405471) (lf 1116998268758032448) (lf 106115691405471) (lf 106115691405471)) (node (lf 17181712606) (lf 1103512762401538096) (lf 17181712606) (lf 17181712606)) (node (lf 3359031) (lf 747687702794911780) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 1053965465221333032) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 16644907208) (lf 1130534363923857512) (lf 16644907208) (lf 16644907208)) (node (lf 3457381) (lf 936853188446388286) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 1105972) (lf 73735) (lf 73735)) (node (lf 12684992653) (lf 1035933474257109044) (lf 12684992653) (lf 12684992653)) (node (lf 7449731143) (lf 1103512759985618956) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7674512144379207122956) (lf 991349) (lf 991349))) (node (node (lf 401425) (lf 774704904525938716) (lf 401425) (lf 401425)) (node (lf 11437512780695877238806) (lf 126456051843126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288981) (lf 1130507971080994852) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 792714904183635988) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 837769590141796392) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744817) (lf 1008916274405441608) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280644) (lf 1130511271360757822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 1044936279626416164) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275589) (lf 900814488306352172) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 137999850315814) (lf 57730333745161) (lf 57730333745161)) (node (lf 893035) (lf 6051207670890045292552) (lf 893035) (lf 893035)) (node (lf 3359091) (lf 8191291221909447508030) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 12885426183) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1035944469373550644) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 137998641971220) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 6493992581253686394892) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 8043645193033766928412) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8265096210403906191418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388194831515674) (lf 138001058676774) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326235) (lf 693636811892932630) (lf 3326235) (lf 3326235))) (node (node (lf 86321998758028) (lf 954868679756480552) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1035940071327170636) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 134703328460868) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 909828290939273254) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 738665111585325064) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 999913472794493008) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 9060515880) (lf 1204359) (lf 1204359)) (node (lf 10920940888539839889416) (lf 9150539918246993887276) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928551710733) (lf 1103509461182251016) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657384043480219696) (lf 936849886690279432) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 918828892453732493) (lf 1053965465221333003) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105564995961004) (lf 8486340043499488362550) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 1103496267982045206) (lf 1794259) (lf 1794259)) (node (lf 208915397509228) (lf 828744804740546580) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671546515) (lf 123155772080156) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 112163071557696) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 1130507971886301232) (lf 15101321375) (lf 15101321375)) (node (lf 3506477) (lf 936831191771381782) (lf 3506477) (lf 3506477))) (node (node (lf 794655) (lf 116554944118824) (lf 794655) (lf 794655)) (node (lf 954873085387358340) (lf 128657088397396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 1103509465611436106) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 101166881636400) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 1053936877918584843) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1130507969470382092) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007219) (lf 8560289124092278980616) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 774704900767809564) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 116560447045686) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098995421161226388) (lf 1130517866014703642) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 8560027921910960783380) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1053936877918584872) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084410014100092207262) (lf 9150639008433912496192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 8560036937906308562980) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 128649974808616) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 126458870415456) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 7453115184498247565320) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424615) (lf 1044942878038360132) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 100064618643510) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 918844280247222324) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1130488178797658132) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 8781316788803793485836) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 954848888547082268) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 7527136375461634375738) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 1130514568150859812) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 8560145015501272629268) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952629915) (lf 1008906378532012072) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1153027620231151800) (lf 13422592072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304034852) (lf 1130517868430622782) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 8560226089090658467876) (lf 3162439) (lf 3162439))) (node (node (lf 11544076450) (lf 94564711301164) (lf 11544076450) (lf 11544076450)) (node (lf 128106595131529) (lf 138002266234954) (lf 128106595131529) (lf 128106595131529)) (node (lf 893029) (lf 7231799291609604079624) (lf 893029) (lf 893029)) (node (lf 3424633) (lf 107758045675588) (lf 3424633) (lf 3424633)))) (node (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564847) (lf 1053962166686400564) (lf 1564847) (lf 1564847)) (node (lf 123709085556881) (lf 134700107235348) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988130267224) (lf 7453277316283856453644) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 119859250413626) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 134701315047462) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 6494001593950499291158) (lf 3178785) (lf 3178785))) (node (node (lf 103364630315148) (lf 1053947873035026472) (lf 103364630315148) (lf 103364630315148)) (node (lf 46734412161093) (lf 8634112166567665778764) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996386) (lf 1130534361507938372) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539277) (lf 1044936279760633894) (lf 3539277) (lf 3539277))) (node (node (lf 819750800901554310) (lf 864785693166534700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 1130500272620437512) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 6494001586253917896712) (lf 131407411994799) (lf 131407411994799)) (lf 774704900767711243))))) (node (node (node (node (node (lf 286725) (lf 1116978478555529244) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8043681230626878980140) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 1103489669972656136) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407076245678) (lf 747672310840082440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112709673787525) (lf 1008922871206674443) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 1117015860944044084) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 1130488178931875862) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315284664) (lf 999900281742016524) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704491029) (lf 112160655638556) (lf 5704491029) (lf 5704491029)) (node (lf 34638576115739) (lf 126456320278586) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 1130517866820010022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 792716002487304214) (lf 3162407) (lf 3162407))) (node (node (lf 778271) (lf 109957874253864) (lf 778271) (lf 778271)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 16845045830) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 8560199068592405823526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 327691) (lf 1597603) (lf 1597603)) (node (lf 15772000419) (lf 1008900881242652716) (lf 15772000419) (lf 15772000419)) (node (lf 12249124497688531337228) (lf 1130484879725854732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007715) (lf 882780298453483528) (lf 1007715) (lf 1007715))) (node (node (lf 385031) (lf 136348502524004) (lf 385031) (lf 385031)) (node (lf 1466419) (lf 8633977046484216512566) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 6125012668180596998164) (lf 2105581) (lf 2105581))) (node (node (lf 1543675913) (lf 128653330300956) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 1130514568956166192) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 936849887898239002) (lf 3309873) (lf 3309873))) (node (node (lf 794641) (lf 1008926169741606952) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 123159932829786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047028777) (lf 1103512764549021776) (lf 7047028777) (lf 7047028777)) (node (lf 3408225) (lf 936845484885590064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 109960223064116) (lf 10000375941) (lf 10000375941)) (node (lf 1351139264859242508) (lf 12214255668) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5436465223) (lf 1130514566540247052) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 981870486713860124) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 8634085132875273601078) (lf 34638307680295) (lf 34638307680295)) (node (lf 14899888278) (lf 1130534358689366042) (lf 14899888278) (lf 14899888278)) (node (lf 3350935) (lf 747678906701889556) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 116553870114856) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 112163608428616) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 138002669437008) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 7453277329477995986980) (lf 3244351) (lf 3244351))) (node (node (lf 29140078370853) (lf 15435874344) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 15435874404) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 6493920521460625080328) (lf 15906726091) (lf 15906726091)) (node (lf 3162479) (lf 1071967774337515594) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760605864921497911300) (lf 954865381221548043) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 13422362676) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1130500273425743892) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 936845489248239752) (lf 819740900799725596) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1103509463061299236) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 936830091722801172) (lf 3260687) (lf 3260687))) (node (node (lf 1946378253) (lf 12214255656) (lf 1946378253) (lf 1946378253)) (node (lf 4765294659) (lf 136352864600136) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 1044939575409836094) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 828759099599880230) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 6863008545114027376684) (lf 1368103) (lf 1368103)) (node (lf 127557309112456) (lf 1103463281693196296) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315497005) (lf 693629115311538184) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 1044946171204288582) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 9060122664) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 918828888695078956) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398221003) (lf 1103492968507588616) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449944113) (lf 828759097586614280) (lf 7449944113) (lf 7449944113))) (node (node (lf 95118293049477) (lf 14227767307) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703017) (lf 819252) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 882782498684698636) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670533) (lf 9150539909450900865052) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819341499) (lf 900825485301841984) (lf 12819341499) (lf 12819341499)) (node (lf 12913153249393756454942) (lf 1103509463195516966) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 101165136805910) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 954875276826345512) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 123159530176596) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 134706147213382) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 999890383050309670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 918828887084204043) (lf 1409359877) (lf 1409359877)) (node (lf 15772115119) (lf 1053936877919043628) (lf 15772115119) (lf 15772115119)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 936823494653034504) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 8633995060882726027318) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1130500273828397082) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1941693) (lf 693635712381304852) (lf 1941693) (lf 1941693))) (node (node (lf 5972877321) (lf 837764092583575592) (lf 5972877321) (lf 5972877321)) (node (lf 11732412989545260630046) (lf 123158187999296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490641) (lf 1130525564072607792) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 8781587012478017601562) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 1117012562409111592) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 16644907238) (lf 138004682096728) (lf 16644907238) (lf 16644907238)) (node (lf 3375461) (lf 999895880608448560) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 126452897726516) (lf 13221666949) (lf 13221666949)) (node (lf 15906250925) (lf 12482723892) (lf 15906250925) (lf 15906250925)) (node (lf 6375989323) (lf 134699570364428) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 139273) (lf 1116978477548240924) (lf 139273) (lf 139273)) (node (lf 65425170161687) (lf 1116992771199893558) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254830104726) (lf 792723702625468452) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211529) (lf 828759098391920660) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 128649974415400) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421881) (lf 116561655005256) (lf 106115691421881) (lf 106115691421881)) (node (lf 1053968771877191842) (lf 134705745166440) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3408193) (lf 8781442902787499622436) (lf 3408193) (lf 3408193))) (node (node (lf 55528894308389) (lf 819749693805723692) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333810761) (lf 136354877866086) (lf 57730333810761) (lf 57730333810761)) (node (lf 15772442827) (lf 7674512142180183867400) (lf 15772442827) (lf 15772442827)) (node (lf 3441009) (lf 130854232637528) (lf 3441009) (lf 3441009)))) (node (node (node (lf 109960357789828) (lf 12482723851) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 13690830900) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 1103489670777962516) (lf 6510223433) (lf 6510223433)) (node (lf 2023655) (lf 7674539165976971395084) (lf 2023655) (lf 2023655))) (node (node (lf 10403094675) (lf 9150422815860589019164) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 918836585276473402) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002698) (lf 1103478676869480486) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 8560226080294565445652) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 12482723880) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1008918473428697164) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 138001863196740) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195211) (lf 855785095410728998) (lf 3195211) (lf 3195211))) (node (node (lf 88858040197222780681601030) (lf 819749696892747820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1130485978969063432) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307833036972) (lf 738665110377365512) (lf 130307833036972) (lf 130307833036972)) (node (lf 3416479) (lf 127550328864838) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 116557292929064) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 8265096202707324796972) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 134699301928968) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260479568) (lf 8560081958509419560968) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 774704907479523460) (lf 14630838362) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 91880723694654925561987088) (lf 16643981364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 1130507970141470742) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 6051207677487115059220) (lf 2056411) (lf 2056411))) (node (node (lf 954848892909928580) (lf 119857237147676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824091) (lf 8265060184905422045248) (lf 12550824091) (lf 12550824091)) (node (lf 123710025195727) (lf 134702523875376) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 936831191234428950) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 1117004865827602472) (lf 12819095703) (lf 12819095703)) (node (lf 954875284611965122) (lf 14227898452) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8121032805) (lf 134703731114058) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 8781695105466144456742) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124076) (lf 126455380754476) (lf 128655344124076) (lf 128655344124076)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 8560226073697495678984) (lf 2056437) (lf 2056437))) (node (node (lf 1302663) (lf 15704342539) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 8486457137089800208438) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 137999044624410) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 738671707447132180) (lf 17248821441) (lf 17248821441))) (node (node (lf 729097) (lf 1008900880973791272) (lf 729097) (lf 729097)) (node (lf 106115691372719) (lf 12885721152) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668560) (lf 1130534360165761072) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 7674593222366639472676) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 1117015860944044072) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1035951066443448416) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227)) (node (lf 3506533) (lf 104465953390654) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 425995) (lf 319495) (lf 319495)) (node (lf 15906218125) (lf 1053947873035026484) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 1130534357749841932) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 666609716570521612) (lf 958565) (lf 958565))) (node (node (lf 663569) (lf 9150359765465805717532) (lf 663569) (lf 663569)) (node (lf 101717107957927) (lf 128655075131446) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1103489671851704356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 855785094202769428) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 918834384642424872) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 9150593976835685220424) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280612) (lf 138001460543550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 8560145024297365651492) (lf 3178821) (lf 3178821))) (node (node (lf 88253503491431971867082756) (lf 954857684640104492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 138000521404464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742821) (lf 6124994647185017716744) (lf 7315742821) (lf 7315742821)) (node (lf 3506547) (lf 999903577189843006) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 12885426187) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1053958868151468084) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 1103492969312894996) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 828752500785184780) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 864776897073512476) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 954865382295502906) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 6493992586751244533782) (lf 3440925) (lf 3440925))) (node (node (lf 103364630364308) (lf 981890277923356712) (lf 103364630364308) (lf 103364630364308)) (node (lf 1017928978064244931) (lf 1053954470105088076) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805324288167) (lf 1130525565414785092) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440973) (lf 936849888703545382) (lf 3440973) (lf 3440973))) (node (node (lf 88859811120685952352403462) (lf 837764095402262572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 1103473177297993736) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960495) (lf 8191093033839028895752) (lf 7449960495) (lf 7449960495)) (node (lf 3539325) (lf 1044949469739286608) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 126450682626059) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331913224) (lf 116559775957036) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 1130531058946473992) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 101164197281800) (lf 1007735) (lf 1007735))) (node (node (lf 918828892453707908) (lf 15033491552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318457409680) (lf 102266795671606) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 1130517865746268182) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 675621312663830548) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1035913683048103964) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 8634031095177303195712) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 1103489672657010736) (lf 14967070927) (lf 14967070927)) (node (lf 3522861) (lf 8560226081394077073430) (lf 3522861) (lf 3522861))) (node (node (lf 532509) (lf 1035944469373550632) (lf 532509) (lf 532509)) (node (lf 954875284410613892) (lf 136353669906516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 1103512764146368586) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539291) (lf 1044936280431722544) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 837769590141796404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 882782501033508876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 8781695088973470040072) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 85765396955164) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 8486484158687564480566) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154714382484) (lf 137999044771866) (lf 134154714382484) (lf 134154714382484)) (node (lf 3195139) (lf 8781388850795878055956) (lf 3195139) (lf 3195139))) (node (node (lf 50029859659795) (lf 1116987273641295912) (lf 50029859659795) (lf 50029859659795)) (node (lf 864796144299327662) (lf 128655746220096) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181475939) (lf 16443179078) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8781397866791225835556) (lf 3473723) (lf 3473723))) (node (node (lf 15235080355) (lf 136347495727144) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 128657893703776) (lf 57730333745223) (lf 57730333745223)) (node (lf 13355992209000642732130) (lf 5534689829625983565832) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3359083) (lf 114361557975110) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 954873077803057204) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 6493929530858903093260) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 85768618278940) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 7822284280641524072506) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 1103496268921569316) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 882786895523250196) (lf 3326221) (lf 3326221))) (node (node (lf 981886983818403986) (lf 100062269456424) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620231151792) (lf 9150620998433449492552) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 134702925807678) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 999889283538681892) (lf 3211591) (lf 3211591))) (node (node (lf 94569074278532) (lf 1035922479140732972) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 138003608412254) (lf 128107132035209) (lf 128107132035209)) (node (lf 893005) (lf 675614715594063880) (lf 893005) (lf 893005)) (node (lf 3449251) (lf 1044942872669372484) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000833945388945089052676) (lf 13422362635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958063) (lf 1117012562409111604) (lf 1958063) (lf 1958063)) (node (lf 123709085524113) (lf 81372115566612) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956300009) (lf 8560081960708442816524) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 123157785346106) (lf 16644513974) (lf 16644513974)) (node (lf 1126021967331868874) (lf 137999849930790) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 1116998268757737512) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 138002265882694) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 1071957877524906022) (lf 3178833) (lf 3178833))) (node (node (lf 1035923583015338118) (lf 8486367059599694495788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 134702523547656) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877774) (lf 828753600028393480) (lf 131407344877774) (lf 131407344877774)) (lf 85770967089180))))) (node (node (node (node (node (lf 548869) (lf 10469212171) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8265042159511796252716) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456770) (lf 1130511267736879112) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1076488969238724782) (lf 8191102041038283653128) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95118293082253) (lf 1035944471588290644) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719401) (lf 15033172020) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322158224) (lf 1103472078725873686) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933496) (lf 1044936278015803404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5704687637) (lf 954848889621086236) (lf 5704687637) (lf 5704687637)) (node (lf 1414197357364863026) (lf 128655343566906) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1826911) (lf 134701315194918) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7674638250666331865110) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1035937872303685672) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 119860995244116) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 138003608223814) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 8781559997477323096102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 873787397950718084) (lf 94567060111404) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15772115117) (lf 8634085127377715462188) (lf 15772115117) (lf 15772115117)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 7674728314962298044424) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 1106020) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1130534358420930582) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 7231817312605183361044) (lf 2105533) (lf 2105533))) (node (node (lf 5972877333) (lf 136349911810076) (lf 5972877333) (lf 5972877333)) (node (lf 35738356244535) (lf 119859653066816) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 1103496269726875696) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 7674755346455666966554) (lf 3375413) (lf 3375413))) (node (node (lf 794689) (lf 119853479051304) (lf 794689) (lf 794689)) (node (lf 12027736542807803314182) (lf 1053962166686482522) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500509225) (lf 1130534362313244752) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 96762929397808) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 116557292929076) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 981886979388424244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 1103496267310956556) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 139277) (lf 1008892084880736284) (lf 139277) (lf 139277)) (node (lf 34638307680279) (lf 123157516910646) (lf 34638307680279) (lf 34638307680279)) (node (lf 135254830104726) (lf 1103473179177041956) (lf 135254830104726) (lf 135254830104726)) (node (lf 3482023) (lf 7674593213570546450452) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 119852807651368) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 954873078876897352) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 16443179096) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7674638258362913259556) (lf 3277119) (lf 3277119))) (node (node (lf 24741763391493) (lf 1117021358502264872) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535120437257) (lf 1117021358502264932) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 828743704423596040) (lf 131407411962059) (lf 131407411962059)) (node (lf 3285391) (lf 114361558040656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79174032212100) (lf 981886979388424203) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 954875276826345524) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 134702523645972) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 7231817308207136849932) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 8486322014807327686684) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1044925281758674980) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7674755343157132083220) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 954865381221548072) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 1130531062570352702) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408201) (lf 792724798580326438) (lf 3408201) (lf 3408201))) (node (node (lf 30239724216359) (lf 7527091331768779194412) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 666607519896076296) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 6125057697579801018376) (lf 15906726093) (lf 15906726093)) (node (lf 3219847) (lf 1071967769371164742) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 105562176487464) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 8486421102795223040044) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995074) (lf 1130514566271811592) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7449747505) (lf 792708305905909768) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479093893) (lf 1008926169741606923) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 15435874356) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 1103478675795738646) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 909804096448970764) (lf 1007707) (lf 1007707))) (node (node (lf 85771907383428) (lf 116558702215196) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325107) (lf 8633977051981774651456) (lf 12819325107) (lf 12819325107)) (node (lf 1576312652513787934) (lf 1130531060959739942) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3408169) (lf 1044936278686892054) (lf 3408169) (lf 3408169))) (node (node (lf 10671579287) (lf 981896874993221672) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1035944469373681748) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032807) (lf 138004682096710) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 1044926379995103270) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 2483101701) (lf 2483101701)) (node (lf 15772115107) (lf 1116987273641754668) (lf 15772115107) (lf 15772115107)) (node (lf 130306155323589) (lf 1103473177566429196) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 74772696842248) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 112162400469046) (lf 12550856883) (lf 12550856883)) (node (lf 102762974708232082422267924) (lf 138001058578458) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153058959936815292) (lf 6125057704176870785044) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 172041) (lf 864785690750451752) (lf 172041) (lf 172041)) (node (lf 106115691405495) (lf 1035933474257403968) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668560) (lf 1103509463866605616) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506485) (lf 6494001601647080685604) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 14630469672) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 9150639022727563657306) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638249672) (lf 1130534363252768862) (lf 15638249672) (lf 15638249672)) (node (lf 3391845) (lf 1044931877553242160) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 136348502523956) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 954868679756480564) (lf 11611185293) (lf 11611185293)) (node (lf 7449731147) (lf 1130525561656688652) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 666609715362562060) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 10469310492) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 12214632502) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 1130500274499485732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 7231916391796985692180) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 136347495333928) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 8634058121173113978952) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430972003) (lf 127555697860712) (lf 59930430972003) (lf 59930430972003)) (node (lf 3473729) (lf 936849888569327652) (lf 3473729) (lf 3473729))) (node (node (lf 55528088969221) (lf 837764092583641132) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933703852041) (lf 136355146301546) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234498250) (lf 666607517547266056) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457393) (lf 1071984267011932264) (lf 3457393) (lf 3457393)))) (node (node (node (lf 109960827576454) (lf 918839882200645643) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 1008922871206674484) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 1130511268542185492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 693631314334793740) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9150503897146556252218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844703002650) (lf 1130500274633703462) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 999880487445659668) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 900825483422728232) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 8486511192379956658252) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1103496271069052996) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 882806693175001126) (lf 3244363) (lf 3244363))) (node (node (lf 88859811084653856798556166) (lf 8633895976193365557292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 8560226109981379395658) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 116553870016523) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 954857685714108460) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 137997836812296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260479536) (lf 855785093397463048) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 918820095555379332) (lf 14630469643) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751783085) (lf 7084387493895012302902) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 137998776188950) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 6124994653782087483412) (lf 2056379) (lf 2056379))) (node (node (lf 116558702747780) (lf 1008892085149630492) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150620029082) (lf 918839883811356736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195679) (lf 101166881923120) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 82469278236694) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 13690830888) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 126458065109076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258185) (lf 138002265997386) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 882806693846089776) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 94567060504620) (lf 4630618117) (lf 4630618117)) (node (lf 128655344107682) (lf 9150638997438796218412) (lf 128655344107682) (lf 128655344107682)) (node (lf 1062963875027697860) (lf 134702523580428) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007267) (lf 8781587002582412951560) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8634031089679745056822) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497220) (lf 909811795379175450) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303889002688) (lf 7674584206371291693076) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1269787) (lf 94564711235624) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 8634112159970596012096) (lf 106115691372703) (lf 106115691372703)) (node (lf 17181712592) (lf 134702926594110) (lf 17181712592) (lf 17181712592)) (node (lf 3359035) (lf 747687704002871332) (lf 3359035) (lf 3359035))) (node (node (lf 15235063971) (lf 15033172008) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1117015860944076896) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084363) (lf 5682227753418909384712) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 1044939579503476798) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 918834388602028086) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1116998268757737524) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1103464382010146836) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 8191020978444014092300) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 134701180829732) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 936849887495585812) (lf 3195149) (lf 3195149))) (node (node (lf 837756402579759250) (lf 954863182198259752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197695665) (lf 123158724870216) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678058756990325784612) (lf 1130514569895690302) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 882795692824231972) (lf 3195205) (lf 3195205))) (node (node (lf 88255274378863047984037892) (lf 981879282806980652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 16443179131) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 6493929528659879837704) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 8781695118660283990078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 954873081225707592) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1117009263874179124) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 1130514567077117972) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 828753600296828940) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 8486367050803601473564) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 9150539925943575281722) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473693) (lf 828752501456273430) (lf 3473693) (lf 3473693))) (node (node (lf 103364630364300) (lf 105559827677224) (lf 103364630364300) (lf 103364630364300)) (node (lf 1613893) (lf 1117004865827799116) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1103509465208782916) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 101166210547750) (lf 3457357) (lf 3457357))) (node (node (lf 127005875298467) (lf 8633913990591875072044) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 1130494775062216712) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 8560027915313891016712) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 8781695128555888640080) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 128649974317067) (lf 1597575) (lf 1597575)) (node (lf 12550791341) (lf 8634058105779951190060) (lf 12550791341) (lf 12550791341)) (node (lf 12249124497688531386436) (lf 1103512759717183496) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 1044936277747367944) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 15033171979) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 7379562420672666271798) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 137998776336406) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 675621313871790100) (lf 2056429) (lf 2056429))) (node (node (lf 12282224791) (lf 1116978477548732444) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 134701986136112) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 999881586957287446) (lf 3178801) (lf 3178801))) (node (node (lf 794653) (lf 1053958868151468072) (lf 794653) (lf 794653)) (node (lf 954875284611965060) (lf 1008926170010091610) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731139051561) (lf 1130534361910591562) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 1071957878195994672) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 981884780365135924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027648652) (lf 134699570216972) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 819740897712603164) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 9150566945342316298294) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005335) (lf 1130525562596212762) (lf 14967005335) (lf 14967005335)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 11543085096) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299327646) (lf 136352327729216) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806339) (lf 16845832262) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 828759099465662500) (lf 3506491) (lf 3506491))) (node (node (lf 1466531) (lf 819240) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 136354475212896) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355992207901063921738) (lf 5682263782215928414216) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3391851) (lf 12348751942) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 864793387331960843) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 981894675969933364) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1103473178103300116) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 675616915825278988) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 1035913683047710748) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 864793389747929146) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 1130517866685792292) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 7453367392674450538516) (lf 3162383) (lf 3162383))) (node (node (lf 981886983952621714) (lf 1035927976698888232) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231119024) (lf 126457259802696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 138001460691006) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 1044925280483475492) (lf 3227975) (lf 3227975))) (node (node (lf 11074289796) (lf 1053936877918650412) (lf 11074289796) (lf 11074289796)) (node (lf 114362699776136) (lf 134705744666728) (lf 114362699776136) (lf 114362699776136)) (node (lf 892973) (lf 675614716802023432) (lf 892973) (lf 892973)) (node (lf 3473785) (lf 936856480538820676) (lf 3473785) (lf 3473785)))) (node (node (node (lf 81000834017446539126980612) (lf 112159246549068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 14630469684) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 1103509461987557396) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956299961) (lf 882806691430170636) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 8043681221830785957916) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1053944574500438074) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331868826) (lf 1103492970520854566) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293473) (lf 7453232285785140805654) (lf 3293473) (lf 3293473))) (node (node (lf 253979) (lf 12885426216) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 126457528238156) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999206) (lf 134704133701702) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211601) (lf 8560145025396877279270) (lf 3211601) (lf 3211601))) (node (node (lf 1035927981061849222) (lf 9150449846254446313516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 138001058430984) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344877742) (lf 747672309632122888) (lf 131407344877742) (lf 131407344877742)) (lf 864776894657298439))))) (node (node (node (node (node (lf 286731) (lf 94567060045864) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 8633977040986658373676) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300482) (lf 134699301781512) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449976881) (lf 8560036922513145774088) (lf 7449976881) (lf 7449976881))) (node (node (lf 112710479126669) (lf 1053958868151468043) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 126450683117620) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229187940496) (lf 1130493676490096662) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410180968632) (lf 7453340366678639755276) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46732801187861) (lf 8486457122796149047324) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 136351925076026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034767) (lf 137999850078246) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 792716003695263766) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 1117002666804314152) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 1008922871475208276) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274597) (lf 134705744511046) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 936839987864404006) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 837764092583575563) (lf 1089541) (lf 1089541)) (node (lf 12550791331) (lf 9150593961442522431532) (lf 12550791331) (lf 12550791331)) (node (lf 130306155323595) (lf 693631316683603980) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007667) (lf 882780299661443080) (lf 1007667) (lf 1007667))) (node (node (lf 647215) (lf 819211) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 918834386253217846) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 693635711173345300) (lf 2007277) (lf 2007277))) (node (node (lf 188425) (lf 94561490010152) (lf 188425) (lf 188425)) (node (lf 96111964126363120197550110) (lf 1008911876358930496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288977) (lf 1130517867491098672) (lf 6510288977) (lf 6510288977)) (node (lf 3391797) (lf 909811793030365210) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207314882576) (lf 1035947767908483112) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 12027736546106405347334) (lf 14630551642) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915977) (lf 134705744511064) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 999895880608301104) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 123154362794036) (lf 13221601413) (lf 13221601413)) (node (lf 11879686309) (lf 1035930175722176564) (lf 11879686309) (lf 11879686309)) (node (lf 7449747535) (lf 936825696562053132) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 828743704692031500) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 85768618180636) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1035927976699265078) (lf 34638307581975) (lf 34638307581975)) (node (lf 16510501014) (lf 1130494776941264932) (lf 16510501014) (lf 16510501014)) (node (lf 3514795) (lf 747678907909849108) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 123151745187880) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592305) (lf 8634031099575349706824) (lf 4362592305) (lf 4362592305)) (node (lf 15772442819) (lf 12349038680) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 792723700276658212) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 15704342568) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 15704342628) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943843) (lf 7231790284410349322248) (lf 16040943843) (lf 16040943843)) (node (lf 3309935) (lf 1044949475108126800) (lf 3309935) (lf 3309935)))) (node (node (node (lf 900799099506311300) (lf 102261292744715) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 112156897542196) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 138001058529300) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 693631313126834188) (lf 2040055) (lf 2040055))) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 7527172404258653405242) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 936830092259754004) (lf 3326223) (lf 3326223))) (node (node (lf 1946329101) (lf 102261292744744) (lf 1946329101) (lf 1946329101)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1130534361105285182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 792724799788285990) (lf 3490121) (lf 3490121))) (node (node (lf 56628540153895) (lf 7822239236948668891180) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 1130484879457419272) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726061) (lf 6493992579054663139336) (lf 15906726061) (lf 15906726061)) (node (lf 3375485) (lf 114355115524166) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286634507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 8633995055385167888428) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 1103496267042521096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315726385) (lf 7453277314084833198088) (lf 7315726385) (lf 7315726385))) (node (node (lf 112711552835717) (lf 119853479051275) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477609) (lf 1117021358502264884) (lf 4362477609) (lf 4362477609)) (node (lf 6107586579) (lf 1130500273559961622) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 999876089399148556) (lf 1007675) (lf 1007675))) (node (node (lf 116558702747794) (lf 8486484144393913319452) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911276699) (lf 109964048269376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312102422429726) (lf 1103512761730449446) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3457321) (lf 882787995034877974) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 112156897542184) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 1053958868151599188) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 1103496271471706186) (lf 7047274569) (lf 7047274569)) (node (lf 3178841) (lf 1071947978161979430) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 981879282806915083) (lf 4630585349) (lf 4630585349)) (node (lf 102266259734690) (lf 11543543852) (lf 102266259734690) (lf 102266259734690)) (node (lf 114912724033677) (lf 1130494775330652172) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 1044909887320539144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 1117021359509012586) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 8265096208204882935862) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 1130507970409906202) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018081) (lf 6493992585651732906004) (lf 17249018081) (lf 17249018081))) (node (node (lf 729109) (lf 954857684640038952) (lf 729109) (lf 729109)) (node (lf 106115691405487) (lf 1053947873035321408) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313232) (lf 1044931878828441648) (lf 15101313232) (lf 15101313232)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 123152013983784) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 128657491050586) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 1103512766159634536) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 104465953243198) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 425991) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 105559827677236) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 1103509461450686476) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 7453151215494289850380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 774704901304713244) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 8634112154473037873206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7674638249566820237332) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 426024) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744825) (lf 119860189937736) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930162274341) (lf 138004682702958) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 101166076330020) (lf 3522881) (lf 3522881))) (node (node (lf 55528894341157) (lf 864785690750517292) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 137998105485324) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 936853182003937342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 954868679756480523) (lf 106507) (lf 106507)) (node (lf 1450159) (lf 116554944118836) (lf 1450159) (lf 1450159)) (node (lf 114912858317001) (lf 134700107087892) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 8781343810401557757964) (lf 2023607) (lf 2023607))) (node (node (lf 14161191059) (lf 7822284264148849655836) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 112162668904506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844702937114) (lf 134702523793446) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 1044916484390453268) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 918839882200645672) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 936856482887630916) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342667) (lf 101166210400294) (lf 3342667) (lf 3342667))) (node (node (lf 88859811120682653817520134) (lf 9150404810258172526636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 7674584199774221926408) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 8781695125257353756746) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 123151745089547) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929636) (lf 8634031084182186917932) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385142991847472) (lf 101164197134344) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 918828891648401540) (lf 123152013983755) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751766673) (lf 837769592960401462) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 6493929535256949604372) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 9150593952646429409308) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 8486421113790339317824) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1103486374122078256) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 999881586957139990) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 981901273039798312) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 9150639019429028773972) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258153) (lf 1130525565817438282) (lf 7047258153) (lf 7047258153)) (node (lf 3473755) (lf 101166881488944) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 94564711235595) (lf 4630683653) (lf 4630683653)) (node (lf 128655344124066) (lf 128654404042796) (lf 128655344124066) (lf 128655344124066)) (node (lf 936861435992506508) (lf 138001058463756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 1044909887320686600) (lf 2007251) (lf 2007251))) (node (node (lf 1695879) (lf 16643981323) (lf 1695879) (lf 1695879)) (node (lf 837769598262853778) (lf 9150539923744552026166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134154714497172) (lf 1130514567479771162) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162371) (lf 738671708655091732) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442067) (lf 1035922479140667432) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8191102056431446442020) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 126450683117608) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 15033204832) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801099) (lf 828739306377019400) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359079) (lf 107764488273988) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 954863185621057590) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 12885426228) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1130485979774369812) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 8559955859918876213260) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 819740897712701468) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 7379562422871689527354) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 137999715713060) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1044936278552674324) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615122) (lf 981884780365135912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 869299194305118384) (lf 1117002666804543560) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076771388835266596) (lf 1103496270666399806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 936838888352776228) (lf 3227973) (lf 3227973))) (node (node (lf 94569074278532) (lf 1008900880973856812) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 16845283398) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 828744803935240200) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 936856480001867844) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 1053952273028038728) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433767) (lf 14227767348) (lf 1433767) (lf 1433767)) (node (lf 114912724066449) (lf 1103496267847827476) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583256) (lf 8560036924712169029644) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 8633941003393546321948) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 116560715481146) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 1130511269750145062) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 738672808166719510) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 1035933474257109032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505150531) (lf 13691027532) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 1103512763743715396) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 999900283486847014) (lf 3490125) (lf 3490125))) (node (node (lf 127005875364007) (lf 102266124582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 1103478674856214536) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 8781388844198808289288) (lf 131407411994831) (lf 131407411994831)) (lf 774704906874748956)))) (node (node (node (node (lf 1335443) (lf 136348502523944) (lf 1335443) (lf 1335443)) (node (lf 15772016813) (lf 9150566939844758159404) (lf 15772016813) (lf 15772016813)) (node (lf 12249124497688531386380) (lf 1130534357481406472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 1071957875511640072) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 126452897726564) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 7527136373262611120182) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 1130525562327777302) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 8559964871516177481748) (lf 2056381) (lf 2056381))) (node (node (lf 819742003734659206) (lf 10469802012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 116561118134336) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 138000521019440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 828753601236353050) (lf 3211569) (lf 3211569))) (node (node (lf 6510092317) (lf 1117009263874179112) (lf 6510092317) (lf 6510092317)) (node (lf 56630151028807) (lf 8634085152666482901082) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032777) (lf 1130525566220091472) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 8560145030894435418160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 102263641554996) (lf 11074084997) (lf 11074084997)) (node (lf 1351139265060642852) (lf 1008906378532012084) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1695823) (lf 137998105100300) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 927837191354318982) (lf 918820090991149084) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1387172460461588500) (lf 119858981978166) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16577716375) (lf 1103509462390210586) (lf 16577716375) (lf 16577716375)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 100059182432296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 918844281857867848) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 138002266783818) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7231916400593078714404) (lf 3522875) (lf 3522875))) (node (node (lf 1859747) (lf 1053968763756265512) (lf 1859747) (lf 1859747)) (node (lf 57729259986953) (lf 1053968763756265572) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 6051198663690790535176) (lf 16040960235) (lf 16040960235)) (node (lf 3441003) (lf 127555697705030) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2751602697) (lf 900822184887795723) (lf 2751602697) (lf 2751602697)) (node (lf 8707709976289488437388) (lf 1008916274136809524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 1130494775867523092) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 1116978477548339228) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 8486367067296275890234) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 134701180977188) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1053942375476805672) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901296) (lf 9150639012831959007304) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616103) (lf 1130525565012131902) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 8560289139485441769508) (lf 3260743) (lf 3260743))) (node (node (lf 94569074278532) (lf 1116987273641361452) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 1103458883646619656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315693645) (lf 8559964864919107715080) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 8560226106682844512324) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000834017453136398098442) (lf 1053954470104891403) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 123152013983796) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 1130531059751780372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185273) (lf 936849886958714892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644571321) (lf 12483067962) (lf 16644571321) (lf 16644571321)) (node (lf 1126021967331803290) (lf 1130514568285077542) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178789) (lf 747680007421476886) (lf 3178789) (lf 3178789))) (node (node (lf 253975) (lf 918844280247222312) (lf 253975) (lf 253975)) (node (lf 55531042086981) (lf 9150639015030982262860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013067185963174) (lf 138002668585030) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244369) (lf 882796792335859750) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981531652230) (lf 105564659515436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439491) (lf 1103486371437723656) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 7453232278088559411208) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954848891969896476))))))
set_option maxRecDepth 524288 in
private def p31605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c34880650162180284dc0590326426a88cc6910bf9445e05d8600a1ff0a9c87f511588a2111c21f90fb0d85444e0938c82a22311440938c94a17b09e434a8691046608dc11c81a92179443e3498691081643ec208802900f544363ea8706a217080c1048bf0a2131a5488446cd8faa1b32881c695220644260c982d9220f09e41a151058c1a340a881d0c1191604a4683510188a233ea87fc2b920de0c1a87ec7f50e6936262af85671b1143ee3498691081630fc2148d7ea1f31a4459d50f78d222b4a87accff0ace35ea38fc71f00f91b563f286d4a1e732a4878c5671965404e317869920261f42877c5ef175d43168628706a1db05f40b190eb815201ec874c6dd0fc61b4a873c6951605427e34f803b007a05da35cc0290392018c0f686c9001a1ae43ac83a28e07115484f46c3889a11446bd46c18ec602a436186e683931c0c38486b90d821b243b081c8a1cb1b8405446bf81521b7437086b90d7e1b243ae81c98392018a871c0a907461b84870c7d50eb9437e384879f0ec14376029805519f5436e68f90d98ace435a84fc6930d22427a86bc3670751435613c90d3803e08da868c0530d2a1a440f581a9219f09e411b50cd88a2347a865c03f2069432603c82930e3f1b543f2871ea18f00f403250b3a1660782862c7d50dc11c8e3608722839b183465c41c9800a0e8a0e2c1c5039a07244ec50c184fa424a85fc27d00b60b5c0fc46ef8f8a1bba85dc691138d424e34a8691212542ae34a86911a9e09f4849c1b7046d353e85d8ce91a9e42ac6889093040a4302849d093217d430e160834520a542fe6a781e1217e092469950c1983e00ec81c50bfa17633a468881ab03c208e434a869104f208dc00f90a5198601c485f80d1217942fe34a82790d2208dc00d90ab087e423405f81971b5942f613180530d2a02a484786e1068a1afc19d8707058207aa85dcd4f049a0782850d0a10e0542e602290b7835e0772829c29320a607aa85ac7e30e05353e62981e121660314849827300de08e434a86930d22091c11b8ce9003e008c01990a51986058c03c86d30d721ba46a7833f0176065c0c9840f1b5a32946ce80e709ce04fa6a7c1e11a9e42ce34f869d0d2a1a4412f8279215d42ae0f0869f0d3a1a5434880ad015e0cfc14b90ab2163097c857c1b1046d42ae0f08695015a02bc19f82971a660d1484480b104721a7c34d86930d22022406d80d7081636941af8c1f1b3a424c16b805100e63444131820901a940a62088693085610a46c68d791b4a01542218363075a42ac6d6845b0a3e148481450ad8fc61d62855c44300aa061c05486e10d7e1d741d050838d3e1a6c34a9082a1531a543498158a117191c31d805900b60bb484550a781ae0192852c18f20f9428e074811ea1431f8c3644d4f869a353a0f0c6950d22078284fc4290815427636087088f7b1fac3de509b85b2047a84cc0d90535425e38480a90d821b9284ac6950d2642420f0c279046507660ec801503c1424e0bd86950d2605f40bf8cc3194a4246078815ca11f0a4c054871d0fc61b7206ac0d505261c7435c86dd0152110c6c6508d889e3632845c695016602d41a150898d2a421e05680af068542160d781f880d7015c03547cd8c2a1b1636287cca10702bc06e835f067d420602080668fcf1f9c34c507f81ba0a6a83ec6950d26057219ec6450c76131a19dc33d01720cea83dc65b071612d2837d06f0e6906ee32d8682837306e40dd864ea0f30c7c83146c78d8e1f7a83bc087087941d63eb87278fd61c9a839c6690cb21ac41798682a0e3410c01247318fea1cc2837c7f50e49411615d87298d32411439446778ca219da3c3c7db0f0d076e02481da8e7b1e643d4873ca0db1e0c3c8c7f50f2141ae34a8315056608c2834c7db0e51419e00f80210a9541960df827b0461418e0438174a0c3190c31a90189f4309e4117475384ee08c2247c48b091e0e0400787530fc61ada3d2c5e507fa10d2243c5290fb21f6c3d2447d88fa02c42434e8b9d1608ec7d0505f862a06c482ec2790461416e02b80dd00c92dee074810c96e32dc42c3859316f52dc65ba858d16e1416682c8e31076e38b2343c6af0d0d41661e58e33077638aa82bc10d003e077282ac6af0b61414e38187e30e39414605680b10a3d413e3338684a09b0c7435643cb87960ed4717504b8bb241263298559208f1a643d790458fb61fb2821c1b3036a193a820c45b081d40fe3338680a07b117c05f503b8cca1a1281cc05700c940de4fe831915c540d602b83db00d140ce2f486aca063115c242502f8d221a54582502d80ae0374034502b80ae0f640345029874211b43ac87e30ef5409e13a86028993132431f84c2a04b14ac3564c17981a139c60b502386d2408a033c05701be0f5c0335023884a408622a8406a03f17a43228637203b0c84356501b8c8a18dc80cc31f0d59405e34683e90baa13ae27590158d321e44809c7f50fcd40460db822ea01f194433a8553201b1f5c3d6c7eb0f59402e11f90098d321c5c3e787eea00f1a341f484f0a00b03bc07c8172a00711cc23d80bea00303e40ab45f38ca2198433b4497892a125c01245f18be217cc0544fff8bba0a3430c4ffd8d1e0aac1928304840306dc13b82009ff7176c20e4ff9851a177411f4ff783ce085a339c6510ce52dbe233846b16dd) (ReplayFast.packedGroup 6 0x58c87d46e78dce02a28c0cc9f09ce325a8bac7d50d7917c60d185f0a2e314942855167882206742365111815a02e414d46bf80a21afa165c6c1074d0b1616582c5202543e6145828d12f91b0e3618d8d0892367287bcd5f032a324a36cc6dd015117c605d80b90d22180436c81930be243c6878826b04da33ca878cd1104d2359a2f8c5f1026636aa2f8c0cb0be243c46849171197a01c40bd80bb0172014434986910d2a08dc01181a90362103c6708d97040a113484b85671b0943c606586d903261a7c349869b21e20d6c8b390f721f233cc67f911119d945a61a38b24a1f302e48bc90f9041208146665111868e139c59250f988a605ec028807101521b8c3e2879d0dc21f54383869b0d3e064c1ad81eb058243e4229817b2222355287cd0f9068e45a48b750f980e2114c3498b2521f245a62738d22a2cf1a6c34f86d903260d6c229917102f602e43488695195232bc6558209068e08dc43981a921f143c622980cb22e2459c654917102f602e402886910d2a08dc8ae9143035230a4653806f040a43c484b516788a6032c0bd805100e202a487b86e30f8a1e7436e87e30da602e4348869522ce139c119915d047245d4621516782f6143a888c4e70a1d43de05d80b90d261a4434a8c83881e008c11b46d98be2049c8b8817b0172014434886951906322c64f807122f2459c11b81b1190e08148bd8ca504d61b6484b80cd018645a46475097a12e07b22f8c127032a322c2f88209040a323c8a18c868be3049c0ca8c8b032e324c05d80b90d2217c487b917922e2320c0388269019605ec02891810e121e7c372911101514606134869503d60c944b545f1824e06546459179032e324c13480bb0172014434885f103da156c3028ca50db3159c64a45f180a2049c0ca8197192645c464180cb00e2191c31d82f102f602ec05c869f0d361a44384879f0dca1b641ad8ae10be243da36cc1270e121e7c36c9171032a320c03880cb01721a4434a823322ba08e48ba8c24a2ff02e430050f984d6014406680a90dc21f5438381ed0bde43e28b7c6930d2a45bc1928af8a2fb1a4c592517b817602e4890517981721a4434a9177835208da8bac02902c601e28b9d14319d145c60c8914da12a4532846c4532119431686281f0a2df1a4c55f516d8f8a1d128b5c0ad01720a7a8b4d15d1849459e2278c94a2cb112c05451639a320b1c6474ccd8d221a548578ccca28706c48a147578faa1d5a8b0c0e92135457e3a48762a2bb1a4434a82490465456e13a8600a1d343a40545153808a452612681b103ad451636f80a8a2871a4434a8247046944e61a682f0a17f06bc85f4c9da292327288ec6cd0dad421602d9084a23709cc19f5113a29602a285dd07d01d605e285bc26f046d068e34886950345424e0ad90950286191c31d90b70172063c84982f0a16f315c0ad47378fd61cda62bd07d01d64254093812d18ad316602481dc921302b414f415b828642ec4848cab02b62fb41048cad19520b74889415b921232ac0ad8c5900ae00f403280af01be446c65c860d1985427e02490b69213056c62c89091977015c89c490997da04cc65d47358f021b6e3a486da84ab091c0ec415b82b6329c07e869104aa2fb402b8735007e429c88e892284ab04c465d415b828642ec12a8cad02b62fb41028ca905ba048c641415b81fa18cc34886450e6a12dc0ad473580ae1a7c0bb909f214d09563488a90834706dc13b823682b70404082890882871a7c34881a3028631640b9892302022a420a1d0bb0e6a40bc0d1869115a642548a99145015a02e434d869f226e2b84191835b0d261a540a1815b02f2450c34d869f226e2b84191835b04aa0a6a0a1c0ad212a315c34880130286450c4918167184a09540495145a12a454c34d869f226e2b84191835b228a450e3488c8722862a428acc27103f1455e33a91558d321f5c3f587e8a2a71a6c34f913715c20c8c1ad86911522195c16382ab05061a445e381cb0b2e0ae410b91518e561c3e3e7870ea29f004c01d817902b5068e0d1909501d641f40c8914d8c761914265514b8f8a1b8a8a4c12902662faa64ecc9d024e30520d1c735226e2b84191869f0d36068c641812717da015c01e806501ba0d6a458c0ad0166431a0d1c7350d220164074811f017202ec0bd8195197a45240d186011985068e02c90bb0d3e1a441368453116622c45dd8525033a068c65c8923015205d43708cb300861c0c3ea90a7196e1d745f6836700c20e828a4c69b0a6143de3008ca48d8f1b1c3c5508584e2421239ad02f0e6a43da8a3c01f002607728a2c6930d2a05740ac869f003e004c07581d704aa05e23c9c7eb0f251cd615586911522195c85d8689060e1cd43fa87250d222a4415c914383962f1a166c6610cea0b3410583488fb31f6c3ec51418dca02a289fccaf212a324a89ed09519591e163f58784a277195c15382baa27303748635137868a44dc8174ae18d221a5457091378d2243dc1928b3aa26b0a9c15c51318d221a548985133831e0d0a898c2350466007c05c907ca12b063484a512f88b21802841c0ad2105305e60b8beca25b117c300512b88b202fa894c45f0a3d446e01e911aa24f445c1a151258d2a064c16c8342a2470a04890c6910c01447e07590a4a23b44746118161185144760b3816318b143fe32b90fea237)) (q (ReplayFast.packedGroup 6 0xa4a2b1c6910d2a08cc11b8239035206c437087d50e0e1b743f186ff04da01443448bd71a3e335c104802d03aa074c0f681eb0bb20a942b1510384da01c40c2805101521b843ea87070eba30ac67f90f51a4608240f6800d075130ae038805101521b843ea875d06ce0f9c61583a0a0271b743f186c900a21a4434a82370362331c016820f00c630ae1de8d0687cf0d9c02880a90dc21f543ae910e826f01c402880a90d221a541379143065608cc11b8239035204dc6bd86df0fca1aec36e87e30da601c40288cd7187e00b41f3413780e2014405486df0fca1aec36e87e30da630ac0168dab19fe30bc1b381369b5701442b38205212d30ae36f87e50d761b743f186d300e2014466c8c2b06ce00a409bc13700f135ce09d86051b3a1b0c0d1832321e20614038805101521b843ea875d1b1a2f6e1b38bdb18930ef46d54bdb80a20e823a2c6e10faa1c1c0d18d11064643c42f880510d221a548b9826f040a06ac11b81eb0036007c16082c7023e3292302c69108be181413f86008c0b0b2435b86050dcb1b946bd8441232635fa372c4490886464c6c846b784ca09a467646058592117c0c2807100a21a4405486e10faa1d7438386050aca181e02886910d2a33ec68f827b046e08240d481ec8c0b117c028869106520d9c1d485658ab609ec3024329a326462a164c45f035b1a448ad413b82760ca46d681ad1b0a114403881a31a1209ac2b386070592357c0c285648c0f0ca40d680cd189209bc6954565834634243038d850aca1afc1048d2a8c0f1a4c6c283b3077235cc8118d9e8acb36142f8826f23122f641dc8d9e835b032c0d6432b84de45720d6c13b065236b46cb844d035a0b246af43038be21a5413986b7067d0b2603885f100a21a4434a81a304f2342411b834304d606a40d882c119c208140f587090f3e1b94161c17d015106b60d183291a1204ec6d6844d00e20614028826d01521b8c3e2874509d22f6c34491031a56082430381ad065640bc16482c30b6e404a0d6c60700e206141368303035a158e2b28563202544863ea875d21b1443e2b383a8a2071b7c3f286bb0dba1f8c369832900e20144348869504de45741198237189a08e40d4802907cf46a403c83e7026f04dc0075029a20633c26b3cd53067e0d3469e4d518be21a546798d67067d2f66349869108aa0384272d19b081d0ca60d1813b09ca2f3c194908d030e01c4349869117b202f4130827904de103c6a98cf31a320da42b380cd041244bc6a84bd9827613945e783290be21a546248bd921e2099c135833f19da359e1a68cf097b31a4c3488695046e008c2068411081e11540d88233047218ec3218583211a061c038805101521b743f186d3235240a42159120979f42ac6b344e583460ca4349869117b202f4207802304c202d434a826f046a139406680cf233a1c0c69344e5847204ec31d86910d260ca43218583081e0da4010840b09ca42340c380710be2014432280a90dba1b8c3f187c50d921d148d3912108c61c0c5e7832b0582047c2654bcf80e2014405486dd0fc61b4c3488693081610443448139060601fc8878c2f179e30cc2b382090359448634e86910d2a10f404891ab0d2244828d3c0511a2236346998d79041200bc1d9806297b30ca462481a317b131262f886910d2a030406680c3019e08dc00d80bf08aa349c8ae8c4897b304ec19190f10c761a4434983290c86160c846818700e2014434a80a90dba1f8c3698bd9046608dc01181b1081e103422a91a7235704e458285ef160546a6014807ca34f104411c805101521b743f186d30c76190c2c1869100fe40a40489121924617bc4905029989230bc61f8c2b0772159c10286be97b301c42f886930d221a5411982370472008c0d8840d19d21044814802d00fa314a194d12104c204ec273908d030e01c4028827904de355469180cd01521b8c3e2874517b20d1c1944bd98276423403881872242098402884e704de348c06681a319fe08246ce82791aaa2f642728689060643d40d6c0a90dc21f54383909703e206b4164860720254696058829ea3473674321863b0d2a468a890c13b09ce3674846818700e2448406680c31a46457462151a38b0643d458151258c1a348a890c0510d221a540d1823719fe06a40d8826b19b2081487a90968277465413d912104f604ea45fc44100a20d9c45f4d4980a222fe1dc83a2827744946cb8d9f1b0a0d9c1dc91a30276357a35bc34d1a9104ee34a8d9f019e01c40288691034608dc68481a903623384102802d00c61b243f186b7001e04ec09b88bea34744946c283b90882033c0388185231146862ad85fca31301443488695034608dc68481b104d24624670512584f644928cec0cd018630ca8c3d187015144be1d986bea24b1a44300912f09ce18ec322845d224a132a897c691225e46728cfc05107720e9a8cec4e7030e01c48ca8d91088a462c6bd512188b244828cdc01d017d466600d80b5046d22fe6cf844107ca01c409a869f0d3a42f4695915d189a10e40ba8415117d44966aa8281224a34fa8cbcd7b232b1a54348827b046e008c349845d081d464e22c91918d22463e13d8600a31b09ec11b518b80a21a4434a8d910196068c13d8237077233fc0d8826919b246260548205005a461e37086cd00c5461662987031b49460e6c686c3088e) (ReplayFast.packedGroup 6 0x1d6c3f2876b07da10541958c3680171b7c09b800b035a354c5e7912519e5002e00586df1ab233cc09b86930c8618ec22c8d530b061d168978bce8dbf002c09b86df087e1d140d688930e071a4c21f85f10a3e04dc09a869f0d221b0c6bf840b0e06408c23a81751ad6460c6c183c711f9224e2f884510d8636941378bd88e8b1d148468dad08a2439a3a2c43f03591b7e36f800b0e8a06140388051035a43c405486e10faa1d74165813d19ed0b2e0288d8d18920b2a3a2c1370d26190c31d845708be1c7487d91091a051b7e00581370be21a4c36f87451a0603844498c388e8b061403880510dbe06b48788745015130ae0708c388e8b04dc34986430c76160c873912f0e891b7e36f90f119ae0614038805101521b8c3e2879d026e190c31d85831aba04dc3498c2b225f159c5d54c2b830a01c4028874501511b7e05e8185001601c4028845d08b236446818d7f06ce09a405486e10faa1d741d484618d224682005cc2b0dbe33cc005813708c206b45e78d53224b1a4c321863b2213159c2c18baa88c304dc038845f08b6354c5e78d550ace0d9c23088be9af71d6c6a8c7e50ed51b7e36f8c2b887e110c22381ad1b191b7e00586df035a43c46154c3984de02fa615c6930be206b4038818500a202a437087d50eba1d8c36e87e30ef6147c29086911b060f3423684111872102c6bd476380a20ee416546df830a002c038805108be116c87880a90dc21f543ae86df19f630ac67f46df80e2061402880a90dbe1f943b586dd0fc61b4c22d80bd026e1a4434a8763077235ec61c83ed000a35423b1c071030a014405486df0fca1dac36e87e30d92117c22d8137221235ec61c876307d94426038818500a202a437087d50eba1d142b391430d7e22fc1028cd8a1df11146c250e78d26190c31d86911b1a160c8778baaa05f014405486dd0fc61b240318003212d002e0058cd69abb143c6844cd7826e1a4c67d914319ae08144d64d51865608cc61f823900f930e620a832b187d1d8e028800500c608148a18cd6801701c402884430772002c0d690f11872357c0c387629873002c0d690f10772110c0388051030a1d8e05486e10faa1d7416546eb865630ba165c3a1074e0d841b38d0721ea3672005c3b9088601c4028800b1abe33cc0c386eb179e43c42b382ca8dd702f4221813700e21a4422e8d5506ce118436dd1a1117d11863ad87e50ed60fb420a8329865630e2005c44308c601c40288185065243c423080a90dc21f543ae86df0fca1bac36e87e30ef606141dc8443026e01c402886930d220e841b0800b081a459c09f432988ba061405e83b9088601c402886910d2a0b0c054826906520d9c1958233074230bc11c8763082a1b6c8d442c380a21b843ea875d074206140388367065104de0658137058618ec32284c7221234f267bc1331b05158e8918bce880b1a4c28f869b0a690b0e09b85631aa504de2b18137218204ee0998d5c826f04ec09b856300e201442028bcf08a204f430282c2880b04dc8c8413b834604dc2b180710be201440d68bcf08a204ec202813d05871d743ea86e1058504f62288051027a0d841b38d0721ea33dc1d34d078d261a4420744058d2a098413590f1067e340c1a680e1211602fa09ec45100a20e841d483bd0ace341a09dc563026e06b45e78d51205e014409b813b0d2617c428f85210ac606b45e783b91aa21014228863b0c86160c038813d21cd40be34986910d2a43d46b3c40f004642da202c4510d261a4436e86e10fc61f543bd875d08da0e841d3841106c2101487a4d518772158c09b81ad179e1144349813b0be2147c290807100a20d9c1d087590eba1f8c3ea877b0dc211b41f4902f027b04f4054826104d6354209bc5630276117c5e7813721f6359c3068d1e9acf17c405e86950ac6359c09bc5630276117c5e784570c8618ec09b8d59224a349c8608d030b06159c10489c2a24b17c405e86950ac604ec22b81371ab20cfc1a68d42a21f183468c4c2b87720144615510381521b843ea875d077230ae1b383a0826f068c09d845f026e158c5e7845b087e190c31d85830e3e04f487385670c1a33b238fc60518564492302c26704d633b209bc1a30ac604ec22f8bcf08b6115c321863b0b06181438f9103065605f409b51038d3a01d420a84390d2a2bba302c43f00e204f409c91030c0a0cac09bc5630276117c5e7845b087e04dc61751038ac604ec22f8bcf08b610fc67f813784d604da302c02906ce105403d86d70faa1d7430245638196158a87dc4571afd35e61958c529ae70f142364cf7877a36525ebc0b1017a0a6a38fd0f521cd1c7622b845f1b4918160288d728ac7061409d80710d261a4434a856308b6102c207841100460da430281a3232a08dc11a826f04721c746c68cfb1a3e35ac2238209005e43ec38f8bd68e3b11442218d79230a469c017911d00f91816349845b0d22103c1b48361003a008c19180510d2a068c8ca823721e209bc05486dd0dc21f8c3ea86c90eba469c302871d19f5181602883a107520ecc2b38cf68ac704ec30286c30346158a6b9c3b90741158e6b9826d030a04dc8818d7b030a01c467d84e904da01440548563016a1c7637087d50e0e1b743f1871d04da17c402886910d2a347c1048bd7047208d400f81a903d60b04163811f19292f5e13686ff868e))) (q (q (ReplayFast.packedGroup 6 0xd3489e82ec8277002c09d8972827b11246a9413b83460604349800b0be21a543b1813b05961a4434985f10c761a54322813d212a0574010840f08b6132a09ec6b7232a002c0288cc3195632a48798451019a082409e8d0706d232c41d9902f0392001c0f6413d8016115422d813d19710b2e0d1818107ce30dc34986950be20574075909517460b2c878813b07ce30dc84a86470c760bc400590930c0e1b6c22683eb0e05181e89886930d2a17c40ae80eb019642545ed86b90c0e01cc02880a90dc21f5438386dd0fc61b4c11c800b2126082484785ef22de425c0f883e9000606ac163807d190e093461243e7834604ec16590f107ce1c262f88c5687cf1b0c0058cc3196e32a40c08073001632ac06683e68d73323c0918c628c0f322c0918c5e8597464409d845f229a002c22f82c308b2032c21f8051195632dc65c8cb304ca01cc881413b801617c43498695027632bc47e913e8277068c09d82cb0be230dc137860682770b2c34986910d2a359c2f8813b21e2315c361800b00a2330c6548cb70ace0d9c8a183a9194e1d840d582050f3e1c240f646078d3e1a4c34a87588597068c00586b917b202f42f886930d221a5430382cb19652f6605e800b0be21a4c348869508ae0b2c65c46078c761ae405e800b0be219146248bd90c0d312600582c3027643c405e85f10d261a4434a82cb087e02f400586910d2a330c6548cb700e6450c1958237194e30a40d480c31b551ae635c8cf6986f002c65946b9817a04ec2f886930d221a5416586b897b732940918c809747325c0918c748d73068c0058cc304da0ee4067843f1952159c005805122860cac6538c29040a1ae209ec00b198632a42b3863b0c86160c13680cf087e014416188ad01521b843ea875d233d04ee09e813a92e744fc65786930d2a17c447ec15d01d6048c634413d8d2209d430086c1001618ec322845f19ee04f4303c60719711d8e659909502ba3254075812318e1181e84a84ca827b068c22e82750c0e09d42f886930d221a54165800b08be0b0c21f80cb04ea1a44654826902791d66854815d003203ac05f80d902f11d1685686c88d8311640d64607801617c434986910d2a32dc165d0d302b90b0e0c4818b193e425465e413da34204de02880730d8222fa005c0cb026e002c09e82c30c0e42ac86086db0596440236fd16f22f90b0e09e82c3001604dc303908d0db61c0c22886de8e3f0d1c8be47038d3e1a4c34d8bcf034634441ad8209068e25ca36dd0cd1a65181e09e8605887e464209ec1370c0e04f486086050d2626b209ec1a3027a33ec303813705971a4c10489ac827b18ec38186430b0604dc349813d0e8a33ca09ec70302fa01c402890f101521b843ea875d0c0e0b2c688813d017a404a165c70302fa43c436d863b0c86160c09b8693225e01c402880a90dc21f543ae82ca8db71c0c0be90f10c0e1a4434a80bd046e1b6c1194703a326181c16186910d2a340c6ac826904f608dc11981850db706a411c871e8c0f002c68f800b0c0e04dc0d186da8c0f0b0c00591931a4d0b0e1618447088611048cb8d8c8c0b082481442c38c0e181416187028e3f01c402880a90dc21f5438381370412423c0f582c122dd1c0e3068d8c8c0f002c1618d1e8c0b0b0c2f886950c0a0a041a1860705ae34f2303c00b1a3e448c038845f19f636141048187217918160d182c32322002c03880510d2202f422f830319f6354c13480a90dc21f5438391a10c0d0b0e00581370d26190c31d8605058643046a785830c1a44bc67642c38346002c30282c300e201448788703015206148878bce8e071b843ea875d0ec51b6e31d86430b061a4c676912f1a6518168c882c383460ee400582c30c0a1b6c0c28bcf0c1a346405e805119da33343818567040a072236dc00b05861b6c302d0f10c0a353a36dc69d0d3e002c34880bd0d2a0b0c11982370362097c011807100a202a436e86e10fc61f54364875d0db61d6438f8bdb1b391d663498691081a10ac30691a68db733b46668d33035636aa161c0bd001617c4028869508be0b0c052818706063424695833f068608241a282c1017a1a4434a8237046606a411c905285871a5405e82c308ba0ee4005807100a21a4411b81b111fa2e8c1318cff198e00b410780630d921f8c3ac86da974702f4005805119da348c6668367005a081403186c90fc61d641d048fd8d2202f434a85f1067e0d14119823908ba014405486e10faa1d7438387032232423c2ad8209117e33fa381c5f1017a1a541a182c119da333410290d08587117405e83b9001601c402886910d2a08dc0d882c319e634646688263041200b48c342c38772002c03880510d6e0b0c05446df8e063612005c1a300150c0e0c281871abd002e2f8800b060610fc36f81ad04e642ac2288d7f17b21b0a36fc43f08c6110c20290ee86070c0c36f800b0d2a09cc2f8833f069a422c6a180e1017d0c0e36f800b0be2118c20283028dbf002c34a82730be20cfc1a68d3d00161a5413985f1067e0d34678863b0dbe190c2c1800b215604dc349912e8607118c34d8533060604dc34988938a4a2e8a36fc5f1001609cc34a833f069a116436f8d428ed7431405446df80161a5413985f1067e0d3469e800b08ba1a5413985f1067e0d342308d3f06ce22fc34a82730be20cfc1a6813700e2) (ReplayFast.packedGroup 6 0x2ab20d0c69b0d3e019c1ad81ad0be233b436d8d2b00a6068206ac69b0d3e019c1ad81ad0d6e0614038800b0d2603546068cff1a463674029834701a2142c6cb82c300ea158c28f85350c0a1bec3e286e3222a02a22b1c43f0d850b0e34f8c4302ea0b0a285c18500e21a4c34a908d01522c9457286dd02721f8c37c81a70a46365206ac69b0d3e019c1ad81ad0a1617c42b186b7030a01c400586930d360d1c06880d51a222fd488086070a3e14d430286fb0f8a1b8c86e80a88c0f344422b910481ab03441a3818500e21a4c34d805301aa113405486dd0fc61be430386c30a3e181429a46c380a61a4434a80bd08ae08cc11c824d0c1a423c1018cdc8c0f061403880d100a6113405486e10faa1d7400590d91811035602980d1068e0614038800b0d261a6c60f80d50a3e14d430286fb0f8a1b8c05484491b19181629080d70076015c0d3815f0c0e025206ac0530d221a5405e871d046608e412680d5040633a22b1c6b70d3e1a4c0ba83e7017a147c290818500e20d1c0688605185e058c3fe85628c0b061403880530ac6058c629844d01521b848908c3e8ac71a4c34885628be31a6c34f806706b606b42f882cb00161a4c60b91688be31a6c34f835b02ea0d1c43883470be211340d082c3189917c63498dad18a6139c0b188f08a171adc67686db1a6617c4029818500e230cc06280a90dc21f543ae90da87cf1a7c34e86910d2a42c411941a18d6e0614038869309ce2c940d281a10a1602a48a5879c8587058c47d41ad8d2a09ec3488237036208cc11c80670d6e061403881ad19fe348c66c805304060d1c0688605211d06b6033869104f6445c34e869f0d2209ec34a8233046e06c412f81a9003e006c11c86b7030a01c40058605035a117c05f80d70dca2fe20d6c69b0d3e0d6c35b818500e21a4c36186e501ae02fc22c853321ba0b0c68181ad1a110b0e03881850d6e0b0c37087d50e0e1a6c34f835b0c8e18ec37582f10dbe139c1f38ce1040607aa375c071030a1adc16186e10faa1c1c34891a103e60b0408f46e580162fd4068910b00a60d1c84746c380161a4c34d8bf91a56035c27380bf08b214cc4498d268d7302ec8bf43038c8618ec34883db0605181e23a80688be3002c1658bf88ac7069c47b88f10df60fac88943298dc602a2181c57f0bf50b2e01d8057214d0b0e1618d271b3e03448b242c38882034c05441ad868e139c2928b2080cf1a4434a82c3017205ec0d68caf196e32a4039805304d245ec6619143065608cc11b844d194e30a411c80150066019c06282c880cf002c5f68417082a32c40338cb8835b01c416180bb21ba06b436182cb1aaa33cc5e78d5322f20d9c2b383031926039c194914319a200cc3ac430399e602ec0d68bcf1aa6159c31d86430b061a7c349811721ee139c194832b02c605d448742cb85860b2c05d81ad1b3a43d431d86430b061a7c34991a3175604e4490832b02e90b2e18182c3017606b4878863b0c86160c36190dd00e205ec05c869f0c8e1a4434a860705e2158c8a1832b046608dc0ba823903521ae41658cfb19161bac663836701ce058c01980c5001e17c403c42cb80160b1c5f58c95190e30941658567018a328c10390968d73002c37286b919f62fd42ae82cb1a191ae637286b905963622372c6930d2a2a6455d813911c91ae60058c0917c2159c0b188e48ac718ec321858300161a7c3498695183e34446528d8d05960b1c6d8856115322aec09c832b02ea2392181c63b058602ec0d686430b06191c1818cff1b3a43d42b182f1192e0b1c56845639b221a6c0ca85331b2e14945dc4303858602ec0d690f10c76191c30382f1065618ec32185830d86437434f869d087205d42b183031a0630bc20a816312050c0e34e84390dca1ae41814607858602ec0d680b90d221a540ca86068ac701c46d28d7922e61054064803321d90b0e161800b0ac62fb2161c2c30e111d6600786bb0fca1d6c86b4709801630042b1c0dd0d2a1a441378563046d1b9634e8439058e326c6128c95082a159c5be43038d261a441818aba8d73159c6bf8c3f082a2ab2181cacf07d22aa2161c071030a0b0c36190dd0d2a1a441378237003608cc11c832b22861b9438186b906051c0e0708457017d1b9616186950d2209bc303c2370c0e1ae606e85628c0f18ec321858300161a4c5fa8c1f1812305c89742c38d2a1a441378237001606b405882c30ac62fb2161c1ad01621a54348826f046e002c161856318010b0e03882c30d821a441378695046608e411b832b228643740d686e50162158c18145f1a2ea1b5a181c00b060630322b1c01b002a0192181c00b17ea30445f88be104d200cc20a80c9059343a403e42c3860632bc16482c286070b2418143e789ce46041638d0885970f6c2d6413b8016034c608409f8076429a005c1a3027617c434986910d2a002c86a815c80170b2c1f3809f014a04ec00585f100a21a4434a8ca9195608240f08279046e08e419f83430352430a1f3c7090be204ec06585630e120f9c165813b0016190c31d8ca9196632ac10491952156160c2288567103642f21f3c70902760f9c2f885638d2a09f41a182d7001632b21f3c0cb0e120b2c09d8323001632ac65b8ca907ce10fc226856287cf08240058cb700e642f409d42cb8276002c2f886470c761a54139833f0686)) (q (ReplayFast.packedGroup 6 0x23f60ca811e91ef004c81c48f181c21202458c331017d224e13981970e051fd60cb87f490e3124483d481b8a4e11b23fec2e705c2193a3fac28120790c1615383048fe7106c03d47f181be40d23f7c3d900d5097615c87270e960d2212dc25d04b61ab23f6c34f0d591fae01183968fd300141d047e58e16457c1d247e38502180a3edc01b03ad1b3636680628fab00fc81c47d386c60e8a3e8c19307d51f3e2ec86dc8f8f179435647c5a08e155a3e1c0db085e025a3e0c01f03bd1eee1b6836b0c9d1ee614083408f6f1cc439247b1807a40e23d4c0c7006608ec3d442ef8e8e1b7a174c2e90c820bba3d7d0df07451ea603790c8859301bc164476b80a6425a247c0530ed51236246848e826f112409b41c980aa07223d3c0cf1ae5143e229850e8f431964827479f8b0a41623cec04920ad1e6634a905e8f17110c6a4478180de46a23bbc68f21fd0f2e1e683ca80c7014403145bd8d1616f22ddc68b0b7516e634585b889df1a3427745558ca615522abc6530aad07ae02981ea80fb01bc03e413f80e204fa0a0c07102810e9602a83a4874701541d1407980de01e21f7c07307dd0e8602a83a0875301541d443a780aa0e9a0f7c05303dd07ce02981f283db014c0f641f180a607c21f6c07307d901ee037807a80ff01bc03f477588d23fea15ec65705790aee32b82ba857f195c15f44ad8caa12b2258c655096112be32a84ae8957195425542b98cae0ae21f8c07307e119d63288674860b1a3c18244f18d1a13c2276c68d09d90c263478308860f1a3c18346798ca219e2254c6550951156632985588aa3194c2a845538ca6154a3b7c659207d1da602c90c68ecf1f6c3dc47638fb61eba36ec7eb0db9003e3ea800e8db31f8c36c475d8fc61f0a3a8c7e30ed11d3e3a8874e8e7f1d4439f472f8ea21cba38dc7510e351c463a887108eb31ea43d347558f521e623a4c7a90f151d1e3d487768e3f1ea43b346f78f521bda38ec7cf0f811c5e3e787748e131f3c3d846bd8fea1af2383c7f50f751c063fa87b68dff1d243d046fb8e921e02375c79f0f8d1ba63e2879c8dcb1f1437d46bb8fca1aea371c7e50ea91b863f287008d331fcc34c46df8fe21a6236ec7e90d311b6e3f786988d871fb434c462f8fa618ba35ec7d10c5d003e35e800e8d771aec00746c180b6456235bc657226906ee33381ba8d0f196434346858cb240ea0fcc05b03f107f602d81fc83f7016c0fd41ff80b607fa18ac69506291a0632c8680896f196c25b44fd8d2613f227fc69309fd1406349850089f71a4c27d411f80b2047a036c05700d912ee32d84ba896b196c25a44b98cb612e22e6c6910b9901a602b80688d07196434246478cb21a0a281c6930a05181e06f90ca8403016c10046058016307a2f8c00b182916de0058c088b6b002c602456380162fe2285c00b17e113a60058be688c3002c600444b8016306a202d04303bd0fae02c90a286bb151c01243578f9e1c5a195c26501a21bfa181cdff024e3bf2161c51f093214020e6c79f0e8d06b61ae86a506ad04ee3a4876e815304f4032869504e60d34484833e80cf1f8c374406580ce02a4032813c81ab01bc063823b006601e2054c1a300ce4254323863b05e21a6c34f80a906b60bd2032c1ad0276015c34f8065214e02b406a41ad81d622c483e41a981b20a7a0d0c021073502a60d180a882b70644381413d80162ff2054c0670152002c09e8c008153019c84a86470c760bc4054813da0b604ee01e869f0d261a548a740d582f242a2054c13502864254005869317ea30345f5805304d201cc0c082c70152307c226913122860cac11c8bf117c2031401982c907d22afa054c07300a6002c348869504ea1b04608813b088202a437087d50e0e03548bb81f281ab09d423040678346019a04fc03f20b5019e06a8ca900a632dc0398067195e1adc655815b0d3e1a6c348869506b606041a380d1013e0684661844d035a04f484782390bde08d40d49096835b330c0e68caa834332bc654815b03420fac38f41a181a20604029807301521b843ea875d08be1a442fd855b21ae32ca04fc06701aa32bc34d869f06b632ac1a3800b17da027c8c98cc3035a182c660413d80162fb406f82030416329c8658cc0813f32f40058bed00ae32dc0ad86930d361a7465c85330a4a2c841f48b13013e10e206ac0d500ce355409e82c3001630040d681a085872f3c68c860b1ac906b606f80570d3e1a74348869507b6432c03480150076097c11a41a1979e34643068d58827b3464679800b180206840d68303027a002c60080df058a33440d582c308be03440be826300a601c43488565212d0b1602b82c48607117c18142c5807e01a2161c00b1802015c1018069007e33420d6c45f0d2245fc20241a1a32605f40388d1901a2014c1318d5f089602a437187c50f3a139c8b88d5881ab06b403386b70d3e191c31d869b06b603540d08cff1a46014c1a380d10a16365c0ca82f1192e0b1c55041a181aa02e434d869f00ce0d6c0d686910d2a0684282819504660f9c12682390c8e18ec17886df09d21adc0c280710d120b0c1a380d115c20fac2b185b70b6a17c45e88c8b058a2a822f8c053211e080c55082c7190d158e6888ce900a6080c84742c38c8e18ec17886df09d21a546768bd322c62a8489b901715361b7c09c88e70122) (ReplayFast.packedGroup 6 0x15c6fe8f319e62083c7b2519184060814708518b9aca462684a82b8a2ff02dc059805922fd461677b81271be1460e33391809d2b016c02c80571c06049c77f412580b6016402b81251ba604c474a412580b6015c09581251b81460602c88858922131a42bc88503ce215a8bfc4c70932147a7d5ca991f5545f66a980b70166016428f86670932131a8bdc6b11b4945e602c80571baf386c0948dd6a2ef3a646e2805900ae45d60908dd69d33049c0968e98a2e700640088110a2e3080c7094d038642340a8b7c14d02e545a639382baa2cf02d4055829ea2cb0c5c1ad48618386072c41a483f90c2041441f4f33a02644ea6f7cf33041a37ba8b1c209040a3cf28aec76b001a0ea28adc2051c653e5e1048f96a2b3004400d81dca29f40e400a81f8a29b17242e5857897f306045fc41c9839207b28a5c0f701da05ca8a1c319062944fe1b183af074144f60d5913784d607b289ac4b5022144ce1d180a703d91b3623686cd0efd443e01d910ea25f1d5c3b651258bee15042bc512386d2101a27ac4f502b9448618d86ac8283139c0a0511989360dc43275117802a043288ac0ab06d2012c012511387ea2fb2887c0d700d1442e23c8532a2130c84882c17502f203ac0ae45c588ba17141b88408a2071b6c38e85b8a2031c743cb48498e0e1c92422c84502020414482484591b6040c537481990321fec08287fe9033040c08088449017202c40c81c31091202e0e781c7101543fe3eb87ad0aa143ee34a83170d5943de32f8672a1eb1244879c66f0c9d4136359904c8f1b00f403544ad8cd233721cec37d073a12b4314862d0aae425415d439d8f121e34384872f073943c631582bca1df0df4876c53b0aa143a630f86212051439e2c990e70e12154c30e862b0cea41d415e50e78e561f7415e86210ce943762ec81cb057a1cac39687090e92154c31484aaa1b71764266859506fa32b2252c629094a155a86cc7c90c31435e0ba81730086025a86ac3fd0875434e33784c0995f41a43b18caf05751dd617787748343004c0d050d1808e026a82fc65720bd43363b187caa1971ac43b750c98d86431e83482b8a18b1b7431284aa96432c8403150c3838e1562860c2b70c9d42f6663903aa16311d429a50ab8e9212a2317c7490c5d42a63eb87272275429e15d90a38e5e1f8433b50978aa64256384872aa1270a9408082baa11f0a9415d508d8cd6131a845c1631c81417e39486b6a0b3194482c505b8a76154a82cd15520af168433a50538d1a1a62827c3e90b7140fe2cb8552a07b041415d90132077134481ac48b095540be33384c6a0570fa42de50298956405e15d90138e5e1e327fdc4930a0115ae2b5864e9dfb1b6c36286128f9b1f3436d4e818db639ae3848550981311246044dff8d1e1b726c6c72f1b1936b615390448f6f126428042cf8cc20aac15d87b7059d36ae35581748d8f1b1c2554da58cce191a6cfc16702c239aa645cc8b0d85367666384a89b2f1a3436e4d9582c63a026c8c7ad0dba188c2a94d8d8fc219d26c4c277036e07ea6c2c047012d360e4cc898b06f626026bfc1bd1af706fc3274d7988920d9c1d48d7b07e135ce22683670ace0ea26b5c567074d359e137829a9acb176467b4d5f86fa41226aec48b09d935662c985591aab403433a4d5380b213226a7c53b0aad352620a84131c95350e8aa85f29a7f185469ec6c50fb934ce357866705ea191a600c443077230041d34d2b80920442693d11d00f1348e13c80be9a3f09f40fc4d1981ee0572688c04d03b9343602680249a13150c336864e8deb02c40578600884711442ae83a2854301dc21186f502d10a6615080af0531340e048817899ff33fc4a68597151133fe2d08593129133ee139834291270d7c449853499ef14e42a941158d621ab2087c1150026043a679c49320f533c613c834099db144c2044ce9892612d2670c0db090533762d6868099b315443b187be873b0af4315855687270e4c00b839c99af1b6c362861899a3036c04b4ccd854a1cbc15c4cc78e921b7a660c6af197b14442984cb9892612da658c5d3185d32be3158550995b1e143d685510c5212a2655c4930971329e0378240994b19bc2654ca38db61c742de4c9f892212da64dc3fd17a51ce639c90692275325e1fe84fa992b053427e4c9380e201cc60d848b191f1e54645c7870955321e13c833e990311a42ed841e98eb042c25c4c71829a31a624c84fc98c70c643564241851a090262fc7790e36090a62bc71d0db5314e34c861b0ced31363f382a721fa0c22624d1550ce530fe38b8796986f0a9c1844c33836208c2612c07300de3092617c073183d30a68aa8676984b11a420f4c1f8a7616f260dc48b09e1305e13c831122651bd638b86f48ec3014c3b090e1213a439400381ec982b011c04a4c118816103c1b4843c981b0854604c367077e30161d18c018e8a018a5fec16700f12fe61328347064d2fd601780cd042a0f240314bf18a8217325f6c51b17d7126427d4be78bd210ea5f0c4f520012f6e06e804120552f660c6811e97a7126428884fa97a3032401a841b00f92f3e056829a9773038414d4bab805a018a1aec54906b92e8e2a5864e964342840f64b1384e60d3454c4ae1892212d255dd0a103d52a66070829e8db3111436c497380b2064c05f490f803e0432484c3530d59)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0108c9f07313fae00483a09fc317642a84fdb8c9615fa7d5c0cd00050e961b183a49f53036c04c41c988ba09ec2e485fe8007000c0e44fa7832e147a6efc5d10bb617645b9497f8b2a25fa5bcc5d91aca154c29d8b788b1f16542c7859f17812d6e1dc83c8930b2d742f78b608f3f1e7c2c685a113091e7e4c3859116b5076e0ed879e8f33037414f43d1848e1e621e5c1db1c660f2c71b41db83b60f426e7cdcf1bbd3e964bf8b570b42260a4bfc5a30b3e26ea27ac37f06fa25fa07cc0f909e93e8e24984fc9f17193c3dd8f658a8a00921f6c36508260fb23a9c1b70ea53cc607c84f902b93a3e79882091d1d160622d858091b703c484d48d18bca151c1fd85cc919f3d9446d88cf0396234246dc1c3038e236a7b2c8b9118e073c45d4f5b802e0da489a46e381d20b5408f45fd8cd615e22fdc5fb017a17f21c0c3c1083600d4064844306c644fc3ad90e10dc61dfc1c084d108d93d5e1b1844317a21b5c87083a09e3b177c2a84f198cbe14e487f86749e1f159c89b404f9e1e013c096805900ae04bc6ee44a9891612a278bc5d90c253c5607e8c9e9e2713dc0ab4e6d82ce05847364f0f8242013a31fc63f0c9a0bc21e4cf0f078a0f247f44f0f9fae0f3c7ed4eff879235a2747c2051e811f6e00887da9cbb059c062807a9c270edc7ab4909847601f240fc7dd0cf11bfe1aa89088a131bfc28441eb835607aa406c72f057d201e32686410995013e02785051aa514ae33a8487a0ea0aea1cfc6b30a610d4e1dc8fc4853b0f347dd41db877a0ee41df8ff2809f207c24381db009e0e7c403853507560ecc1de8e13009e002c05a80ab003200441a9852b0d5a3c3c8b8829c86a7384c05b80b501563edc54c83530901201e40f848703b60e7c1de880d00b6016400d8e8f1e0e3bfc62c82091dee3c3c8d38e5d0476201a787c01900223faa747c12703b5376e2f081cf057e42542ac480d87560ecc1de8e13009e376c4064e13a36235c26edc00b075602dc05a80ab00361ab48db8480901b0ef41df83b307720eac7f991b51fb90e7e40f81db073e0f441d58dda873f076c02c839f024e3c52295c0b7015646aa1cfc1db078e0e7c295435386a640cc14d452b80b2049c787439f81560eac05b8481090e207c0ed804f0016006c8d88c59085a1ab41cf8e130a563a3c1908807051a2032747c81f00320044086452b850608246fe439f80161ab400c801122e201648b3812b1e05013e05a86b3009e0e7c747852b15323e9a747d1671f460f347d2439f8d6602d41dc83bd073e14ac8b38fa8873f3eac7f8404f875602dc055805b00b2013c00d80cd1e260ee41d983bd1e2e082478c8fe11fe23c7462c84811eb61044217802d02fe0e7c7474f1980b214ac0938f189e2f3e2c2958f869e27049c02c8f151e2e0f342958f1283b7207c1d5805703b61e7c7b28ddb1c5d3d9602b879f07563d946ed8e369ecb015c3cf83ab076a38cc6edd1b322e5076e8bc83ab016e02ac2408487103e354c0ed8f651bb50e7e13181ab04760e7a8d3c0ab0022469a1cfc2c900fa0e7c36b910d03d93d9602b8c13180e0ebc6014ddba2b214ac19e80b50036376c7b286ad236f17a42f282309ecb015c6f8805b1c0602d400c80111eca38441018e13101a0a344038feb86420432709c019002245c26edc05900ae384c0948dda9ecb0d4c54c4e1380b2015c1d78dd9825237620edd1b7103e121c6a9842f085a0eac8d881db1eca460c17f41db8a560cf487d8e1303b646e219ec0590679076e00d904d03b5384e02b8feb204a0d4c7098e0d077638427f5c0571fd6158a8dcc28323720c7412f51b9816a006c1174dd19ba204a46f851b7875646d67b291b3a35e460c2d451b1803a004432d8398a35710b424050a38032004432d81109fd702dc02b801d1a0e02a274dd0a32275372631082ba890f121c44d4dc78fae1c9c84743d187a20f341e78fea87a33f9c1e88fe8903f207c02b8dc900b2049c74d481f8756207c1d983bd193e3d94770481f80ae207c1d78dc70756327c7b2481f80ae3732243c521090e11ac1d580b70156015c40f84851c5545c618f810c9eaf0ec47124eeb8a76174c2a9481f890e0eac05b80ab090a207a71ac6490c7a131a454d1711c0d207e235917d016e02d402d80571c0238c426c91b11152159c3018e348b0313dc28f44879dd6161423591ab077a121c8d583bd0b0211ac1d5917d016e02ac02d801b090a3e1c62c8f57040a207a8d5d17d2356136445a51ab88d60eac8d551b189b2133444491af8cd646028d5c0b7015646ba775c46b075602dc0558eeb23560f448d7c4851fcd46ae1d580b7015612147f44eeb877a0efc23583ab016e02ac2428ff28b0311ac1d580b7015646ac2c083bf090a3baa8d6c727057d160623583ab016e02ac8d6457d8b0218f42be51ad890a3b8a8d5c3ab22fa16c2243c4870cf146a61de8fbea34f05bc04951a382ce058473351a187fa17328cfc5e9012210f2451c36707d9213641d884d039e228a8cec7d723371c9c15c50a9a15219e26dacdb51b66465e0b18dbc9b6b059c0b08db4980b073c2f08558800700340018c04a2df0c6c8b750c38bc2430a76dc3b9078a3b6a8bbcdc9075a371a42bc05900ae45da409c8571025464e36490ad07413d9600e80110731373e0908dce84bb0a9412e4dfd80b6) (ReplayFast.packedGroup 6 0x32b2908c1c7201d45c608291709d773ab475d85671d65483e2678ac0a41b073c8ea520b8386266280bd0170961479e8f387b2a4130ab4196866905e61d4c1755207839624f219bc3371a45481615286630d79480e0e38942a403425415f51ff8b3626826cec6551b39333634a831b029a33328fec1c3057d47ee8c48556a3bf197c8ef51f9839e47de15282b8a3eb129c41c480d901a1a628f7d1ef176d47ce0e782be999b13f431b86ac96e7333434c4a2b862e0ab41968314941f28ac2f085df141d28ae51585e316e547c622e8582a3df133c0839170a3db425415e51e98f661ed4397874923d20af28f5c4cf22e343a48b851e98c5a12ba8f3c749096147963458a6b148617546a151e38942054c27e51e188aa10228efc5890ce94776396872f0e921a6431284aea3b7177c44c51d9980212ba8ebc6571851331e66384b0a3ab1a2c29d85d323a7411c2a951038d1614ec2e99102a3a319ac3274c638d2a318a8e7c4550909473672e8676a397125c25a84b706d2042401251c9881e115421e51c7833a23ca63ac39118e9471618e8114a387013c43c4877809e21da8e0c01f004208dc05e840e990702e405d8c82a37f063c19f4c37826a30da8dec4cf21cf176487351bb8042005c08850f7a1ee2a328dcc2a5057911de23b80bea36f041415d51b58cb21abc35651b38936009260fc5d3183d46c633584c0a35719ac2c151a78cce13026d6c68f0cae36b28cec4af232b1d243d9518b8c9218f42605179831a03c40ab51718cee30363eb87270f0a303289bc62d095543d68ce8678a1df164c30a50e78b262f62837c7d70cf1372636e86c30fae41a46e48674a0db14e42c385d91d01419683684aea07f331c25750118f92184a7a1c6650af13c6683482be9ddb0dbc01086590d2a199c2659119055a047a72ed1ad0fad384e01282b50797127432741db83b60f2a707ccad0fad37b600b81dc9b8f164c8074da5852e097a6b5cc3906b5045632c81149acb30dc83786b69a9f17bc5ca4cc3809a10f265bc477196b0e3421e45f39b8e17ca659d069057532a6328865514e9329e315830899471a2c6514843809e210a62fc4cd099e2d5a62bc28f19ad31363eb867298831cbc89d4875809e21d2617c65317c1220e2ca8882984f44ec81b4be18d16174c5f04c259dce14947764c0d8956300631682ba97fb1a3c6264be18a76328a5e2c5d917892f668aa867896b719845214a498d1e1a2c52449098b0e462a366c0cf0d9922862248c0c9133162478c48978bb2439a150c5e3054122460678c00826f033c09b488f8bb240fa446c46316b5221e0198908830f0efc7094141830e0502441c5d321dd21fe32d90f48fe711446b5450f81921fca018c03117f9062e0c5850e87db11041f6458183221602434c1911e25219e0188e5c9073174c6a748378b0e35923dcc1970f711e060788bd8883f030c3c041a380e201cc65b8cb3034632a48ca8cc30c8618ec20f40f9832203e2419c6af1b4920be0c88be09057171c832480984ee40423b9c7731012025a413c40b0812124c1b484b89013005400b8231017a1022001c56700051efe0a684fe8ef301c461b4773815e02c4118802308111c4e22f86ab84f602fa210c4211bda08247a1442184060814707441f8ace160c456409990a6026441342ef88d214a204cc85305de1a3438988530ee60bbc433868f0bce108440487bf08221aac351807300de13dc4418c41083e02643bc80d90e2b0c441ad47138bce173c037882f111e073c62f871285df214c32b85cf05de107e2e786a310a61efc03780731012309438a841f0ff3118c29a471380e601bc2e787bf083e118c4048c250e2a1a8c29a44218cae173c4398713104e179c21086990e36329c0cd87f88843173c3df8713104e179c038807300de219c0c88be1106e10841ba88390e321bdc40288a702d20dfc07e84b91115209e40488b28e27202428287bf0cae173c038807300de1c4c2f3882b104e1b6c3f387170f221084277837506fe22446748886904f179c038806f0d1a1a3c4488869029a094c6134713901222cc43988090a0a1efc32b85cf00e201cc0378713194e20cc41386db0fce1c5c3c8842109de0dd41bf882f19d220b2413c5cf0d1a1a3c433882f029a209a389c5050cae173c03880730e261c6c1ab87910d3221fc2778867112a220e0a6886a90cf01c403985c319691de63bc87170e36219a41bc7790e3620e240ec68d11291dce42988090f7e173c41b8715184a1c5c3bc871b0ee61d8c40e48678b9e21fc43385e710d121fe32b868f0db5219e32b85cf0db61a3c413481d8cae173c36d8623103a20e6037883d0486229a413c06f10ce090c413481d9012173c2f3882b207e207241bc6a30a61090e0e78242906720dc415c5e711411c563df85cf00e601bc44c85e71066225c0e782430e2a1c4c38c90690f221d1c210837506fe220c41584b901fa0afa415c07100e6122424984f11119203e0a68fa29013173c4048c2f114d20262e7868b0cae315a3dfc8a70b9e20ac40485e70bd221fc617853b0f7e1d8c81f880e9057173c03781cf04861c54834871b0cae0ae431386989013173c41585e5107230bc29d87bf0ec640fc4045135855a0baa81fc1cb207d43fe3e48614a0eb162c0e385e119ed40ce13881fe9fe71eb43864ff181d2)) (q (ReplayFast.packedGroup 6 0x166c9084be1a3ea19445f09263237a3fe28bec59b12793fe63288a1b173229dc8ff920c97c347d43288ff9099e2f8451b925125d62a425f0d1f51ff2133c18d814d0ca21a2c2e986c317c21e1c1f28501091249827fccb1f14362e648be8a77039e3fe28fac933179224cc5de893323ea28e2949c14d20ba0c6c0a68023062a0cc463884990a3614049499079081147d68fa893325ba0a8c32990c521922a4a8fad1f512664b7423b8653218a2a4c85e8bb0a3f32a4c8fc8ad4a5eb053418d82b5258911de0a68476a5e7126c2a191d0a5bb17842e98a34a3eb24cc5cd51f38ca617840e791f323ea4a7a39ac73508d93fe62c992dd1ff117f632585fc947b17843298a3d25d7073c94f4a3da51a28f2919c88f1275207e384881e96772cec33c4ba9a0ea2ea2904c839236f129c15f517d8bc2174c50b4ff78ce62cee806905a9653404c2574ac3a56e1c92540c7b50e223fda499c93316762eda499cb2924122cec4998a81144a2b0c15281cf0bc20ae43958357047e0a2c4d84b29a2fa2cec4998b29144a2a045cf81cf0bc24b9a499cb3b236e275c29d85d30d16194c49951b7967646dc0e79232a36f194c8ea8597136924ce36d8709111e24ca7e9c31b003e3f4a81dc08d02f12dce3b1883696772dcc5e38b731676482435886590d164bcc97a8a8b0cae1b0c3c38ba7159a0a9481d90451e2a2e4a863c2a5236d2dce97a92630ca62cec90492f7218e494451b8b7315a5431e35885d325d6174c32986c320d21e1c97c92fb054a431c97ec1cf240d4bee81d8ab8a5f328845c281cf255d4bde32986b1152227844a781c723aa16143b752f59676199c90486590636053463884990a3a35ec15a811f205d4bce2e79120a48f072c92352f1826a05ca86ec59721b91c7e2ce80610e3e430a977d095111d4bb62d3876e8f8301243e05207a40e2782975c6670ca62b8434083750b0a486a59dcb3b034a2cca91ccae12472327a89bc4d1020a1b0c8228787226d4ba614792e8a17b041485e52e98b2e1852973c65325cb1a6438d8ff89677069432989ff1676295c906859712f94b8e2e89250a5c30dd42ab52df8a7616ea96ed2db20b545f632c831b029a45f43338c710932146c2808d7b08120ad400b836902e62b84088517d829a196418d8667093214048be83f91af649fc04681749af71a546bd905ca4371a2c90d52db8e361ed263acc75071249fa96cd09520b52876346868b14394b5e15292d5839e436e8c4905a8e9b1d341a450cda19a18625d2c68d0d162e924c0c5950b2e2602808d0db20214a1e29f86630bde15a60f3856888ef0c6c943905c88df11bc23b5195895e465487650c9839e43228fdca1d039e47ea7fdc14d1ff510761f4841ca5a70df490a52d1969a287408281cf07391d9608292a687a732b43b283d28e3f1ecc38f83d2a59f0fa41bf84a90f121c7460f52cd8ca64832965c65323a94b261bf84a9258f46542ac52c582e605d4961c043022140f6152903ca4f31a5493c474d8d8a1d32960c4d514bd25c6146828b12e14afe24d8372a57b116c20552bb8516185295cc49b0c9d4ade3c884eca56b011c0bb5261a4c212aa678ccf106294ace1468614a50f005400f9286a563041482252af820a0afa835c34120d543163458bcc8f4714a43d1878521894ab622d8408a5571a2c36e503b820a40ea954c66b0afd4a9e1529044a54b06c493d517189ae45c2951d25d158928f66a18a3ca5431a2c92e5015a02a3572936c32d24d92e7e346868b173d498e3459262a53f314c39782b90c4e1884614529d8c4e0ae294dcb8b09b22d2a94cc4dd17154a5e22f8582a50f04449435295851a335a949c01b044e02fa944d28925014a46330865f15a1211e4239280a51f11a42358a58a51b1a343458a78a51711a430951e58ca24792944c0b504614a1e18d8172a1330d6c1379098a50b19445ec5283a4fe0c52940c31b24fe00947e9c14920b93f4629185271fa13f3e7e785251fa549fe15982b50049411632b9044a4fb1a343458bac98a71f8462951c9a39210ea93dc26f046149e6415864ea4ef1f9c3c89006a4eb495c853527386d21022938c0fd196549be2e885dd1439283e2e88a0ea4db19bc89a526b83860ae2934c0b9032e41aa933c13509e149960e58938a4c71a345d7526181fa05ca92fc1c323ed497633091d6a42b1a3490a525b86d2103292cc491234d495e3308ad2996732cc30d8627214d466e80787d70c56466a6acc1cf0b2617746ac8c0524ab18848c44e5d9cba19e25b9c1cf16e5494e0e582bea4a328dc2f08bc6a49f189c15d5243839e490a926c1cf039624ca925d06921e148a60e792288a8b19b42a2864ea493073c0e5893aa0bb417418a4cb38ca232ca4b6c59912d9491e0e78930989319446245245854a490e36190690ec60af49178556a483071c4a7523f892612d465c923d86d2012c1cb523b81fa423a659d1d70d861884659523986ea03f491a5237838626ba91ad201107148ce0e38946a46308ec517522f86ea03f425c522da12e0afa915c04d009212e2914c65716e5489e32c8695055a19a432752258cae1b72911c5d31aaa43b212ec28904b948862f086dca43f073c4f6521da1da42ae85587b2925b073c0e5892ca437411c87651218d2a448290cc04d0731485e0e5839ca42b122c6ce521386fe) (ReplayFast.packedGroup 6 0xc6c34a91b50b9e1abc15a8aaf073a1c7c4f688af0a6a14c409a81d908f210c4282806d02f203f43c48a2525a11e265a38a17133a073c0308df08e3f1abc53989dd115e14d44a58a6108c61c7a1cec25d0d5e19043408585155e0c6c34a91b50b9e0ad415189ed115e14d42988135086214140bc80fd0f12260496a839c9303260450d478994ee29f4245878913a126060e782b913024b624e8c9e913a11e1e53b92d715711e0e329825d0f0628145578b0d24fa28f45bf8bad06fe12a43c38a0f0d8528f63c18a05161a09745578a3c9637071c4c94b0d8f0628145cd4aaf8a2231c2502c25d06361a542f591b48f0709743c192dd140a48445868b97175a2abc23a92d316bd2c36502921125ba09745cd8aaf08ea2ec424589e916c52abe12e8a7b8d6614d253cc13509da281e282852e9407277c36d8709246511de23b8bb08f073f4c18d825d0d2a46d4357878313da14c429a81450a2e11e4218817902220054008823112f30cbc6b5478384ba1abc33386810b0a1a5418d92e3236a11dc9318a790f06280c2318475086205e407e8979140e277490b893892f3194c94a8978940709744eac6af0a691e0e12e81d90d2a0c6c14c86af0cce1a042c292e3236a29ec23a8431085a14c40ba81790a0a04d407e8aaf073b0e742458782873b2754501924707392abe3c48aaf06fa2d3a557ce8b1ea91e26245878894f714d412e497992f22c3438fc37d0e3d2976699825c8f074874255837d0f064adc5014789a43a12ac1be87890f061c243c8905b09da073c52e4a79947e2c6c50b828d053207644ce81c71e8d28fe12e86af0cce1a042c28a1b0ca647549069202947b2ec49678b82944b122c64784ec943b0c6c0a29268940b28e459e90c525ba4b9c0e78a929267199449949ed86364b124f4c37d0b2a4872499c6af0b4e1a02457c6af2161211e18d825d029a4174831801b017e0fd428987be90730df45a0483188f211c405f48278c9a31d23a9d101200d097612e8bb704ba2f1c3a9825d104e175c517482789ba19445458a2f253e070c4de475384ba24cc5e4458981fa4a9a12ec8271776209c12e82b505660a8c326858913da1d4c25b84b501fa042c1ba8847107220c401284df070e2812423c58904ba19343a984b7021612d44f688270566211c26f838714bd1d4e3a98a2513d91d4e12e882713da0ab451f8661167516262c48753104e097415688af0ea647d44138a12915f174c3458ba924522aba2c4d1f5104e097415689d7147e19842c44753a3ea209c12e82ad0ea6174c34592a28ea71d4c8fa482784ba0ad4159864d126628f45cf8827096e12d408584dd115e009426d838716bd209e12e8a3d173e29e453d8827055a0a8c971865318a61cbc15c81cf143a27a2413c2ad0546193418d814d192a140422d882701fa49d253dca79173e28f412e864d12664b7451a90c514f52e7e12e82ad147a29e45cf8a3724c617849148ad294f328f45484839839e47b441c4a2584ba0ab41518a2514f227c2512c5d30d1628923a9c25d055a1d4a6a1c38906e52e7e97a825c947b28f44f64a798ba64a8251ec4dd14791d4e2e9868b0ca61d4a51ec68b103d289632990c893db28948fa825d0546193449989ed147128964998a9293db14ec2e9868b0ca6490a413c4b902ee10ac413425d84ba28a4512825d13da29e42489211173e4b8c53d4a2594f227b412e8a3d1eca2e7c51285e11a853fde34592769ecb09745148a790922174c3458a7b13d935ee92a85529a87124453d4be18cd6193c2a1c5431ec929e612e8bbb23ea27b412e8a789753174c3458653039e1b0c834876324112cee2e9868b0ca630a253cc5d30d16194c5c58a290d8641a43b191f2947b196c18d8493029a35ec3378a3c8b1316244a34a1389ae284a4f6c25d150927a692e89ec928b178453d45898a76174c8de425d84ba13742c4868d04ba207e32990e68ea7350c521458984ba13744f49211175e25145f0865b13d24b8c248921104ba14ec53c866f248e49e43a9881f0b0a166c2be8588903f207c2a94a79928a27a490892e304ba288455f8661175125164f492e3242209744ea8a7909ba25140e3859b167516262c489a69753073c2c98ff693d30c6c5f0849113d219bc32d8d7b029a498c5d4926f14f628825d4c31b092219bc32d8d7b029a29f255ecd090a8a4a0251ec31b029a3fe463849e984ba2f8451e8abd24de2ea450e89e90cc213748eb4ba9957a124453d84b50c46189c345837523f52c8e8c48838947b2f8412e8a3d157b0c6c85e4a3d93aa137451e425d926647d455e825c94f7194c53d4abd8d1a124496e8653157a2a4a53dc1cf14f61b0a55ec6c3249229ee3b19069057e0ae407e862b25c212e212ed1f50cb624cc96e869504ba12449088a7b24fa287c5d681cf16462af433789ab1afe327c50f81cf0cb61a5407e810b057e4a243958d090e122ea2591c53b0922194c922425d84ba47d432d8933063612443378d7b029a2ec212ed1f512660c6c12e8b23217b203c0a68ff98a3a33c2591d24714f50976499831b16460c541918a39167a2b54549825d13912c8e0a681a516452f868fa86511ff247fc5f0926324a22ebc85e8a90a4a3133c928917d240e2cea928c4cf0ca2164c906924116752f865f0921186364a4a8ffc5d324a13fe67fc91f4a37b))) (q (q (ReplayFast.packedGroup 6 0x2e7e70d8f9904123dd25cbc65719512d7e8bf8d52969b2c1c1928ad4968f4ab42804b3b828e13f259cc02d11212c6e3368a3f0c9d2c364b1896b064a25f255bc1c31ac925e64bc8de922c63cba10bc1c3042d2abe17680f50c9d2a3e0cb84c894f302bc056833e94e70b542634a61876e0f3c70b4a5d8cde0f2a51fc2af14b91f0e02387c292f328fc4bc4a5d85620092529c27f03f528fe10782031bf528f670e8f9b04123de251ac66f093a0ac43274a03892e009408484b693d3280c4f4929a941f024421c4a058cae2ff2501cb63173613345de49e989a6133c5aa49dd9f660d1c7cc49799ec6458c705494b856e1eea458c04b0221220e08e8ca490ef03b4077864e90eb1e0c7b1820d1c151e8e32a87a2908f03ac0ba48398c9e03cc263474f88ca1d3a413c08502e91fe605f8789810a44223c3c4a109f91e0e10582151bf51d560f38a3a8e9f0de438fc4cd1fb915ee14787cc88f30cbc45844778bce1a448264227844e1e243c182b3044e11dc12e86b30a62287429a847508e211e43c4831b0af6134c43a8831065e1c7a2bdc25d0d6614c450e853508e211e418d857b0e3f0d6c1378839187115ee23a832f10f220c223bc25d0566089c359853525c611d43c48aaf08ee498c2bd8b97146a2a3c5af8595104d15ee12e86b30a622abc50e85050a6a11d43c4865306361a548da866708621a040ba817910ee161409a80fd10620cbc1ad82830af61c7c3a784d5142d1d3e0e78b0d0e561c243878c0506fa0f1c10d899c8e3f1354539457ba4c62d1c80a8b4c88ef097411386b30a622abc29a8a1d0a0a11d423884790f120c6c23b857b0c722e6c8908bb10862122c0ba817916c604d407e837d20ca13b22bdc25d155e0c6c2bd8b9b026a2ec42458b6309da1e543b1888288ef09743598531143a14d423884790f120c6c34a91b5086205d40bc8149022200444bc8830844f1c7c113865b055a1a5464f84910cde21fc08584b5230227a41c48c52844f4b8c38f84770e9e285c11392630ca62774361906912720414929474f856611dc3a78b991522073c6ac84a7112d1d3e12e82b30e3e089c93192e30cde11dc5cc874f0ca61d5454781cf25c91d56971865304ba1abc34085850ff11d3e3298a531672073c35786810b0a1b0c8249069236d11de97182b308ee283c26b853b0b2629dc0e78dc70c42436a23bc53b0e3e4b8c11392630ca6097423b8a030cde1abc34085850ca6481c8ea4477908e1c7c971866f044e498c156825d140a11dc59e822724c6194c34c874f0dbe1d5436d870909160ab412e831b051a220c4a58786940b194c35786810b0a483452b87f98db61b143fc8ffe908f28fc5cd4337839e48b2113c2ad04ba0c6c0a6822720c6417418a847100360cda3c3c349064629e418a42278636053482e8a05044e211a1f9c43918220fcc820471f8566097438f8787105228f426f8a08947b0acc38f878704ba20a451e84df16c128f612e8829147a073c91c4a3d89be298a3c3c71f05661e1c507c4d714351e1e38f82b325c61e1c5074a2589be296a507c4d717311e1e26b85930f0d280626b84df14011c7e9718a5d14724314329871e884f109c3564a0584ba0c6c934852e905333cc58d4827839e357a2bdc31514c241721cec66b0af50ace12e831b0d2a0e7432d82b30d661ab42f5839d05661e2634a825d0cb60c6c3598a250d590ace1ce8a3d140a193425a84b70f1219c415682f90566042c0ef8f4f039e209c5079270904f0e2c41488269087131c47e84c08f130e7451e8a050c9a12d44218a0f06ea196c329831b0d2a17ac35687890b2619e43eb87ad0aa2187455b48438716210c4134ab7a51a30a2502ca3d073a194c9718bad156e28149318bd8956f2eb451e839d16764b8c55b84bb06ea19e43eb87ad21da15646029264956f0e745d68a3d25c62e7c1ce810b04ba2adc58d8ba90cb61a5443b84910cde21fc25a89e906da314e6bf854a975b164c51e4ba9947a164c1ce8a3d16764b8c33c8b9f0fae1c9c78a8b0c973f19e43eb87ad21da2dfe1ba8ae096774b8c51e839d16762a4464f853b0b263f4c32d86950216124433784b523020dd47c58551201a43da59dca91147a479451e8671073a097455b8b1b0b260be42d88fc896370e2c23a907b092a14d43518435208214ba414c04f10512c3615d82bf054a487a55ec14d0a01281612e831b0926053482e802314092ade12e831b029a203c18a905d20c628742898a618036348a51eca3d073a2f3464f849101fa12d45498375249248d251ec25d06361a548da85eb0d5e0e74512cae1085a14d2502c80f19da14024f6c0af015a0d024f4c6951579274617f82ec93032c6c50844e588ba13923c1c2ad0f0520e600d82308f073f4c12e86b306360cb41ad826f0462426400a811102f10e763c1839d24c6207a3c1caaf04b9173e1bf8838873b1e0c1ce92dd0c720c6c34a85cf0bd61ab43c48b9b176248541bf8b828f13097435982ad0c9a0c6c0a68c950a021454289840902ea41ac00b80af012d173e12e8aaf24fa4b7415686390ca60c6c34a85cf1762122c90a86df06ea0df43a48755095603f40b98179026a13b460d850507ca1e243518435129711d45b147898d5a10c4299471f8d321cbc8fc45cfa4fa4b7450c8a7524522ada1cec25d06361a548da85eb04ba) (ReplayFast.packedGroup 6 0x39b67368ea2a2070404659508b8ca6440a80ec5e920390f262c283bf07913a868458ea09e5b083410a82131e59468e87082329d4f468c7534fdb8c823f6a7c2d15f1f094ab634585d50db94266010849f0a02426427d52638b36498a83dd07b071612548e443f587ea144c27d471586321c52951c5e9052a46dc41883f508714a861bf90eca1df1764877529598324a546d042458bc2091496d8556a5370fdc2e652958772361a949c0cf019a34920f7c1ab040a07ba6c6c91f0396233253fc6611b1a47da4ebc745074d251e4a38a7f038e275a926c5d9051e433291bd24d246e288a946c62b05714a2632c85aaa50319642d849d3838e274a93ec14d145549e60e592778bb215643da872f253a412a214c42901b611542404d7b8bc235ea93ac1ab04c607b2939c42b0735486e1f083e324e630562178c149713174c90d4917922e041c5c44c5f9722317c5da4b5189a649d25a2cb5118be2d1293ac4d9170d242e485810511bd49ce06d80d707c549c632c89c0a4df19b417845698cc615a2934d151042d1c063808724a4cb196c80e436f86de13cc2074d7b839e35ea656ccad18991fae00a87eaa4c7072c6bd512f8d1a1b0a873d0e70049433686685589e730ff43df4d59832235626fac499175122a679c88a91be93ce679c8209040a3d2279ccf39041e3da23d4c34704ca1ea2852c6930d59415e1b283ef225e0e0a01dc03b214927364f989cd039624aa7f7cbad06d201925bdc491193e12d40258b7a8a7b327c1bbc04b096907563309056800b08ec00680050e0a1b54370888703aa176429e83771d0127ae0b389ea9fcb059c0b08e60800711440014fe38186018a7c2c18101a61b9a7c1cf831ea23e6c1018f789f073e0c10882071ec53e0e79e820b1e5d3e0632a86dc9e0f164c90d4eab9d563e0c7f185671fdd3aae7558f810aba3e12755c5610abe3f92732c16102ce3992753cdd71c993a965e08e429d47394c0b18eaa9cc7058c7524dd782c63a9a5e0c1631d451ebe7258e431c9a11440d58363075e1eba4f5c1611cc527064f58bc11376161c4e04a898386071c5444d3d9a7a18624f5c5a10b2616344db49cb939629040e189ea9397072c0e389ca9783165c2c88bc08e43069c37287209bab498c6eb4dd19ba204cc0938f069ba349946ea4d539ba204cc6a9526582523842931c133024e3c2a930c31f02e949766bf822ea4ab116c8915253836e15c40fd52518ada193a923c39700420432922c36708920e8a921c0ad0176120291cc45524e548d60099234860f0aac18350998322055274bce972132370a91ac021072d252e0118021129548ce0908e46a453420429a5221807e077290fc3210bce46d27e8c0df07b61214887847d08aa10ea7e7cfd11f9d09de0db827703f106e60dc81ff01ea02e408f521d807a2dea595c03d022100263b083a3001200343b5491992322cac0ce88fa923306940cd8918a42f09d48d2902690370ed440d521586d24ab2229c453088e14a2908c4530be9466e1fe85009af7466c30e8d7aa337466c33a41df809a077a906c87702214826357876e8963040c25843718c9213f428083712559481e22d8406a40728642688a269427137450951ff8d22179408a51fb892e12d28e1c40309f5461e24e84c6a08341042604ce1885233828bac6af0d011cf639e84eca2e7159c2af8fbe9f57098c7d5513f8456087412e405180a2461a0dcc1b903f94046227913e846711241b383a0837f08cc11781bf0b9921a607888689fbf17248c74e97825a049c74b4ef788d617648084d53824e3bda45ac0cd00c51dd62ed8774915705343268314914b0c6c18a48898b92102243ec107211d2166153830690ab13748ba485187663f7a243c4870cce22d2243c66b1156222442891c30cde02dc05988711aa6327c28f80fd19d20dd442a82a510b221f424391de90b3476c452485590aa476c42c48899136222402c80570032004426e811118092226333889b00b2015c444917309a2301269ecd3d0ce947e602d80590c9618f417651f59bf6159c70b46c78d8e19ca8f9c66d0b052f9e0488be6a3cb174c96f51d58d6614ca876c5d321d9221e0638886a1ab179486a4031818a00c25ecc69517b13d6e1b78f5a859b194416650df8ace35cc86f81f08f5f159c3d78f0ea37b194c9104cc78caa331a6c8c6531b2146de14b8295017d462601e8068a2ff041c89d439580960e528bac101214d458e12f8295046d36960428da4a203010403550f7823638d2879c11b098d439e51f8a5ca1930b6c32750bd8c82131a85dc0870871429606b8096a13304b40908dd48aef15dc327506b863e05e2832c48b095d416e2828530a09313ec2808bed032202fa80ac66d0afd403620680649ff305e40ba80eb1a553f4e158815c969b2d3459e4f65804a05249414e9d829203ea74cc66f25713a2e2888c689b8b3a648ba8dc4909321242dd4ddd8d1e1a2c5824dc78d1a1a3c57c43cb8cd60f2a6b5c6a502f1357e0ae81749ab3065c18a4ced85fe0baa654c32514851e1e0a58786992b12648794c8f8d5a42ec0ba4c7584de08ba287c289043500d601a850e98e3063c0ae4c29867a05d40bc8bd901d6447c025806518230da40124c0597fa37340938e9c97fb04840968ddc97b3008c00f869302ba429405d8bad9a0e01925d4c36f080d)) (q (ReplayFast.packedGroup 6 0x450487286e70dde4274870813b01f639640a084551c9a39442b381fb001a3c3c91c8e45260e0a7a0fdc43f01620e8c3c58260828303c471f8071001e10fc0538e4300a60ca437786e7027603ec72c90e521c202c40728013003e393c0fd82370602050472a84571c9a39442b38367117e0e8c130cdb3075601a20fdce4f1cb210fc038800f00a61b9c09d90e521c216cc0fd84e71caa115c7268e510ace0d9c1d1846707dd07ee21f83f106ce393207dc43f01ca007c22f845d1c9a395472784e702820d9c07d418b814e390c02980f11c7e01c4079800f003e0c8c0c2818b046207ec21f845f08ba1b9c7268e551c9e04ec273836704c20fc20fdc18b01e20c8c07a80f3003e308c61081fb05cd0c2e04f820b041a39149868db283f707ec2e391d085cf180c0c542318032027c06080d3017e1164728418b81e238fc0538e430032027c72c82310182034c05f8e5108ae11547268e551c9e139c0c542618b6607ea0c5cd730dd2062a118ce5901e238fc0c280a71c86014c038800f263e43948708e4d0ace1c843f983a91c960eac006876b220201846d941fb846e450c11840a7a5fe029a07dc3f106024c42052cc211846028c72c84510ab601c4335864f0ada395c1df92f70d7d003e00780fb25f60ac40528c23184209b472c85c714b903ee0078261014f007c0fc40a5801e098400f81f9001e029472c826d25f50296130801f046e098400c800f0042004c00f8c23184249fc24e81fb014715d42bb400f84c2390c1358e59001e180472182691c92028c18880210032004c93f826b1cb2007c6118c210b8e029472a849d1c2612fc07d40a59c8609ac72c85c91c9e09a472480a3062238fc18080190a1a394405380a501ca149427381410a121bc2051ce4304c6391404f8261001e09a47248019017e09ac72c801f1846308411b8fa10b8e0a5c51a8338801f390c1318e4504d239241358e5904c2007c04f8c231842003c1a1833f046e0ac41a685c7155e0b9c9198e3c801f09ac72c845d1c9e39341b3845f1caa00642868e5104c639141348e49014e028c05080e50042004c180927f06220c2c71f84e702821bb437890e102760fc41f685b31c960f4472081ab001e00b46d98bdb26164c22286c26b1cb2027c22c8c2a889f082445a43d78a4a060c72684430a1a394a0f8c3db01c201b20f6c2752255064e06f806c813f39348088e43262e38f40c98e4904d205ec0c68e3f00e2027c72880d300a607c46d983b90886439487080bb017207b20f8c44f013e394422193171c7a063471f807102f64044721805301a6064c724826921ca438405d80b9075607b61d387f30ab6180c72c409fa022390c9898db32642395c0f88e4525ea394c04f81291c79027e0f88e45262636cc1eb93211cae40447218193013e3924720826903564c940f643d78e16457c99193211cae4c4c6d990111c860eac1eb8e4d1c9615841d241f1a642395c9898db32022390c0bd820b04c6034499183ab07ae3934725856106c600243f281f0a64b15847265323a626113c6d95321a62636cc1ed844f815a01b2163cd7f046d07c605390111c86158422781f11caa06540cb8e3d058e3922808d319262636cc97f9010a5f74bec724514fa62636ca808c0ad0172453a547c193151d1436808850d0dd31ba43af531f88a2393298ec24705354c6e13b92ff263338f498bc1291ca50d96220836507dd4c56385915f07494c0e9818e50a143428403153138266394a988c5b3046d4c3e0bf8e4ca61b015c06e80bea5f30ef472951a39c7e0c040aa4d0da14207c2615c263185639123fac7bb1a191db63088e5682ff4c2c069836700aa11040398057261a391492991a30eda43940bd8181030605fc0be8e491caa38f471f84410c1a39643fa86f50b660fc4271917925f24242986cbdb1a92034c2208e531036468c3bf525384c2098c1338e4324a63962985c3ad1c9601041d5806aa6130e8c2b08e56a60f0d34723530580ae30e2981c6111c894c060678062a5ff0b74723436f88b60dba97dc2d71c8d181e303860b1cad48e610582030412395c7208db30c1a181c7284b218ace1144870910d074600347874007884a48e2000c001000e2c82434c17b02fe05f471e8e3f01e213dc434815d25f30c6c0bc43bb8326047c0098e53076a0ef41dd8e511b661fc472b52f782fa1e0471f52f5840e027c72047218ace0d8c22883a886570cac1a381810e4115ae2b7856aa5d70c840428178a407480c71383b91fb9480e1d683b31c612e1e26b84dd170d29565668b33064a2bfa47ccb1d11f2041c52a4a139426480a973cd491dbd3b969738ee5082e3942973c41b0826393a972cc0324e6302a96dd2db1a894b8632c82ff1869044e0218112a4e7011c32d9272a5bf012c089527386d249ca96ec65905fe319296dc12f18c9343e687855f0ac2362a687cd0f0aba33e296ccc13025e2f8a796c65905fe2fea6fcc65905ee352a51eca3d1ea23de41028e1c947b28f410682071bd128f679782131bf521d643a8a3c9bef041408188e09bcb081c1068df6915322a46fc8f2d1bca22a46fc8f2d1bcd4b5e06f9188a5a72ae457b8325163d25064a0892d12e937e645482110426081c6fc4de584163792968c68f15d14b3e1dc83ad1c514ae606e806c9fef17547fb52b789224742751c1072089) (q (ReplayFast.packedGroup 6 0x32de359910a8107020c65b4e5583620772729c04920e133a6086810f009633a2728c04706d210ac1cb4213805a084c9804e4f831e348a712c27b0b9230ca2bac57524060ef41da83af1c4915d62ba8e4f078e0f047154e4f9fae0f3471145758aea3f62726c10b0212150a13ec3db07b2467a0ffc27d03fd392e33c87d70f5a1f643288cb3245e1fca656c37f099e32b2707ce0f0cf139266b381ba9c8f09742f491209c8b0a0c1a14e43905e131a720c5db251507de0fb912c9c7f066416448938d660c7c44985769a7f34fc33a4e3d891640d427680fd25e11aae32a86aa9c7719ac24884c09c7317a46314e2d8bba1b0a2bac5751fcd1c161c98399008e10e2370c1cf19ed1aee0e7890885532ec409c892483a72f2c2f78bcc81ff11642424005840606ac029823b006601bc38280050daa1b8435d80d5110e074c15485db01fe4112702d049080202fc59dc51d167537d632c86671bea193a700c5cd1be709ec3014def8a222f4c003852e9bcb131c07488429b6716449434c018e5e30026c1d20119ed35ce90088368ea7072c900888e8b730fa43a985b8991719546454d678922327c25a804b072e00841b683690982131c0ca909b023e1b8c032887e9a9317948904c498cc230ae32891569847072c2ec86550db61b0c825870920d2129c878888e8f97072c5ed47678932325a2b4c7cb0ece15a25edc6570db61a64384872f17b530862f081cf0f5a1c9c5edd28d0aa52d7e89d909521d92b664388ad89643195c89b40e38f1a038a589c5950b262d8a557c43d080d260e080810511d1152e303854b20ce445a35fc45b0d7d13d627a8983131d297602591bb0731294e1bf8a5a9307360c27a8379130513d627a8d82941f1acc87d49a7a0420f7247bc325161d21a60ba804302e51fce36186230aa11fc61bf91948fdf03bc8d947e58a2e13223e9c5e723891ebe2ef85d5178d1ea607581568f3f072c2cd922c8edb163c3cf476b8a2a2cea3b0c5e5234108d6011822f046a09ec468475f899e31223a6c03f00d51ca63948f931ec2081471d47299bca38241098f3a840f1ca4103874d0a4a37ba3a6cf37041a37ca103c213040e38142928e008e531ca47af85251eb11ca6394874d040a14947c8474d8a4a38e2394d15b1f111c86515832d01e2362417846f186fe3c72376c39109711ba6311900e8dcf26b40e592ef0571085e14582168dcb176493146d980c2387230ac74d0c291afe1b4840e8d57040c64546078042005c08645c788ea10f22bec2ad1fa515de359831f06b115d690183c51c5915ce2f484808a1b038481845098e52497a281c1cb13690d0616d834f0681139e86a8389091f08b401243f18bca17a412e409381b6024a1f6c31b0d2a0f5e32d86ac87a317a450743bb890e2d7a0f6c0d103d90ea60b387a886870c7c1ad433f81a61b62185c31b06150ce606c82491acd0c2e0468f6485cf0fdc130c5e517e108c62158d8483f702bc0fc41f1805e0f1498041af835e3442004c009229d07be24084850bd241320dbc3b9260105062f789c6814f07bc04fc02d214100260db855b03f600240a08e44801307ec0538e5900ae027c11880090ed906de0048e5703e239340048e57036e390c2b080a71cb2015c04f81411c8a1844118ce5108b21aaa0a0ce4d014e39640048e5700ae027c00782750282394405f8e4f01a6110c1db845f06ce39541d1852521c21dfc2368d49008240e20dbc0a71cb206dc52941fb8012395c0f8c0dd01be4c0a053c0091cae029c72890811ca607c472181fb1c82081c3d741fb814e394406f86071c8a09bc98e41f19b1217b4004931b0af907b613390e4814f0024053418b835e4882004d319001239440bfc3db0325002600481831caa39340bf88691c9d002604f80091c8a03740f6818b1caa116c98241eda61e393a0c5c0091c8a2f6c1eb8e4a8283117413a930c801339340048e4b027701043f7400986c60eb4221925301a6394c2938e4700aa002404f811f21360b0472483a1068e1d7c87086e522da43940d38bf900e2057c8d140fb88860eb43e940a78c12395a052c0e115321bfc2f4829a801f03840f6400980124c62006c5c923190026004800d04f63962006c009001a09bc722400d9c9a003472180d1014e36cc00f80f301ea03ec72380f11c7e03cc07a800f003e0b7405281fc81f7308c61082151cae391c16e81fd0ae64942053c009015e23da006d239263e0344009800d1b66182c3068e570fe23942006c00d00a603c471f8071001e439472692f916410036078817d1c7d002672680091cb203ec00c809f001a02fc06080a71c8603c471f8071001e159c228817d0ec24572004c00d0c0604ec2e48e4f0ab60024726413b801a1802004c0fb0032027c00680bf0182062c72480a71c8603c471f800f089205f4038848f00120b041dd40fb8032027c00680bf031639240538e4301f6396491c8e451c8e0b641a689ec81f7029c721800d0616395c07a80f3184630842b58602801b00340c58e49014e390c07880f501a608c47288e5908ae115428180fb0276032c6d9413b9c7e034c72884551c9e115c72a84e71cb20344722813b03e215f209dce431c9a159c4d340fba47239145898e46801b062c724800d1c8e0b6497b400d887e02c40c58e49014e390c02980f11c7e01c400780130652) (ReplayFast.packedGroup 6 0x40fa6ddc415083d251e91b894682cf059c7504d9582c60584004416782ce058472f498782ce3a1238dc71b047d23ae475897f1f4a165c4c34d3380de01cc73444f389e6116c5d44ca98cde131c71a86450c9a3102613c363184d310674c90e6984f015422890e298471a4c3278c158942127c012497b8bd2171a49dc93b051a25ea5c4ca99017a2b725c2c4ef1c012cf63478b068057018c014802b0011222632b81071019117622e8888965f0ee47d54b25815a02ec2424b1da5fa253c58ac1c703962782588c49909892c2e3b685a91f912c267e691731ef12be65cd84d117792bae19d927f19e12b9651f90c8946328c42c38a2c95bb03842424ad9857e454410d4ac386fe479c37842db8d660d7c16d8342952b02442f491c88bc72a545ba85e314592a562f085df1421296e2cb87ca949b14e43a94a4598821ed24c1d01320691cf639e92c114d92466346868f14891d2e32985d91bfd1cf626d84d114b51cce3298b888b3f165477b454d84de2a62276c6610a5510662348618869319446e443078c4245a2167c4cf20690b368408fd0855728fc012854910fd0946190825112310aa62e8928484a340841908419149a2a54276825101fa327c154909101fa327c16783250556260c08387330e961f5c16689a0859f0c9435288e114fa29dc82d873c855303f464f890a84a32a5420c84ed064a0aac52690210642094454982bb0e4a43f4154830684a32a5420c84ed20420c641288dc706421944167854d064a238453e8139060e1cfc39b86990e960d222a6c661064a19d43eb8737060e238409c8a7c859f0c9409482ce89db2a5481083191b8e29345618b070cc213b452582a50a5641142a6859f15d1153643888e889db106454a83190642293418e84ed15862c1c8108b970a9a043c56c46bd8a2e14c22a6c6611b8e32a49698af911da0a94245908f0a563a8c39286bd0a9a295256cca4d06322b0c18e84ed06760bdc7694ac386320c8407e8c9f0ced2a5620c84ed06422a521a4c60f06912a560cd88e693070aac393873705760c1c07e8139193e260a526c4ed063a34ca441c519110528d6099812f025236ea4c1cb85020e29f24b6c5db209113b620c8251064213b4489819b121a135c49249139f26327c08680e90fc123be2ed8a6a8fc319bc44244ed86421f8418c902106421a9412885310a320564276841911de066c47048ef821e48242c2868f11de066c4668c23123d23be5c2890d0272244a276d02106320c8412884ed1b8e48243f08585149625ac57b8c2315fd23ae2c98fa491d317642ed8aea8f2316ac45444ed86421aa434f84ed1f26327c08690f7146913b6128841906320c840cd88e909ae23aa20cc69f063a0c6420c88ef13062934352832120421f8464f80fd12da2b9459e82bb0e4a1e4447d8b25027214c428284ed0c3e14aa526c2a3054a0a9c54a496d930623bc20c8319063a1a7c4b68a4d05460a9454ac87f1529293618e83190642408420c87e1047225b481b8c9f01fa23bc6e3904515ba16642ef8ad915ad25b618e832108321f844b68b3c946b28d4086496d8832327c07e831d0632408447782a71b8e41144b68871149a166c2ef896e949b176c58a496d92da166c2d28b0a92db25b44ba49839306152420c863d23022b841b68c9f1f2600940748e349307260c20c83210a96327a4c1c41915c214dc477831d06320c8481087e106ea327c11c85411b8e03f44c18add165e0a9c2e890449307195c07e85d90db61a64384872f0aa2164c61348ef863a295a3f0c49120211bde2ec87ca8833106487844ef8bf22fc220cc25120420c8418c831d0a0a14640ac8b25021e371c35287e115b629344778139054e04044898b1d09be0aec8228b090e4a1cb485887910dee2c44277841902d1244e08086a5241204cc29a817f1b791f8647d848b1bee2b9452b8139158644ea39ec13909161cf418346779306292a128c3210d4a09447c98c9f15c2043407480eb0cee3bc429a9081024e378a33bc251064219dc18e86a515c214d460a8c9f1f26043407484912022221433782f91b29094687885190cee0c64810832102b2043c1288e6c8cef0c84470902106420c6448988ed054e3ccc4868f93193e03f408682bb01d21cbc3f088850cba199c33b8924898712442614f339bee3ccc81a50f18d4a14c2872d0910206040453b5091a1222382485c90b0206040453a4ca99952292a86fc925177a067c59e50dba4c625aa850c325060d42663479098a13b06745425099854e4ac2848c10512193d8615381cb1ec141c632a86571285263e2ec898e9fc73f8c545504b8ba62e02824c5d916ed408619086a5197a246618e8918a023199c5bd84c69fcf121c8c04fe3972647bc48f4fdf8bba4aca7ecc5df2425391e6a48e468e430ac439043b7876e4b3a7ebc65b256d3f4e1fc9098847f175c11f4da5863e3692614c6951851228e22488a286cb104c1b24213879e084a3e9c6910fa5077e348921e836b06d40ef402980523f8a670c45519c13e8622e8fde9f27124429e418d831a424260ac0db18293d5e1d68f569ecb0c6c7b24f91863a458a7b0c5d321b53d7e32b929e9eb3174c8ca4f3b8caa477279bc26b21bd30a634f8c289e1f1a9465e4e598bae4b5272bc5df2591090e2f08242914303344504c958d2632522a2c2af0a89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d84968822511fe282403b8c470136434402184b885431a345a7805925a248fc7fd42458d1a2d3c288824482d32c4c3468b4f00b2124c34b8623197212d407e837502d21bcc2a842458d1a2d3c02c8493247e13ea02cc68d169e12645a5824516b2016417492d10d162d84150868d169e0ff41a78225141223fc19e86890c4e1a5c31183130a822d742c38a63020e073c84b82bc8627466c32c876104560c4c22f86650c050d3e18d88ab15790cf65a5868d169e4b44312861b16c627a458986c7067a298a174c68b16c21a343b38b4e848b1a345a7851100221a345a7868b16c24b445ac824507fa179464b84ff093e054411588310e0a1e92122cb4b0d162d843468b4f25a2188c5a1837f06ba1abc1a782e9062e0c6447f8b0f1412298c1468077039e09121aecb430c36188c5b18b131aaa1bc2150c68b16c21a345a792d10776124c15083038622466a150c68d169e0eec249830316aa1a2c5b092d1168611a491f8cb9096a3fec28080fd06ea23fc09a82a106b90b0e22f82c287770c0c3458b610d1a2d3c968805907fa0c443db435d844a282202ccb5916962d545a1847d07260162181c68d169e144418186af0a610d3e5a592d10d1a2d3c357868b16c20ba447f86590d1246d43e385e716862d641c98a0906fe01dc61d8fa90a650c0e5b18303069e13745aa434f869e1a342888b4e869f1a345a792d1069e478c5a5880f19d232e21a7c30309ae2d8a19ec0fd020e45bc47f430396c61a5c53183030d1a2d3c9688697196603f48b74303a20623fa02cc46900b10bce5a485cf16ad0bb60088c1523860092174c7bf0b86333216dc011072e466c0a9848e84af193c0ebc01106b90496147861480b30dfc6b740578bce1ab2027c68d09d5006e16b827680330e2425a40119042013c43c81d7024a0044701801b0032460c08883bb10660bcc8ac805900ae24cc409884b113e04140e5882483af049400d83bb1c0620cc17981e710b50496008801b0032460c088805900ae3a540928bfc816f0a9407e852a8037006c41040b59f7a3dd42b38fca81671acc18f835e815716c451e4095820a3a6a00ec5d5209d006e00d801d1fcd016e1018bf28037006c00e889b00b60674401405b9032016c0ce87fe80b706748f587fa80370064008801b02220bec42b401b9c060c7c0088019022200749628487003602ac0ee8e03063e05e402d805900ae02cc05a80951d2e04840968dd2816b380c19e805b00b20964356863922720bb2059ce0300b60164059835506a20ba2059ce030d4602dc059805b00b2015c7348deb069e0bc4326864b055a3464652919909c616042d98e010ab635e421083028157380c18f8011003204449628487016a02ac02d805900360a6c0eb8dfd012a095c178864d098d095e09a8e0306460cb441f88610eed025602d80571d1e02546e082031b850256102820f1d7900764058095003a095c07e801b0022075c05a80ab053620d212bc01b0022075c05a80ab0536380c00c8257063e0b6c8c081111bfa21847474257803600440eb80190fee04343fd81c31d1d00764058e0304ae0cf402d8059003a413431c863121460bc41a6805b00b2015c74b8801191208245f44801824e04845f1401d849600742f480b70bce102470186b31016456418e80950166016c02b8019115216ac4008343065a46bc9628bd302b920d602b80591ba2354c60282030249200602d8057115216ac40188010ff6072c44b91af1031095e4058e030d660cf402d80570022006c1768835063a1ab412b8e98906b02d4055805b00ae004400d829b03ae25e2176c05b00b218e431882ec84af47e405b80b500b6015c2f382570c0228f48f985aa9017016402b87db85f6375204ac80b012a0bea0aac4d702062b0a04ac7db10164564008801902be043402c805702aa0254412ce93024e36fa0aac15f193e206204ac0111c0600640af810d067a02ac02d805702aa02542f4904d17c6081462e41559c0600640af80b300b6016402b8835104a0554156832d049649bc3c84825802200640af810d0012016c02b8824906b380c18e833d00b60164826825f0c7218c489c48259d4a08148cb480b82be015c02c8019002204346e247db8fb6057c40580b501560a6c02c80570032004441d884d1069202e05a80ab05362094405805900ae0064008883585163bcc6f3810d02463a3a412c8250dca20d2747c05b00ae3ab46df82091d5d37f605a80ab0536016402b8dfd1d2d383675e8dc3040a3aba6fec28b104937ae02d80571d1e37f470682031bd53a5602d81251d8d1bce3b186f29c0745647d2882100ae3a546f88e0322ce384274ace95104208248b38ef89d2b3a547d2c05900ae006c7d28c5914693e968b3882100b6016402b8f339ba204cc0948dd39aa6080c6e94ef99042016c77c812b1e8e08147b34ef980b6016477982051df13bde85a86c9089d3bc627184069c07016c02b820f0406380a769c7ad0e4e4a3444744ed854a13b2750c321012217a412f4e6b8bb2161c7354cad8bbe32b2735c5391cd53a660ee89789cd3016c02b89789cbf415c60d4e2f841e380a6fbc5390b0e15426f1c04b25692146329906c8627193c189925c876f0edc71988511fd137260e98fd4911b173413d925c876f22341db8e2e95cf11ac2348ae69b7b3cec15d86270c5a) (ReplayFast.packedGroup 6 0x3ef41a98e1a9c0b3dbc1dc8f72845f09ec11746c18d82347c1ad4e039c0646446f882091e8d380e7b38e2f1e693716025839899f710f420543b7848e4a92140c281224d061e0c383b699e746a470e4825904a33ca14ec29d1c320ed470b429d877a0a72679ce1d1f8e0ee47df49ab93260fa44d54bcf977a06744924b3f83a62cfa5a3c70d04350d7e1af835919f609cc5e745698ad23902567c491193e199c6f24ac38b0e14e45614ac99bde2b82154c49305520da428047f79a12150c3fb4ab59d4209bc1634aab9e2a0d22551d20f15611fce33a87d70fb21eb43f948f78c5212ba1b8c14d06e10ba681a84a901fa0ba244fc8f715c11556152889e82c3058485042a989262d1c7d140b78552155405b84df09ae2a8c55a887115c231045558375159e476c56440b78552135c2aa8b990aaa198456b8491096e02dc5484a9d8ba62a722aac5550552135c55c82a909be155456b8aa515c20dd4328887118824a4433a92230fae4ab45534b8f85960f7254ec68b185526e634585d31891155656b868b0ba23122210cb7f24450aa61548421152215548b88ab48aab0aa42108ad712be19e43eb87ad1592072c87a8e5d0c5603f42aa83750975108621082a915ae198433987d70e4e3714548442188422b5c33086730fae1c9c1548a91218e26e4679925f133926e656b86610ce61f5c39382a9153a2a42210c2a908422a424d4c5d91371108656b86610ce61f5c39382a9084237f45e3442195ae198433987d70e4e108415490c7171e377c3ec8651137244bc4d484931c952e3e5c7899d1bfb072c8fb4df78ca217449554deba16e097a154cad70d160aa26e9d10f0f1a05e24e7d19f0e060f42496c92d1282071c4e74dd1820a42a26e2d093124533ce8638a16967f17ec7e54b2788d62daa479c8f30336471c593482799e641ea374c6530dd1206e3208b3e867b133c19e44b38d261f1a050c31d104d027630d80a08003027400040d381a6206a077c4b301dd370e2ec8df69a6701c46994d798cae37fa3f9c6530fe51efe34a87be9adf00847ad48038cce39223f8c5df0fe11ba62e98f068b731264401433f8baa16e2050c6970dd1000605080008307060c19f40a7840a029a195c0d10655000e13580029aab195c902481b8886206a48ac68f20bd23ce47981a51229348e7dc8fbf075a3f1a68cc017011e012c8e44ccd80960e6a35fc0650d7e132a65ed06b01d64982174c37505d132e63598cbc99671d149224cad871610f2654c6610cbe2b1a644c151191213fc3268d58991305442804c5d9fca3a92626c68f0d1625a2623c4d7172531063358c3b8922379464f449b8042126c4214c39958a133c55c4c23863e2a3c1ad482f905e1322580c68f0d162c02530c107202d15de64f860716350f5e2f483d687930bec2bb43c38a3214c20c3c3c9030e388c1e18e2a904b298470c83bf1f75053e412814f0a01305633082a5020a135c85345f38be62b322bec57d05e130460448438808b0114024817896c312745b04bfd8d664062077c0ef11612ee634589c68fdb09c45dc434b86961fb25f4c491110502a6054806497c31a3c57b4b618cde43ca5aec3870de52b963478ae49677126459d447f88fe03840d64b578cb61a4c249864e815302a48594b558a7a00925a7c65b090e1fda5a4d17d145d2cfe32682e309952c6e7c9839715c12b5e2c98ad69627123c29a4b0f8d1e46f2155c69105550ffe1c2843487eb144c27d83f523aa0ffc20091e095fb04240124aeb9a8e475a574c68b178d2b963458afc866b0cd405f4ad78b4226f23fdc49b0ff52a7691d8c9e9503122c594913a947f0bec3ff4a0988061732501c321012205d204ac4d70129226e44d8b6291ff2d6453185d924c6262247bcc9b1bdd22ae3598342913f041c295489b80b22d64552889b0bb231223ffc7ff073d226e5898b588bf317dc2fc80be864b0c9454e832511ee2b5a192cae9064a2a9244bc6531d01224e540907490f3196c80c486186ea216e07e84ba90af1eac38391e4909b14dc7f0484b8bb6176459f443388662b8241fc15d24c120ee4a583968e271e040b9401180221c4a41ac011195120c60088c22904b004460a482180223102155c011055520660088e5290270044572480f80222baa405c0111c99200e0088e049003004472747ff8022224a3f7c0110fdd150e00885428ff700445f0430b80220c2a3fac0110fe9003e008800e8ff3004495147f780222c6a3dfc0111c251dde00891fa8e3700448db470580223d92381c011182111e600884788de7004450146ed802220c2363c011147d1a2600887f888df0044237461f802249fa30ac0112505173e00891ca8a6700447c544eb802230e2273c0111a45056e008815a892f004438140bf802202fa247c011200500960088024890f004424b4421a11e03f468143bb9c72352411343918b2e1bda1aed2430a650d3e2f491c4867b0dfc656861d0c3e42ac78e43139fb23132122c4d704890ba6190809117ce05dc1f2926685b70c7c8ff42a19dd61c6c3da42459fb241ba0b4c5d9185501de1c4839105b501663468b4f00b2124c3458b6125a21a245ac807707fa325c8cd8ffb026a054c11288ff013601d40b4831303ae010c376409b8022139c1c890d480ef2d0c1228b5508fa11a41508b430d1a2d3c02c84930d16)) (q (ReplayFast.packedGroup 6 0x21e62d0896690c3207c54544af86fe12ba40fc81f0bb2197632e8a6a8a9f041c15f854f23b1213e56b884f15ae177c9318878903f21842ef926315ae207a43cc7f306fe2682430cad70bbe213c5bf87f290b31fcc4308348909f177c707481f8fe60d241ba837f01fa12ec4d047f38ca21fcc30e861b1d011fc66bd8a288f5f135c51243498692186c313852a8f3f12dc29e924709691e463c08c68829f004c0a744538412114a00cc49500311bae348888c8dd31a3c428445388862cba210c1ff0b56108483f8f82884316ac80c441995464a121f6c1cb14fd0c8e15282a712a1055656b832308320554210899517720fb44da44218842498c3d7904a88432ddc5748bb707db1ebc22943238832055458a84210dd61ba41f68ddd0f3e26544b585df0ca21b0c34c90690e7e0c8a374c42108321e7c4ca89a1138e0dfc37446eb884210640aa87910dd51e7e0aa86e508411e462ec926317722aaa375c421083205543758995119a26844e3810725421fc460087b48dd71e444818b691702041c29d85d30f3d108620c815516ee2ba43d78aab181a055220cc6eb084205542ec841924c626d426e8fd48f23177c93146eb8842055458a8f5f0832176486d865d0d1e498c4d0837f103e04bc79d465da4c62652322d26312c623342aa89a088a71374942442182aa25b420c8aff0d1e0a9c942812f208910661128b1486471acc18e913b01fa41ac0b9813510b20c8c455825924ca191425b43ed8ce20fb451f433d8bbe4892177c4d71fd90a466ef8c2a8333305c6d54155962a0c743388a8b129e214c535884f0b36177c0aa8a85067a29dc26e86790fae1f743ef87ad0d8a1d6420c82ef1c820a0c14282910332114c8a086eb08422a445bf90ec884316cc2f3921104be156c165879082ab0554545894f0b3629ac58a86b310f22a4481f824514ee108432e83c30ffe359c7b29011066622aa210c59b08410fb635983ed04970cb4125503f929e166c5ad903f244640de1bf8a7690f31acc0aa8a8b14d6177c4a7859b162a1a442f388791c1f29dc1bf84d71c1d0556470909d14d62384545894f0b362c5481b8a9102aa29dc5bf8732a07f253c2cd8b5b084140de4708a6b1516055453b8f5f8cb611da3c8cd890f212c567af8b1514162b5c6bd926312793c7604e8f1d18552c567af8ad7129e2c5404e8a0b0ca2411c04e85530c3a41627afca0b151626f451781c31ebe282c5178a8b137a2b5c53d8463051634f430c8621206e1f22623cad7181b2e4c6238c0c9ebf2edc26e8f5ea06f1c9c93550358cea35ec5ad4b4b86fe0dec5a55021927a26f46bd894e9f0b3e141d0501983fe28f26a6cd4d2509404e6718d0b040a30624dfca91039626fa808c48f14f515f60c6857ca00701941a6813c981b04146064ffb8ff61934265483f997a20fa2dcc21f0b710d7e17d835e9feb1ad49324fed820e30368748c0d0ce5155633085549e770d2479d924e9653041c594887c9fd3176c20c4fe781ba097a52fc467251e297a7f2cf4f1c36083c7cc4fd5a50a3f46347896a9f9b2d6c6154fcb8d162e027dec191017d3eee337864f098e0b640324a09810a022c2fc8a089f57137c26b8b4a9ecf1acc852415582aa135c30e831284af1a4412b49fd841a3d9a49dc9fd12753ea64d984d1133d26a62e889a8944717747728a230bb2133c50a4ee3807a3b8a7d2cee30f193e8e1ec843c8497092c45549fd851e27f27c5c3f7017d215e42b8eea9747410c5d14b6b8bb62daa4fec28b13f9263e2ed898e9f1317742ec89349ecb0a545894f5b8c92173279bcbd726193b8e77190389ccb182c11f4a238bb2288a1e9c37d07a52f16376843896e717445e24b6796e61b0a593c467164d0bce5b382f28f8b194c3e24e639cca398c00441b7805a06da79ac235004928260eb8a0900493c7630e8ebc9e23117c70049f38bb217744f94a238bba288a786c3fd217616e25d8c68d17613c1e88983fd1c013be61bf919d0de13bce2fc85cc9dcb17742ec8a2c9c9b010c0494dcf9c9a373a771c47b0a693b7e1ea85349b93473c21d4d4f9f9204a47864cc78a220bb262fc3850bca0fec23a84349547312455144a58db6331c6ce870909492d4605780b10c0520c600b8023223220c4348840a968b2d145a88c5e9723353c5cc4b6f8b521db46e44b6796ce2dbc5c84b758b260cf2117c5e5045e17325b7c37906fa2dd25b3c37b06fa2d9a2b0cb6f0ac13b762ed85d916e93b6e35786468f8f1a443e34ebd8ca6474a757c7810fa20c52752c5ef17852fb62008bec9d3f1a3c57f4a0b8bba176c2ec8a0a9d374a4433a42c784be179c1634e999fea3e247f68f371fd13a5e2d888eb1d2d33ee349869d0d2201947f78cfa9cd316c47344e9793d23f223afc6610ebd3a562fd89851f993a3e33585430b0539a6475844a9abf10bc5928d5e9cbb14d429880e108ae1202729c843004241021a9c3531b6926ae4d589c49c9f19ac6f24e4d825a049c74f4e4b8d2215043fdc3cb0ff60092724d1231c0138be76d8edf07663b8a715d1771b9538a677292e71db9388e34885411fad38166df82031b81317650084d514312d4e0108398968338a40938f108ac32d042348b5286a7059c1028c5c853b0a741a9455f9c0a37ea2aec55d0abe15847e0455d9ede15747bd4e139f8e3ee420d8e8486a7) (ReplayFast.packedGroup 6 0x35321afc87106bd10a61af88710793137c47f435f8bb2025433884d90cf21f5c17c86531a8e1b72161c31b0c26192416142ed8f0e0bb20b4c4d7253102562c9809481ff1b0c9258ebc813717941fb845908690256076831f0ce2155404a865b01fe02442f4809b1ebe41343af8829185205a204dc55501da025407f809b0fae1eb418f8d030ebe03f4084835f06ea0e24876802504461c9c54891ad039644ec110896886bf03b404a855501fe340c084831f0ebe026c3eb8be706be0fec111802486bf467c5f3845507ca340c07e809124c21ef41af81450e363a840e08c1f235a2a421afd19f17ce11544388add090a3a8405790ae856710b42178c2917f905a65fe83c91cd103fe33880ff0d660254076865b0aaa0eec32240ff81da0c7c2aa80950ebe19c4438849102d223fc159807701fe0e2430f825b06ba0cc41af842909910d7e31e81d70ce63a7207fc5e510e212ec1e4810903ae1c5407f8e230c3e0fec95f40ff86be2d4407f42b38aaa025432d80ed063e05a404d87d70f5a21c447f85e5092219c415983751fc214dc3e3866b1c461bac8a583fd08561c4c93081910f0213123e3c31f10e216a43ed87c702f205cc88787811b9d1f1e18f875f02121f1a3edc5e51e0d1f1e18f8d5f03b601a4056815d20f10ace2aa809501da0c7c0b488710ebe12ec08481d705661e940a1435f8b52061a159cb2506be05ac159435f863e05d483c835e87930f2403441698aaa1f1c04d83750fae1eb48768a251521050e0a1866102d11f1e57080948ebf042c81d47138bca0c7c0ae817520f2394477941699b8e05a2339c65b0212042c116830d090e095a210c0eb11610d763e88712813719e433a866101350c0e0a68302869713bc40c4303a37622c48e442799d4206c462c409581da155404a86711a06024493080eb0f022cac3ed4095869609e4076825d1bba02542e98302812b03b412e8a9124ae35ec50b809513e90c0e0a1835d0ebe0c0a1e4c0df20ed0d2e1e481d90aaa179434880ed0ce219cc31a85410a920d2c197842120411c56468822d004919ce1e4867104f215542f280ed063e0bec26c8e970ce63f242d58677010e41e404181790292044233bc5f908e119ce88883310359152618f85490a8e0c2c3828673009605e2339c5490a8e179418585cb0875184e1fe8abc89b319c45098d7b09ae137453644718bca173489f8f8a8853179428f912925350b0e34883fd0ec23ce40a68c8905850f2613c8671079213645099035161e1f5a1e4c6530cf21f5c1e48d7b0bb237fc4fb43c98cf21f5c5258b0f13c10d7e2f28ce1045e173411484590bf2180a159d0d502b909e607686b30aaa19c415980910bd249841af839f032209e488483f30e2a0a543764279812249840c885e90ff213dc455827917890d7e04886b324c232f480f822506be0644238815d0ff222aa1afcc9718e20f22159c555056629ec23a88ff09a60c0e53b8d7b14350ace076835f0cf21f5c3938c2106060acc4fb92fd0d6d0c0e1af86790fae30843c9878501da1acc2aa831f0ce2179480d86450852141418183c888531acc18f87c723aa11d42d882fb1a950d7e07686b3063e19c421482b306bd10a65ad86730fba1b143eb87930f0a176407686b30aaa0c7c33885e50852406c28286450c260f22322c6b3063e0d7a181c303143638f45104613860629dc71e8a7c88e3065c883442981da1acc2aa85e520c20c7c8ea8cb708c611d42388d3d0c260a0c2f688ab0b9a200421481748aab0554076831f008a3952277c0231bd9136626e84d715e10d763f88a8485df1244570853d070e096e1168704837b096c7fc4161a2c2236c0b9415383220d720a1c9031485026e5628c3909b221c455240778926196c18b85e510e2325c8cd8f6700ee054c81880db013503b62c98143016e0d240768161037a35ec1128a370aa906f63308a57037a08944f041bd8cea1f7436287d70f5a17947ef82ef1ffe17b41fe84630ec2191421a416181da02dc5218d7b044a27c2076c14309de03b433084ed0cea1f5c39b81bd109a058451b8676909b198433a87d70e4e21f44b18a3715b506f60a186610cea1f5c39b88fb1ffa23b2076c4ef016e21343eb91df0cea239c568861b0c4217647518ab91c46327c0de80ed056d21363a58a9a8c8b0dd442644ef82862d6c33a87d70e6e13bc5ad86750fae1d2c51d44ef94ae3ff452542ef8cea0bbc3eb4077892601dc3d242ef9af646f43468a7c8287164c0a1414f8bca089444683fd1fa613bc1308223004a053c2fc846f1821050e17781430ba61a2c7e685d310b10bbe322814305de239c29d86610ba6363480742ef93720bba322c14316b62a720a1c34911aa17a4322865b12ce2a44491925715a60a940a18a0f10a9050e32d8ad3054a495c582814310ab21545dd4143863a41347b3814302722eba4b3c8d50c8a28dc4b34645945217643224a2991aa2a444b3c22512cd235646a8a29146f176442c4a2991aa2a441a4865313c240d42ee87d70dba1fcc346837514fa43543d28e4d195528966bd8a3691ab23544f085e124823c7246acd7b0aab27c450d855511a9259e5ad8a4b12c71a3c0b442ef85de2ae2481cd7b13e12236047838d21a921863eb87cf8ca61f3a40fc68d13590d261a4881f16ed0d2640f88610bb62b5c1a48101123d))) (q (q (ReplayFast.packedGroup 6 0x21fc087446194560ab434885410cda078c350864f02a21184238d179105d118651582ad0d22150435080830d462fc41168317028a17e40bc80811041078e2a0866d03c6161423090fb0b7e15e2230d073044a078c2c28cff042e076418b832d1456150432d8ccf08c203ac595901517de0b740938c8488c3196c62d890b0686098619c8178842f492423041e3862e0cb4515822509ca020c0a885410cda08b415690730d22078c8bc81570f52400417880130042193c5a786a712162fc42b88c7c83c70cb4112822b03c622ac14d80e10a69078e18b832d044a1394041854103c6179413086770686021c007843883c741cc0a88541055a0894348887f0739020e1158225065a0c5c041829b06b60f940a885410cda28ac09a82ad044a0cb483986910d421acc327848908e245e431f81e3098a2b5c27c87d70fba1e4c38784f1144226b410b8a7c89f319e47eb8a00898b15043488fd7121613142db84f909e113165cb8a83144e2e844d981c30bba0a2c26245b7833a244227cc79520d2067446f88d323fa232a238ca2b055a1a442a0866d0d6608ac11280831f420544839814508e202fc892887f0b0a07643598155073b2ec42f18b970b6e3ea4509839d09f116de5d885e3172e27241ce84f9145a28645088e57143d13e6145900a873b1184544924913bd020e7d085c302a21504336822d055a0894515832d062e41cc34880ad016213e435086b30c9e44645d490010616096c04181790ebe012c4f48045087a16c41ce88eb0fda3a447ae8fad163a48c227cca2b065a0c5c35686370cb613e48bc908c89f302c418b814906860ce40708179237622c455741518a8219b41568225145641cc348927d16ae05441fe84f90c9e07641a4890b021e16d662d8497963a11820a8c4991456054433682ad0a822d5c93e822b044a0cb418b90730d2213ec32786a70d420764087835b0672125c21c83491216316c6398c770012118420a898089cb44441ad446193762a24516432582aa26aa140c01714520a04348869500460c948678064864b005c01080230e0616dc2da83af0be10a0600b8a290d3e1a6c34a80230502347c23086c106490a0634f86930d361a4434a898505021ae437a846100ca1394192827506b52616321863b0d2218142c1898494531a5488780690162037c8438cfa944b065c273452d8bba4aea213c69317a6144478784270a5927e672e88aa8a9f1e14393854f1f0125d62c8828b03ce49a492f48498bae212489d4923924625d414589f8942f2b847d54a0785ea19a417f4a0182d22be24fbc263040607aa4a3c6d721c203ec2ad85aa92831a8c21e492d92b640f44d246038c0605e23cbc947034a24b44a08a4f038627e23b1c4c70992126482847178d620d0a309c8cf033a251a304ca15241629ba262c68d201510762ec8b6685870b0c18d86930bca0ff43098f39191218dc324902509890cfe29d85d1200e0cfc3ca87970ec61c5c7f08609083925860e3896093eb0cec032480d8cae20324f8c47519591c066d98701211d1e9e65c81688883110420987a693bb28d460249d382523c0c7828e5b07023c024dccf331c0525c605e91a492d32d645a58b4292cf05fc4ea496380262d4a203d119080d24d61658178908f19a476d4603908e2caa175c4590c05062e81c818b21060baa491c28f051a24d222dc45b0a3d240e19085e90122323a47dcd951b3e3aa2476c693069d239e08790e51ddd236e0d28a4e91ab2f6496248598caa195c5374855938216ac7a4484d820e267a41bca19020e234a1ebce6907ad20a60e589d2903336743148896894b194c25247f19522072c3f848018bca3c323fccdc908f91fc654881cf12711f6e4f482f3072615843e3c47d1fb91ebe7178e2a8eef11f4773471fa3da20da38ad11908190d76361835c8e27042c6f184b88d87042c1c784b886e70fec1b9467386fa1912252c4a50c46189485585568c8b11ac38f45c797060dfc5cd40ff839e03fa0dfc3f7037d03fe32980fe809f11d42f2843507ca281c02745558cda327c085880b0afe07d41ae454d84460bb21c6c0df0879015e3488056811f023c1c6897a89b3193429e4485a5962a421e4c32d22690d765ae877685f30e646e2903a8287025405b80ed028609e617c8d030a9a09e217cc4290bca121411181dc8287050c43883c88287025414c835d05f219c417e814308ea23fc2d88a010b26134c4b88f9a890b023466141438b260be41ae85350d4a1a8429780ed016e1794242838b18be1a440a185190a8219ac26284d908562e3a210c0910642340c210817487930f241ae448591fe28043d785991af50e2e0468cb482870be428c8517012a02dc64d80ed090a050a1aec2f9012a02dc2f280ed0ce20d74190809108520bf42aa85c707163fe22aac6710b62164c7e4435d8ce2025417e829905f202dc2f280ed0b263f242d884750a6a1a941ae82cb1f450d760ec8f4f1c363f944a0812713ba0d7478544858c3e12140a48cf089b3171c0bc838d241913162f284390b9a021c00844858e2a1f8c12d44559e22173217cc59305f10d7e1fd802485f3025405b85e50d2203b433882f906be11547fa8e9688ab10a4048887106423fe2214c091064217947508d0302ea087c1118a9901d60a7c21c911508790d7e04a86710852176417c835f0b62) (ReplayFast.packedGroup 6 0x1cbc15c862717b504fe0e5828f0bb236445a3412182fa04fc09080ef0bb23c720becb1d027f05f42d8813f124603bc0ec829905fe3cf426b81330c12382c1ec8ae082fb248c090829905fe3e6a09fc92305320bfc7cc412195ae03be14c81d91276125c17f8f3c81cf2f6c24240e59dea049c6f440d38622433a033c4310ae63342006c00d079237ec0338efb02421ec475f406780ce3afc0978f7480cf0f246fd800d0ed1010688e8bd0806b106c39a8034801b00347b684611ee63dbc7ba838100ce39d2006c4611ee600342218f6e801b010400686410c9a131c00686410c9a0b8403dc0f3108501067b583c91bf601047ba83c91bf603747b1826500ce39d4037800d075a11847b980ad025e04a475f8efb07d63dbc363805506c23e12033c0d7084100362108f6f01ae39d403780dd1ec63dd400684611ee6030467781b71eda010403d8411082a3dc41b484f3242a495407784e31e3e058c0be8067027e03940738257097e3bea033c44300aa149c377806706521be414381a680f711847b984431eea00341d680d30efe1df48708d510daa1fa406b8e7510ce3afc06080ad00f6060c0af816309c61ea478f41b781ae39d423083811ee5060e06080ad10ce01ec451846e801b11847b98f770a4a3ddc7b781b71cea01bc02a84611ee611141d680c1001a060c3bd83c908da37ec2088415083603747b88f6d1ec601043088f7907b20e5a006c36508c23dcc22283ad079237ec06e8f6304ca3dac1c1877f0efa438436a800d04663dc2006c4611ee6030405785c90742221c79781b11866003411c8311098a01fa1d0c411083611741b48f6c87070eb42308f73018202c4677846d0c22104420a8f7909b23dc21b2cf7b090e3d8c06e8420836f3dbc7bb84611ee603647b183a1097a3dc41b380d91ec6035c6fd84611ee63ddc1d685ed06ca06dc7b64365888a00bc22084130d9a1dfc3be8783041e1d5c6a8838310ae0d920dbc0471ee2036406b84611ee610ac8a48dfb12f206dc797442b86ce11847b98445075a464a1d0c0d91ec611847b98445075a030421586c90da242b437d83a108da18341b0841108ba3dea215c0d91ec611847b98445075a03040588cef085611b4308860d08223de47bd84d98b8a11740e4856f10610e861d684611ee611141d0442b80aa11847b98445075a1dfc3bd90e108563fac0c1442b81b23d8c06b8dfb08c23dcc05882671ef61724215840906c215943c5442b81b23d8c1338f7b01ae37ec2308f73011210ac7128f6d12f207c2262c1631e3d12f63068f7a88df3afc2378f70890f11843068f72875b0eac2308f730abe3dbc1d691011ed90e5e1b4839688df057c0b18f1f01d63c4a230c0df084337ec1e4c1331ee90e7663f8c7d0d590e2e04885e913e210844bd42c78516071c44942a18516071c2cb82a082b7024486a832707fa1a4c3b082230c92192c31a863d043e466c0ad87f5058d0cb661b8176864f052c250919a8633179c190825f01161532080c8c10202250a0adc3d102b613ea180c695190641f2177c0190632450c26c8614847b08841168226842f19546de41f38bd211bc1c589ce83d711bc1e841e3857a47a439685570e9223da0e6d147008a06f446a81dc837b06f40ec41c5969a050c52a40ef89ee481a068c65310b1020e00a890e80fb001412e4077906e277a002c0ef15ae0ab40418d89044a28ac196907306021a4416085ab03b205542f2800519c63d447a986ff10aa03445fc81cd0dfa19bc178807d22f201dc3d388e680fb3d4c0c0834502be069c26e8f5c800b19bc51580ef044a07640aa85e520e6020c2d58217141e104456b8d89065a0c04348834505820f2437f80051efa3da45fc87410daa221c73b82cb1c0e04b4309816b1d91001656b8651058201f46b18f9f13ee001474482cb1c4204b4309816b1db101f6160826903c606ac0ec8ad705821d0c3a0910d0daa07ac0f989f71152071432f8d2f059639ec062807d047a30aa10bc0ef15ae0c5c0418d890456089419682c10d42358468584e504d2085c3a1910d03d627dc8098f371a59085e56b832d1ac20c041a282c103c7060419340ef8106089483980ef138216ac0a8c1d9092e338a077c2ad01063624112832d20e61a4433782f102a203bc2f285c11382193c43f84bd073e0e72077ca2b065a0c5c11682ad0106362433782f102a245e4390926d20e61a4450786ff01de172c43f8821008a078c0bc903b19c211820f1cb2b0b5622a44e440ef862e08b415680831b1249b434886ad0dfe283c515832d0cde0bc40a89179045641cc0f1864f10fe20842e6821705d611843018d6b01de0bba230c2cb008e0bbe1ee87da83c728ac1968317055a020c6c4866f05e245e4390822520e60b042a481d7105627042d581d9073a0bbc08589350ac211f44548e9882a30ab4041866f0e420894839927d192a12640eb85c1138216ac0ec8a0f0a7a33a448586131d71020e112832d062e020c0f181510d4e1a845f884e503b217e40aa835b0672038421c41518d2208942a081e30106054411681d902aa179433682ad0c9e28ac18b87fb03b205542388217a0760234077843a83c741cc0a88bb101061504336822d055a0894515869103c61a8c35086b30c9e118407e80ef098a05ac21d85e3090e0e7467f82171019121e0858486898b)) (q (ReplayFast.packedGroup 6 0xc7c839839f14f6145c8da84bf09020d841889086814b007404080a5178641cc35886670d022b3c2c285d90396039c5598aa9020a0dfc33b862d08dd039e8398acf172a1ac433386810b0a041415281cb0bb211bc8dc837f0e561c242a98b790c46039c0ef81a71419039e237837f16da175c86e40a58102029416840a98596180a052c2db0d62199c340858520e6196456788af014a391c5638bbf171a2c042e88764814b0eec58081cb0bb2039a040c6b10cce1a048398659014a020454381ff05b62a4415089db203a407c476827d0122394c05441ff814a41cc35886670d0202045678a71150e29a41bf81ff09a22a141cf853f1dbe3b8c28c83eb0ba507fe1bf90730d62199c3408acf014a07fc2c2831f1fb21f241ae871d0be20de4542839f14f61be48da88ab0a32123c14a85ea86f339147f4435d82760f6c53d8fdd08d22a12052c6b125da0c7c1ae8b5900c20de46e98427014a29ec718846b1509109e83984d509b629bc54283c3193d02968bd831f1ba62d6403086b10cb21c3c80e89d90516384413780a486f3199c34092ed16b2200c533839314de119c26a83791c4e05fc7ee435d8d62199c34092ed22f60c7c839865906ba200c2138431073e29ec28b853f09f2073428c848107d603844dc801b0e2d10c69768803072611f439e8a5f0912294c7ee44278d62199c34092ed06ba200c1c98a590956018426a837d1c4e1e340bf853f0c8a2a121aec6b125da199c340831f20e619641dd8dd306ba0e7c53d84270a7e14641f5883f193a10c408a435d8d624bb418f8dd305b62a4432c8a8509ee1cf4387901d03b2298c030846b1be20d7441444f7a0e62b3a255c80314c91226976841106f6200c23e83931fb9007600e855b05a31ac4040c66719b9019e28b831f14f646d483584810102019a10cc49d0d6241cc08f91111845007627b90cb003a41cc56784ab0b0a1ac432c8219145d0af615286630e6235541688489022e131a10cc5390396223c10c87b513ce1cbc08286b7057a278c1dd89e4895741cc0e189750bba12ac93582bf0c56189c2c29073020a3af455844ab8e561c2483a8975159906660cc825e87173b140048ec31eae3b0200ed07321962b3c2c284f7003a08643588659172611040828701178d0ae635890730cb2407416d901f11da394c032401da0e62b342ad90730a72223c3d5870709560e7c288838b03be2b4c55f8aad05720072255d073158a14e444787b30e922ae408284d1095618b486e421983ce0a9433185390396223c3d587b50e621c4439782d10432048c8dc473585961f5412f4721803e004c83387be8e3b45ec1a68e03228e34ac84d89dc8e1f374c2f846fd84be1bee01f8e548df31ac4333868103be0e7c53d85ad03b214640bf901104de380a27bc6fb09ee2a4416d855b03fe1ac433386810b0a41cc5218a6b03ce1be454284691f0e11f41ea8ae11efe40dc54546fb89ee2a4435886670d0216148398a430df22a142688c3b14ed1be60ef8a8b058e278229fc31f20e629ec0b9817f0f02277227bc5ef0ab616cc2fd81ff20e613dc37c8f8e89ef1ac42f7855b0b6617ec0ff86670d0241cc27b8a7b02fe14fc37cc1e7148514fe0998e0889ef2a1426d84d10bde14fc5318a4314ee13dc4388a6a83ff41cc0ff90330e2d0dce1c283728deb451c69546ef9d623adc1e08eb48d9b0eb46b9467786fe4b1c257465f9242041c5ca463f940e45d2317c8511795184e9318a908bf344ec57d45f79c1a381410782091d59175e2688b648bab12446f245d3826637622e2c13b0f1a12ea2e0c6990f8a1cbc94645bf820a085a2ddc37f24ed0af615e862d1df116de5488ad71dd515ce19080568adf2b5c33a4569838624522b2c05907222d62081c4db09aa2e2a080c1010206041445d455f995e44ba2aec983211d0c0634983008aaf164c78b42e78bee0b9a2a6c66b1ff514262f38a0889f717ec5b744f9807a3e9227bc5910ad109062ee824089e70eac62e44f186fe085a1e1c6b307861ffc1f582fb0cce221226cc2a720e21a3c82287e701fa040487e82e0898b0eec5ac44bf8d6227e225ec48b0c5e4192226d2b906850a0634886930502403220bc3e50ee9104e0168ef713ed0f4e32b8e2d03863c6200ec53f00390d762e9859d07a50ba63c2879305d10c162ea902a8487422c77e8413112d08fe248835c830b17645b54165839e14ec2eb82a70d6e3594591872b0e4a00dc1ab871d21fa090c11f85bb0b7a0c140638165082e09b4226818521d5121e1e489c2890b25c4478438da21e01b4880838c88df17642cb81cb23da15621f6c59b07d911b63a98623072111862c88f9a88bb1c9c6fe43b39832030e6c383b31ae900d606480348057030c693802a888b03b44224383870627ba220c31d00ad10ae19190448843001404a441b820e085a20acfb31f5e0ef470a43c98aba2c221d6c9cb127e24a40e7895a87432c744de8a2f03862a2a1cbc4971ea10e0e4b08aca86cb00645aa436182ea21a4033c0db00cd0cb6887860282d72a4456b92228087010c075816b021908a619383fd0bca10e41e88801011a08a479a42e989160ba2194c3290bb22a2a194c5d9188d0b86190809106590ae656885ef15a50a1e70f82091f3906de8fa8e1e834f195c28441838bb2072c52d8627121105f60e58cf70f6a) (q (ReplayFast.packedGroup 6 0x135464f8a6e80cf2d6495c910100da1e34035874d0b8a064c0578015108a29bc37781f909aa019c1018ed080b3008435886650d02169c00e907300b22d64040809325724404036878d00d61d340c980af002a1bbc0fc806704063b4476683c11d9d024e3328093110a024c08789dc8127020435886650d02169c5ac90730cb21e045bd810f09d20454081834f03b214d429888fd0026039c049856d06a601844678dbe820741cc35886650d0202045bd85a70cb2043c2748b59020623f48a3896301ce1ebc2b6850d0bed040e087878116b231a48d88103093a047c5928c250a46149c774410397162b045ce81030ab904562d38b590726045423e8b2700c2372a08ac6650b4e196408a84e911fa145c05287af228e12042b680e10bed04562979243023e12748d3408181fa327c4224059a0e60084332801d1876439400e90730042199435886810b4e30ec08781cb00b201b4035874d015a004c75b811f0101016600e802120e6199402c8c3b021e2f941c840f990ee187c15b40598cca1ac434085a70b0a018402c86f681a3072c2c58d82804341cc3338c3b0041017e6df81331d6d008607c82d10d621dbc00e9073021e07f43c0805f059604ec1ed80d105a21ac43b7805f07b604ec165907303fa1e0400e810f01f2161401040d1831e002202fd07303fa045400e810f01f2199c32c84e90372017c0ec85f72222047c00f8c7480bf45ec83981fd01f2007408781150d620b441288167067241cc08786590cce13a40dc805f02f6034458181e7149a2a5a068c755148d017e839810f0cb2199c27481b90f02034402f817b151a078c0f38a4083c71a3c54681e711ae36d4102841c82f7086c6e0405f821e41cc35886590cce13a40dc876f2276017c347839082cf0d6c0f1909a80bf1e04087805f1b8236d448d81e711c5017e3c0810f0e5a1d2439586c5001201bc2c283ab00be086c102820903fe118c1ea816703ce238c75385670c2d059e3c0891b158e3a9c0b38e630c2e07948a38c2702f6047a0ffc21b07ba0dd410c891b03fe2e3210dc1331d8d08660f388e3156207fe09984b083fb007408789dd003a043c07c86b105a21dbc2c2866720e60b2c09d83db0012069c010818f83b2063c10c4021801208e4128827707160a0401081e711ae293447141e3803e451c0fe85f6822b007407c82d103c6043c08a907322f6080418b86b10ede199c32c849b034e086c1a6824f044a17dc39082cb02760f6c84d884303fe0dbc264421b862e199c839865904c1008602e89071236239446e81cb235a0a9438680210436240414185e90df90a067538e631eae23ea08ad07322f6080408786b10ede199c0ec8115069a17dc165813b07b6002414081a7031d0a060ec8219919e08620ffc009086e38a4480818f9d4e39b4731838111f504563589073062e043c08a83150f0213940c7835a822b41cc333811483c741cc18b801d021e03e416886670cb2078c0ff8261844a126c39088430c9a1264238831483ff007416886b10ede03e48bd810f03c641cc10083170cce19641a681ff049f451c84d86951086132424c81b11a220774127803f07ba115c8128fa683ff08e42fb8225059604ec1ed85fb09360e2c75d87210406426c4e98ed083c741cc8bd82010d621dbc33381d903c60d342fb82cb02760f6c0d3800903b207fc10cceb71d6a3ac41c08eb283ff233c4e581e71781078e83983170cce045418a81a78f02390c264418f97ae09bc98689dc822b193415a884281f3007478a90e4814b127441c408182523a4a03dc5d5021d019e7628ec707823b02010c1cb0bbe0dfc0f1401d803a41cc04080a500ce008403d8c17140501ee32c917b063e199c35892ed1ba605848c390730936078408a807b031e210c264849101f20be42628e47065e1bb42ba40218d62199c03382db057241cc18f865906862f5c010927b002a069c570811104c1069e333849b25da0be4248884280f74b142198daa8043007c0098021093a452c5d68e4f0ff605cc3c08e3480cf199c033918700f61ac49768803063e41cc60b92c480f7019c18f807b0d624bb433386810cb20d0c25f8283034e07fc59d90a51622146c38d85ea834f086435892ed100611341a182830d62199c34092ed0b0a069a10cc6b125da200c033844d1a5627720ffcddf03962e940ff40678d62199c34092ed10060e4c2c2831f22f641cc0b0844d068612fc141806708fa42142ba81a703962d62033d17b20e61e0403386b10cce01ec9768659069a0a04073811f0d72160a0ffc6570b0a072c5ac8b2719ad069e0d3812f02662b620d3c3931be23d54030896880cf1ac4333868125da200c1c9858522f641cc32485370c86192c2b6918b1c9e210c0338171228e11f4165857516b2072c44787b50e221cbc35b81a705060d3410d88a5025a04cc57d8ae71dcd069e701812f0bed039e07983ca80f71ac4976866701ce069c03d89dd0ec601b203dc6670a821f4c34890730cb2086403d864e834f1ac497686670d02200c2a080e708fa1a441c98585063e41cc32c80fd0f1a21dc69592c30222005436081a70bce097c14181ff17e217b42ba8b591096072c8d690fe83ff15042e48582834f196435886670d2241cc2a0887725da200c08880151c9e0c7c3608d2b0f1a039c10c89b904de1d8c14d40e78d22) (ReplayFast.packedGroup 6 0x359c28b80851066120429a829d01c6415408a40ab9f260ac41568081092202ac4418c9f1592442408640ab8cde12447c982af0562009426382d505c605941c3847d015613bc0358979053a2622055c66f09223e4c15782b1004a131c16a82e301020ab40b2838708fa094427792b91bd60a743518989037602aa0b2c49106c904567ed85fd03ee206a071c76d0b523a52040cf9301020ac415780e30e062b82071c0810c960abc1588c9f1f26040407e82ad0546179c33782510922173410f8025022a0dd41c38d6721a6131c086845f023a0044042816508fa038c073829d16b226242378a6281c7179c32585cd0022091c07141658a221a22071c47d01c504567c98081055e0ac432592bf004904061af80250c0e0e245f340ff8bce1a4435a856111d61bfc2d88fc681cf443c7f38068814b0e1c25d40938d6a015a040cc9f010219bc248865b06ee095a040c69121ee21fa01fc04d007e0f72033cc6518ce1ab202fc66b0935016600482fa808f251c5e8401d88f20c5200ac0a9021d002600e805900ce41cc0738c9f0202002400a88c1118e017c023898880bf13541be8ee0808f41cc00a88bd054a231c04080e7193e230408085d9115e017c4624015810241cc35886670d02039c64f81010b0a00540238093133625544cc908f0e561c9438480a5125e178437040a5993e41cc4aa82a51332266c29c88151022104435886670d0223b44cb868d1aaa0af40f485ad075612340e8871e8127011c00a808120e6039c64f8101012623b4052895b134a157481e84d5135e22bc4c440a5810223b483980e7193e04041be89890bb222bc05282a500be26d2052c9570d1a122c4ac84d10d55024e83989bd01261b344ae4093854a270c35d893c80bf134463d9044808f005404090730d62039c64f810125da262402384d506fa31ec4ad855d134a23b47c48764808f1ac497689890012020483986670d02039c64f81010cae25544cc908f0bb21cbc02388ed20a6265a023c99903b224bc0e786ef02fe017a00ac009010241cc35886670d02039c64f81010b0a3b84636801525da262426a89991bb60d3c4974015a0e61ac433386810102039c64f8101001231b47708585002a13440238f89042d011e12888ed0bd203fc8da848b1652256200acc9f0229002604090730d62199c34080e7193e04042c2865906ea04ec2748009002a011c0528093022b266c4aa8999211e040e735872a8127024c07f40a58f0212648cd8c6911fa419c05240ff934a255c6ed82a51262298412885e909a246d44d1409389162a04594895b12a2376c7ac8929044a257a023c657117a230446388c9054a198c29c8ddb117223b4461868d0979005635886670d0204ec83980e713b9002635886670d0204ec83980e713ba41cc35886670d02039c64f92ed034e040424d8399008e00244c4813b002a465c73683bd1bad005683986b10cce1a040738c9f25da258c08f80b90176210c324849b073200540fc91ab0c0217b4080813b2432017c24c898909d20dd446088c71186233c540859f0126089457d40e78cce01ea040c0e7132a1ac433386810b0a41cc4c78105010213c44ad4081919a21f4395872d0e121d244de86f10c5212ba033c059003a019c04090730d622b3c18f86670d02196407f89b5073e29ec29f86bd0a3205fc1f58c9d17fa06f42f5871b115606648c392c281ff040c4da81050d62199c340858520e6077c65c881f131e24f43b280ff12b5040e83986b1159e199c3408b8b12aa262c29f85db1972207c2c4408180ce016435886670d02161400e90730cb20b6c040810315c2327c1ba80fd078626bc72389b116be2bea081c2db0d62199c340858520e619645c58955133226741cf82a51cb21464481892e81030b6c18f86b10cce1a048398659094602041cf88af0a7e0734196851913120fac48184d507424612040c9a90cb225647238c4d0ec9019e02c86b10cce1a042c2801d20e619642908067159e020416d8e4713520c8c62692b1133226744b292cd09b224ba040d073159e020426889a081030204234899481031ac44c7907325da039c082808112ba26dc4c882a506fe405a040c1050cce41cc3d1850501021e445884081820a0204561892c810302044a940e7a0e62b3c4d04067803a019c073898909b614843588803072613d44c584650f8d039e033831f003a262426d870f0a42016435890730cb20b6c723901d25c6313421580fd193e20444ce8999102a25940b2892e80cf0c7c00e898909b61c3c29080590d6241cc32c810500ce0b6c723901d25c63134215406780ce0414251898909b641cc4a982a509ea405a040d03d1319019e08284a31312136c290866720e61044232849b00ce0e543bb406793121044290847d0e9d016600e894e804314d4542401d8d6241cc32c801d0042199434085a709360164033808125724404887806d0f1a01ac2e28193015a02c400a8013023e38d40738a850e7a040c08a8bad22ca430208ad0890c9e0c3415b4103893240045318e6d0ce62362073c6b112ce1a02040c081193e439407380610102327c6e684d514ed039e35886650d02169c53140938d62199434085a720e61964073811f11fa02b405d81ef0a5d0206839866500f5019e839866500f641cc35886650d02169c0338b5900c2024c0408dcc8127))))) (q (q (q (ReplayFast.packedGroup 6 0x1a444f8f93193e010c12885a90eda14bc28c87a9101e089417e81c51f6901ee07f85e9193e01a402181010112045428b8519017e055c5c2863d00f5055e021809300d203fc44f8c9f0202045428c87a904a23e4c00c880f05de226c0448ae1085e02dc5a682fd23123ecc70a83cd1f61045607f8ae1085e14ba080c04302ae03fc2f48ae101260944248865b0872409426181151fe2040405b41578d2a27d208ac0ff1f262b840498491098614c47f8869b020203fc00c80930086124432d8365014a0cec5a684fb0cd635fa080c22306c903fe02182f7193e01a4049804309222b8491a923d01fe045476e81570202226a0abcbd304a22d8c5d880fd02ca490c0ab8cf1054641145494165853a14bc28c815719e2487485e410186762d340804115816e03b41128b5906762954080cfaf082a3ecc1da92d71f6103fe0348043022901a6034825101fe05ca034c0e30086040417d8068820304040b28109031501a6021809301fe038c12884910e2601a444d858f161616a4679418b8086388c11182b682cb0404128809301fe1244389806901c6010c0b282fd016e0cec5a68fb3026638520b2c101092212d4128809301fe1c4c03481650212038c021865b0142062c00c894b0cd6226c2d481db248607bc23e811f0fc9062e248825101fe1c4c0848025096a024c50187ea8203124408480e304a203fc049804303160284248871300d2042442186410cd63abc00e85a90992115c080418b84a2210c32088a5151e33c20b3c0910ff2467a034c06901ae05d20b2c043092218ec6f240ff808612443c0902f193e042408580930086124432d80ff02ca059c3358543031640b409e8fd703260adc0d98ab510762b820c5c043193e0594085810902ce150c07f818b016e063c0cc8695169a34da0cccc9f021604242a1866b0086124432d8fd7032635fc15b4193821619ac24d861e831f447c19d830f1fad062e60b81ac82cf059402180930f0216a43b68d4e82cb010c17d410183b6059207fc04302020bec07f4101993e042408581d70bce1a4402187810cb62b843f2822504460adc0128101198e4bcc72440ff8cb6094402b86b5193e042408580930086305c11181ad0202091c23e815501fd059647f8b62822b437c07688f282070bec7e340938086310457083750086038c0498115012a040a08ac1150316024c08a8f5f01c621c41a48bb5033a247208ac0e31792010c6548ae915ae21c4148410d8362097a049c0e30086024c0b2818b0229024e04980e300860bf457088710946059c0c580ed021a2f2a0c5c223047d059e29083ab016e2cfc0e985fb09c21e3c8568def24b63f0c1198fc0821b327c570838f021a03ac745804301da2ec41ba885082cb038c43883491662066c48e4115816e2f22049c0e30086094432d8115012602da08ac11501c62b841ba8103979618bc549862715c20dd4248816502060aea08ac0e310e2010c2488115166206945da411581ce059c08a8ca915822ecc152858d02ca14aa08acca905fa04520b3cb71154e13b40b2c0fd096d04562ed84dd15d5039e46d8a8481c7010c56740a584420092021c4910102010c05280e310e22b841c381150d261034032866f098e0134337811b031e0b640c540e38cb61244337808100860294071816501ce1db42d7874d0895039e2778ba281c704540528165010219bc248864302ce038c073909f0971059e05284910e9a04f40b3909f05ae3fbc25c4167814a0204021816502ce008c32186950cde46342c14167892248ac321865b15c2039c5d68d071f76059a073c6930c8619bc05882c5027a038c16b82dd0d7d038e2d8857e814b039c6c4849121a602940b280430cde274404080e310e2244c570921509221b0c1c38c9f02120094052866f0cb635fc34a818f00ca29e43b4417b892214f405540a581c6010c040866f0922196c073817b10fe064c0528c5283270204073804302f621fc071866f0922196c2a58d7f047d05ee040866f09221a7425b84b50a7a02ac0848da5098e1da40c740e781c621c402180810922196c8468e3b0236039c3218693096e4af47dd806502f6420c3b440e78922423408d80430cb614f43fb40e3993e038c6c480e70bd21244021869d0cb6064a071c0e70bd21a7402184910cb6038c0c9cd091635038e04080e70cde05942f485a901c61e344548d670bf6121a071c0810086039c34e866f02ca17a42d48193159211f43c68d6701c5064e32d87150b521e340c9815505fe1214071c82501c5064e2fd8bcb03a60f247558729064a0bfa073c7e104a2010c040866f0922196c08d8ae10096039c0c787bb1afe00920c7c69302f60da4820417b827a426c0324167827a420c0344165993e124429e8ae10086020405581150d36190c34981bb02ca024461441658922196c92d8fba822b327c57084910a7a010c055866f0cb61eec6bf86f281572d84086404395c20ac415780811f2602ac0128389070e443c0b2804320e613bc0aa847d0b6204542b088eb05aa38cc0938f1a808705947c982af056202ac012838707120204337849102ce327c92c84c70086047417182d5055244a474785ad0f41059e7c982af056202ac0128165070e443c1c4808105fe045623e85b1104a045407141659f260abc15880ab004a0e1c8878389010219bc24884c10f3e) (ReplayFast.packedGroup 6 0x3424b83ad040a02544cc8c15129106762f4809107f20e1421d41999312159453141938c7e1a1a0c7c53b04850636063823b0525062e14c8f3c830f03c43eb872701121adc4f94185950a2bec0c28d7882ef040420c41718d2e1f3c2ee8a1482df17640ad416d86524a120b3c9190db905960ec839682b719448aa80f0829703c474d4011802203c20a3c651225d04662ee856881bf223c84a80de81ef41143168c8a8113176404440f581e21f5c32880f38dba1a3406040f181e22b841ba8c9f01fa010c56b856f0c4218740798a2f1fc21ed4397804305762782079c0f115c20dd464f80fd0ade188430d861d15ae03cc54585dd112d03ce2ee904481e32b5c33c84d714ee2e4c2b7861b07222682071c9a101470e4453b40018002309a04dc00103d901460008050803f00048a24013802603cc07a80e925b615ac04d8ed6802703d408c801304ea007c05f845f2361007e009858501ba0f8a009c11b01d2007c05181fb15ae004c76a86111d95004e2c287a107c6161407880e90026007c16589eb02e2232c0ee8f82814703cc07a80e30146344c3088d4081c716143d08ad7002640e443a89c881c343e44ff828f127901963218fef23e2019206fc39103964a72069c1cb0b7503065d38a7d135a0e4431186270dcd01b60368209042a3e32036c9fd1f5901ae3e08d2a806b01b406e8f9b01be3f1c060910f1d0a3efc02a844300d61d343c69101004e3d4476b8fb91c26348c11d8987131200d41428e3e817b2b5c485409b825e3f2204cc84d129901ce22b8fbc80e30244835406f9cca212201ec0fd05c1000600088a710461b9442940178bca0fdc04d85cc80231f5c3288d9680030594439819b100a22dc0b28017000221cc008881d00de20f4429865703390046008800104ba0b0c439889d107a01cc03782410e321d1c0c34011800220f4435807110a62adc411400180220004038807301c6034a008c001002200f404c80e108b602f2070c32101320fc405680bb028a05dc112840f23760da44138166817b00f4501822102920044000803d0cb2391c05e919f139e012c6b540bd813210941128eed152902665f38d3306ea089410e814503d622cc43d88a70ba232c429d859519b101165c58105150900f605e800180220c84000814d02e900060718001002201140a3814b007a17a419083fd21aa056c21c827b001e088c0f9825f09de0be2022cd3307fa00f603988a7185e22ca000c011064205d4039889d000200440378147190e3a1c44e8099068e004401e80018b02000407b403d864205e4039806f1cf232ec6dc807300de04cc74640018b722fac00882230b964bac5f68beb0d2637d4201814b004a12640a38049007a012c02282b701c205b42ad8ca500de1b8c171800d1b6e39fc73e8e73040a0f14000416d80de362465286e31d0600346db8e7f1ce60814292881681a721ac44a888b18361e6c39f877910a500460488011017b01c403980d311390046008889d017a02440b68469110105b6190865900e201cc792825304923e848528f211e56182c791867f1e5102f667087b6813301c4436885d0bb62814420401181321a8c05e816f113a051c0a58011029a02440b64011810a022c0eb85cd044600441764187990222020b7c89d012201c403980d380de220407188951116320461f8c1a817b02442c080bd01a503de0a6816c817b02f404c85810d36022c04880f70f0e0bb420081d7036637d207bc0990b02024407b869b0b02063432c8667100e132c20380bb1e6103de111808b028a05247768024817b05bc112889d013205bc2c08ce1010a0c8405e80f719c21a8c1b482490e6a0f7205ec09902de16046708e510316151c201818d1f42063c8878d890b5a061c05e418f9e8619fc8878dd4831702640b7858119c203de34d808b064219641118249043e172c01291bf200a03dc327867b0cd2199433e82011f062c347e7416f8b020244069c89d1102034c0a2814d1dda10320b6c88101a722cc039806f19021dc438390fd0bb601c42de8ca710d502f6103898881330c8432c8573017a02643564017802e0c840ef818f017b01cc03786950d26068c05e8193188502f60d18bd90d261a5404880d3046e019405e840a802f005c89881a2802f059404c818b02de46d44ea801702da06644ee83db2411066618d8f0f0319005e18d8933033200ec3e18cd1002e069c78789a6834f01c40398f27026637820ccc8ad00e201bc69988090392398473785671ccd062e35790b102df214c0c7831b02de04140c5885f09aa324c660886482df0c6c037816f10de20b40cc886282df3c3c3578c9f15c205bc0b68535204634ca0cec2410bba40220ccc7790e760d5c1204193a3820c020c7c0992369062e39c877882cb002445b41018316063c0808ac516ea2ae2080c0b70bbe04040b28a1b0b2631241128be082cb177c1bf8164831f062c2ef80ed020201a45708c4106ea2264519404586420c6402282ec831717640a1865c82cb164c3f94157817a06fa046c5e5086a10f4046835e822b19c40904101820208e41d0410195ae178478e40f986660cd2044c5dd13b101ee2fc8a84803303fc44f85e915c2024c03d8e51084a00641f9852e803303fc00c8f93193e010c32d8691011219ac2a08e23044603e2044cae101fe01ec21280930032)) (q (ReplayFast.packedGroup 6 0x301c1b3844900aa000c5f7800f17ee00cc1d5801f082210bc5ef88870dae1b4c8708751084649141f78c1d0ab616cc13f85fe80f3037400f406b8cb215e44e04051a4e2007a019c01f0b0a18d431880ee803f00cc0018659003e369c66f80510b55007e099801e80c7083c45a40558c6218dc22b84c0803f007c32c8c190b5618dc96c908d22c22fea019c0030cb216c460c8ce300d6369a00fc01f0ab6000c01983ab00aa2fbc6718cd519be0f5401c8cd30196003c6648659089e33140958ccf05f60b74642405580660eac00f855b001e018c5fb8c1917fe301c1ea805518060d8c03f820300f22fca03fc063006630641ea8c03003e301c0078bf70756156c03f8bf3262a49d203fcc0707aa300c1b1805517fe0eac2ad80798ae2307422883a321c2003c5fb81810135018e00f8033026601461d5855b001e369c6098d291b020f54016820f019a35c403183630d9242b485a83a308a236a42b88d05035644ca019c0030cb2066402880330b62369a019c1990006003c32d806b17ee2ffc603826500aa0ebc6018393084a10bc2088c0b17be112401980c704760604164406b8332003c35486590cb61a9c1e383bd1ad234741c9842f04be30f411d84f280a32fbc66a83bd19bd007e9448c190006338c6b0806b007206040078d2d04ca083c0668d87003e014422884491b5e07246cc4039818a300c01c8bee80d7196403583d50b5101ae0018ce31ac2361c60c802d001e34b410782650d521a8432d86a7030201ac2248d9924e60da42128c4f199a0ea41ce406b9832003c69680cd00d60142001c0c3000501ae1de8da680cf003c106820b17ed000e001858500ce18d431880bd00d601fc2bf909f00f2315203fd271000501ae0338003017a01fc2c283ab0c6a18c4035810117c502f62c2800f0c6a18c435086590cb6270405e857f217e0d0c17f406b80d6045c0918c6a822f161431a86310203427c077c57f24e101ae32c82fb022e048c035800f0cb231bc6308bf50d9242b41d280bb8ab62702035cad70b0a18d431886390cb2427c2bf82f11796343c22c87e2800701fc1d580670d521a8435380ef017635d4017806b073a048c650800300f30b7413b4003801e34b40668d870c6a18c42bf8d0b0412000c6d784591be501ae0078d2d019a196c84f806b021e342c11c815f089e1b2c36a8079049a313a05dc65900ce16ac8a3800f0d521a8417f80bb21360d6a077cc130cb604bc37a8be280ff0664940807e81bb1964475406780ce34e4061c04d001e1aa432d86a703b213bc0ee839b085e0432033c1c1001e19640ec8d1317f600bc0618d4b0b6216ac1d5855b1a763514033800d089e032e36490ad0749019e35486a10d4e427c0988066819308241318d0d089d030e5ea800f1a2608e432c865b042a2fd467f86cb0c1e1b5456b89bb133e0dfc4448993083e232c0488c34803f017400f80c2818b00bc0168cd280ff0ecc00fc01f1dfe301a00fc3b1077e300a009c37f0949003e077800f002601fc064863101ba031408e82c1003e18d432c863723624a5c2d883ab020204cc6828d5b19be032c13481d082031c6c0ec40ef819218c400f86350afd003e0648631003e18d42bf807f019218c4062811d003e18d432c8637235646c413a92970b624c34064801f00fe031408d811d0cb6304c0978be31162003c1ee40dd818a004c1a680ef17f603743b492da81df004c1a681331a89032600f8637211a01fc17286a900261a8416e8358818b007c05dc637211901fe03f81d90026196432d82fb199e125c04a860909ae351203fc6a90cb2196c03f82fb002a4b6a03fc07f0176196417d8bfb0d521a84353812d024e019c1f58c9080ff004c14b82950d521a8432c82fb17f60d644b981271921014e56683a1006329fc545401380a600c48b5865905ee007c31a86310c6618dc1398a9904ee46ac03f87b90996004c08f40538cb200c417b8d3500a625c48b5801f0d4203141378225169a29540808b1300fd031631a8277231e46aa029c65905ee07641d08cce806318c431c8659006209cc1388cec8063007c32c8121153206a43cc823900a6156c32c865b07560bfc79692e11a8234ec2218f57024e0e9c69c8c910eb6046c36a88b100624b7203fc65900a716c447582ff1a95003e31a8631001e160a00fc6590b5619644e0865900fe2f2c00f80bb204e06fa00fc0ef00fe054411c8d4b069a35840c086a90e3610fc064822517da362419c82551a16313c8828ce300a609a401980c502b2007c65f86d502c601e20a8c65902a103be32c89c11bf245ac03f80ef0c6218e40648d89044a446c67640c98cb217ec0e98dae80ff06cc0e2927102961f7436287d703b60ce46278d891a162f742d982830bb243bc30c81e300fe0714546407f8192111c1358c210a9e0cf403f86d30eba17d20f1c65b1729076e0e292710cb6052c3eb8b8d17ba0ca47c041c58cb227040e28fa1037f06fc6d741d18356081455d8baa838b18d435381b30c6218dc22a84c0837f362468585671b0d06ce56b85fb1b5e0edc67181b3037a17bc54881cb028106f62f78bc683672b5c2fd8daf036606e67528bbe83672b5c1db8ce30cb617ec6d78b910d4e02dc07887d70f5a1ef44df90ed2542307c1ba8b7d07ca0ce421d41a7a52a06620d1c65903b2196c17d8bfb199e) (ReplayFast.packedGroup 6 0x18e7e887ce80b703c43eb865102cd0156000866f14e6193a028c105060e4732024cf5f003100d6028804102860e4c01a81990b3202dc50b86790fae1cdc0248ab914ee35ec50d82251ffa2bda024c7271fb22ab48638a6a806b01040cc80350ce201240cc8041006a2c7c26980550b32050c1898b1880ab198455040518082066401a867100930bf40a184df1636126c3358b0a808f000491584048083010401a811480830104001c003159901060348047151500d601a8041012a011e5668c15172501060cc84df012a00d478a85f28073000423b86b3063a17a400f8071203a02445018f671a322f640ee8dea806b02544a486710b6206642d2867105f600d436c4033821a0092017c3211ba500b62ec8597002a0a3c86c402b8b2e04fa014c4670331009e1be8198803f000471c401b865203d200ac1cb1da5003e0e3850e80072b5c00182c10cc203b433a87d70e4e424c48f4003858203b4545400180021bec00a812f0006000400786a90cb21a9c66f84970596097a00ac0010d52196c00a86a7001e1aa400d825f000619642da40038cb6000c00f90e48007000c00086a90cb61a9c196838d0691000e32d80010d521a84353801f000631e456b839d07b614d40b4401f8cb6000435480a880370b2c00040038cb6043a000c0010006003c32c801f03b206c48a9823903ba013400d80271a4a33ac6188d1b00ce2f4469689471a39009e00d801f0362077402681d90472454c00080030cb2009c10a82091a0230b467a8d0b17a2251c67c40278006007c8a9801b0362077402681d90472000432c8c0f17e62f7c60180670059006e00f9153000606c40ee804d0092009c0ec82390036000432c80290056303c5ef8c030c2200b65e88c19128e301a015c6a7087a156c32c865b005a34046228d6d18ee13d41d580c900560b040af8445013100b62ad802d19ea114c6b4402d8ab607c436486cb215a1b5407d8bd1187900a60078d2517ee30c468d804103e1007e007801f199200045fb802d00063494017801b0ab6224468e401f8cb20004017801b0ab6000c00786a90d4e00a40198c0f17e6184493a8c190e1616c400f915f0756097c603924501f64b92019c01b0cb2000401780290ab6000c00786a90d4e4a4c0198d010c22342c2d8801f0756097c67c8bab0d9242b445f80fb19fa49cc67a403380361964000802f005200b42ad9275216a1b24227897f008d00a62ad800100062fbc662802919b500be017803317de08246624033841e016a017c00f17ee33241028cea803f006c2ad86590b620eac00f85850002000c0078f89005e2fdc6648ceb2526029c5d584970cc21b2469f90b5227900be2ad83a117de3314014c45319a9007e0008003001e303c6808d2519b64a4c104809f24e9006e0008003001e19642d589c1183234b46d08d0b2526098c104860d1b5e069c1d581c91b32006c671841317560b043678df90e460d1414982390345006e0ec91530472313c014911d1b7500066c4801b003e000c019801f008e00bc00d800300720002023c0030cb20eac2d89294807307642ad80390ae236846c38ce3041e2ce201cc65902420d140ec855b00721834673820f005a22446c540399b4635f466d8267041e00b403186c90d9e42b43919245031a363c9398c448003196401781d90036007c2ad8003008e15c42d88039075600046be4047a52a0f7c0cc40398072156c31a86310cb215e42d883ab0c1a362c6bb8ce701f61d14031402f8036007c001802f006730642b88c1d0c1a303a017c01b003e000c0178d7d1b0e15c43068d8a805f006c00f855b0006003c35486a7005e15c46d0929503320f7c0d7825f19c649cc016806300663662017c2390036156c00186350c6219642bc85b10756011c00080511aee00bc07d875b22be1b543688bd100c6314485c8ce680a3183400d4001801e4a4c32c8da31ada099c0008d4105f60b5c16e8d5703123262023c00f0d521a9c0d7825f24e6011c66d8d8f005a32cc03140478c1a339c6cd802d00c600ce3a288be8037007c2ad8003001e34b46928bf70ae2033c68e8d31077200cc61882771a26006c16e8d17191a09b40c48001026e014468d4033801e34b4692803319921aa4353807504be0e82019c00f0cb206bc85c81d91a3630c411c8046803f003c00f8bf7000634941e781990b0a156c68e83df079e003c0d78cc90066084a028d2731a4100ce22189d6803f16142ad8003003e18446be83bf03320f7c0d78215001e4a4c35486590d4e336c0168c091b1e49cc622825f04762d2424b401f80061844607400380f2000c00f858507c1001e2538dac8007007c0018033000e01446c94007801e34a466f86a90d4e49cc212800700aa097c625834900d501460198c13001e34a40018cdf005a360400f88a10ab60142019c133006501ae2c286310cb208ec8a68a3080ab1aa432d8369199a05e2019c003003e00cc03586a90cb60154605836924e61094666817900ed01ae2c286350c6209fc035405580fe007c0078bf700062fbc108807900aa1614350809b01b6486c3e18483017e057c11c85210a620cac0cb8bfe813701fc03c8c0700062fbc0078bf70756007c32c8bdf00ee057c06a86d721c202ec922407797de003c5fb8bdf04761a9c354825f0cb6068432c92df069201dc5f1407f80f2))) (q (q (ReplayFast.packedGroup 6 0x19c43288121019e1b7404489f3144637440b840338ce2048407887d70e4e00ca002c035003619c400280370b5609dc020829917ae409c0ec80030636025400a8155045a02f443888d106aa0d4418586031479010600d800504ee19c42d58037002a076417d8f82806f089404a4005812a08940024035812a089404a8035000b001408a40038022000c1a48095006e020456b801b0ce216ac0088845021e00dc04a86910ce23bbc76b8b87024e0bfa01bc115002a168400d814b0fae1c9c01b8033806602ca01bc0150b42006c0a587d70e4e0044545884507420afa019c095002a00444388035000a014454582a715fd00c6145828f13f5006e008801b006200542d08052806302541128011003601041d580950d220054019803110e2049c57f8acd176e2e4c0ea84cf0fae1f7c3c98759006e14a4231804d018203cc6ae8139123d0136114814e806f1e4c3c284cf082216cc00885050ece030428380f309520b3c48f80370272397a018c0950022006c019854104ee4aa42c280308067006c026806d0036004404a80410d2219c403b80a90d6a0c84048821f0bce023c04c805b1a06280c14f80eb006501b604a801100360104036888d0196053a036c01b009b004452a804d0bda00540088b3315ae25b4092404d8cd602542a0801b04ee160a00dc06d0166006c156806d054603c43eb87370e4e1f6402680c100f203d447782bb01fa0d2419092f1061101e632888e9225d0136026801b012a01b415882af0546193407887d70e4e02dc1a4811b0ed6142415d80fd1ad501b604a801b009a01e4053806d0331029e2f2808f01321b1a036c01b055a01b405380111725029e56b84d3014d01e6008809500360ab4157804d00da179415180f10fae1c9c2a086910ce208bc09083fd019e03d404481870576182408388ce80db006c15882af0c9a0d92026c01b054603c43eb8727002a0144026801b0202010c0088671168a3f8c33885b1012a1a4405486b5012a179456b8691002a0e347e48e3705a601e40364101855a2b5c0088871170e029e0088e9f02d901460088a2f24d62a2a026c0b3012a006c15882af055a193407887d70e4e19b43488011030a029c0aa81c10202077402684b9016e1adc57984cf00a102de0088a8a814f006c156801101e21f5c74f8349012a179c34886710ca21ad436e92650651006e04a8541014e1a447eb801a816719c458a8120813b21c401a4095816e03c43eb80111bee2f1a03bc011000500c60aa81c10061018e0218120802b26f4008c015002201a403140158b26027400880b7044a213c00a809d012a02cc54f807712dd02ce427809d002202dc00a8aad0cc219d43eb8737044a3ff4577409d95ae02741228117025a00540598aee822f027400a81171f9600546ef815a822f03c43eb87ad15ae1bc430e8623022d04b6347816e822f03c43eb837f067a05aa04ec09d002a2da204ec01500c6027405982ad022e03041b880a6822f027405980f10fae1ef45cc853b060902762ec80f10fae19445f086dc80c700541a4405b815a1e2200ac05b028603c43eb8015013a072c0598062813b050c07887d715ae02743e740158286016c07887d7002a2ee43e740ed82920c0a065c19d04460c9c012409988ea0fec1ff405b828603c43ec80110ce203b404c805b0bb2051c06082510d6a032a02dc5d901da050c0598c9b00b503ce26782e88133050c076842101e202643eb40ed828603c4548868b10c102ce112801081331d2c5254011822a025407887d70f5a2b5c0088b1d1dd500462ec80990022184c49c40118bb2045404a8ad701e21f5c3d680b30ab20dd42a98537162a1f74362801101821d843d285ed08c6155a008c115012a176400840b3822a02542ec809901e21f5c32887f1000a37fc4e64099813217b408a809515ae03c43eb8c210bc21eb43288b15163a16dc2a985370ec203ca04cc115012a03c43ee86c515ae14b43eb8c21129d01de03b82c1012a0fb4330859b0cea1f5c39b8ffd14ad01de03b859310f101de33086750fae25ac525845d15fd00c60188acc80e72bd46d68a7480731acc01c82cb09f241aa01cc039115601dc04c8009016629ec22b847b00e501de04c8039001222ac05991d508f611cc039c0f905f500e601c80ed00e60e7c34992bd200501ce14a8297063e01dc12c817514f601cc1cf409980120c7c6e98099022e021435982fb025a22ac35e80f8825b026418f8dd304b239a40674117816604f412c8076813301a40048039063e1acc08b8155072605d40a98dd311d616c41798b411f721e0416f816105ba02642be88ab09320fd438d40998d66092c04c412b8cae1f9a093c5e900ed048e66080c0823f195c2bd411d8aea0f740cc403d807a44ea000c0010881046e0008572822f00040e6410d8002240a080c001069503ee00082b280af000402b40ef80021532076c00108ed0376000825681ab000472540cf80022ff2066c0010775032e00084b28193000437540c7800220d2062c0010ff9030e0008812817b00046a440bb8002283a054c0012039029e0008c94813f000443b409b8002151204cc00118c501fe000853280f3000437f40778002413203ac0011afd01c600086ac80df0004327406b901a4a9c1c14067960e2a4c5e48a39179a14ec89d872b06ae0a9c0e7806f1cb1) (ReplayFast.packedGroup 6 0x42407e802307120aac03340239226327c084810b00860094026803b0cde12440ac804702ce00cc02c802306da0e1c06380c51ace11fc07981011e990166065837509221bcc04d811510a204c2026c66f09220654263403b804a244c64f810900660574930818706ea009402181310162117c6c2815310e206f40284033863e010c5708be9073e29ec0b187c302ba05d2012c0151225005e0d98914802b022c00a804100fa005c4e085ab003b0bec0924017802a010403e802507e2005c3c0814504ba08ac17382fb06220072012c0410066005403e8131010201e404a808f038e165c0a48469051604540a58c4101e900760d6930d03b204040724015806a04c401981cf003a00ec2f080410bd6005434681b9101a0dd442d80f4803b1a5401240158636053400e80150b8606040af92c4807701042f2804c8067010401b40158636053400a871306360534050822d15fa05ca012c0cf011500760a68032802f28ac020825d063608b400e80b1007605cc43490d700b20c5417387d1002e18f422a84c8802f1f448c381d7004a03741b5801680b31934325861f002e051c1c48a5c807702c4020825d06360fdc86b401d8082097418d803302ea21a401d8ce1003a021c06b8ef106d2047200ec22d0462025c00e82b5011900ee18d804104ba21a40b98175006601640c380ad0662356404b854904b60ad401d40598082097418d817310d208b402c87ef00820974186831b10d205cc116808501d20354700863d0995021606e81d70cd6380202cc31b008209740ba817310d2016406c80ad045a1a5418a81ad0c960ad437180ef1c0101660208097003a192c15a861f0077054408840338d2a0c6c01980cf00b208b4050803b02be21a4012403b86360214050822d00821a540c0817702ea05cc434803b012e1c1401289ed01d2030c6ea40858c92172c0c0405980b2056c0c040598066016418d8041010a030450e817510d20c6c3b9906302da139c30a408580660164020831b0c9a058482e8409047a04c202cc16b010900ce34a831b00e2010412e913f006605c402c818108be3d6a019c04104ba028418d822d0d2a05d40b988690e0a0094019815f01d228940cb818101ae172c04f83411ba902860b0816f0301022e0908041814200e400c8225043a04c40508041029a00f40458051028a04d43298ff70a76194c65183e5011e1bb41e8408b891601da020ca0302620894028853b007a010401a808b0e0e1a34095408b860a023a042c15b0181010618d81750142022c04280a502d605a402040a5806603040b080a4814302fc04780810262194c06880ed01421ad408d809d02b601a40c080f5082d028607680d1043a02840ad80b3018103b605f8081044a014404783e902621a3404786530eea01a407a40d1844a053409a80bf02620144034808f00ee03d40d440bf863602441128a0302f201a404885e901d902ce0b28167017d01660a6818480031acc02c85ab138206440938001016617ec6d84059826203c404a811500b2034401a419180b204c408a81011ae600d207cc3370069036e01a8037011e04dc6ed40599e2a016400480b680b30e7c07e831f0d6601641ad906b14f60c7c0b981910d661af406d84ea80b341ac53d80db0d661af407c80590ffd06f609e87328373194c2e041b38262072c01a41b18b0a27048ba8669036225742cb8ac6836316442c3895a835706ac8408e1d02663f220d5cfc71f9206647df41a989160cfa0ccc3b5033101860308198834f16740cc41a389aa06620d0c46b033106761e68198831b13340cc41898b4606620c3c4e30a3d0576271815c818313f4060418589fe03020c0c501018105de1fe80c082e31004060416f880603020b6c3f9018105ae28980c082d3145406041678a3603020b2c51d0181058e28880c0829b05340604161893e03020afc4a10181056e24c80c082b31a4c06041578d3e1c3a055c04b0155007618b801c80cb18ec03241558bb24ba20a9c5e502ad054624a8d4281df150c077414f8ca610720a5c5d9219905262c882c6828f151c1b941438aaa310209fc5d90261012633584910bca150402480c8827b16540cc413992ee29445968adf1ec22cd209bc37b0331000e001891680e7000c039413180062f22035c00300d5019e0018066825b000c5e741258006059208bc00321bd04560018bca8203000c24b40f58006171a079c0030ac103c60018edc81d7000c77240cb80062cf205ec0030bc502de001890a8167000c0e940a7800623e204ec003218902660018ae2812b000c4e4408f80062e0a044c003160d02060018bbc80f3000c56a407780062e6a037c00315d901b60018af480b7000c49240538006267a028c0031522014486283911791014600189c4809b000c1138bc88083087405f403d80062dca01bc003147100d60018a9280671e1c060401b837a06e200ac4930181004634a82ad00dd00161478aa0800700140088e9f000600cc04a801b002a19442d0814b0fae00d413c896d0db900d600d80150b42052c3eb8727006a1cdc3938033000a000c0088aff007a2a2a01ac005002205540e08aff0d6e2a2a019c005000602543488015002219c40198e9f006a16842ee81210166179404e80cf02ed00d60088a2e806702cc04a85e5000a004474f803301e21f5c56b80030d22)) (q (ReplayFast.packedGroup 6 0x2b340158050807f00744bc8b9f012a0bac01e8087007e395204ac08f0039024e5428183176d023e0068287036e159c7cb403b83b20e8401d408d80b601c2045cb9f035e3f92044c1a10079021e0ce81991c2d00260518b92800b00240024085801204e2018c0090061000e4b38002810700240704081801245aa03fc009171101f6423800280f700242144079801223ca03bc009242d01d60ef800280e71e8400140718d0a000a037c67f000501b6357800280d719a400140698cca000a033c00911e901960048b1e80c7002458b405f8012295a02dc5a700050166004829880af00244bb40558d06000a029c647000501460048aa0809f0024599404d80122cda025c00915bd012600482f4808f00944824043a412000a020c0a9072500f601e8e1902663f1201ecfc5025204bc7848ed501d20004595403b801203840c54039801207641d080e10532332a011c00903b20e8407082991e8d0076004801d136a06944be401d937a00744ca80390d1a3f444a78023007500e60018039003a26544de85df0d5e253c01d811b074200f409b81b8807b000c3578039137a00744ca894f0076046c1d08933029e270a01cc009000600e449989c3137a00744ca85df138e194c0c98585007900e64de801d0072253a00ec9bd003a253a01dc03b119900f60a0818e807700ec2ef837f08350076004897d003a066c466401d8bb2007400186af019a25ac0009099134100764da800113422c843468fd11772056c0a6801c8073265401c803b8002268201cc1370bbe16fa01bc061005500d60008b8b150a2edc013813d0a0649da008c1890bb60042019c0611b9900965c98025171600cc34680e28067048c001402984a2015a012c009033e2c7a00cc0011725005e4198002802b069c86140098012000a008c02918ad000e0008035000600440444003800604fc05b8dac8007000c00c8041002a009409f8016804b000c08280528007000c00c8039008204fc6d68afb00e6032c26880f68033004401b80950232022200ac10500d9000e0018035002a029c09f8dad0065000e090801500b600d409f8025019601dc00181070cae1b7c3a486990e5e3a8c8bf862d00de12bc0984003806a195c09f802501961a643978077020e1b7c3a4803b0bce3a8c8ec80030c5a0dd40988027009e11d400c40038e5e009400a819f000500ee09f801500ee004401a865500a21a2c34c872f00b645fc0444015827e01dc01d8037002a022401a8119012900ee0128089213200d2019c0110131000e001807a804b089401e809d00a204c432986db0e1214ec01a888f0129004600a80108047056c0b1814d018100760bb8180803305dc21a4011802200d404a846d0261004605b8001804600cc475801100d200043ce8c9e800300640198023002201a41288001193e1acc02184f907ad00060118001006606840404011804600cc00885b10039006664f801100460bf45708033092206ac72785a8800300040268023022e00640904001809600ec00085e9085a009425d40018922000425a402581fa008c098801101d600dc023862301f1000601d804b084a10bc011804d0066004402a8c9f000202ec04182fb00923e440124055809a008c096404d809600ec0118033002201a40268ae101f610bc8408b25063e05e41f581011aa5013601180690241012e025802301fe327c07e803301b604c2025c03b0066008c008847d1636017c000404781d601ac01a4043806615da01dc03b004600cc2d8403b804600440814033993e00442488e4f0046024c43880bd022a04c42d589c10a72008c0988653020207642a98ce5208d008e64f86670baa00460088c9f00462b840558109009600240218491006616140329209101606d40eb8299124617ec00d87971e9500ce0088043006627640118009149e00ec357894905122b8441992290cde45d464f80ab09220a642b1806300a900ee00880230012039c019c01100460024021803300760a64491879703b23d2201dc02315c2010c01980090076076409d87970a1500ee01980670cde12440218047193e008c57080ab0096042402680590022002414c89230f2e3cf433f805500e2202c01d40678922010c64f802315c202ac02581090066013402c801115ca002407e86a50376015440585ad10e2282c3cb880c80c7202c76f85ac807716b443885ea802312440118ae1193e00ec29b80650cde004429d80ab00c6016454840658cde16143d086810d360152031c03b0c56327c07e82bb0e561c243378491007614dc008853b00462b841ba8c9f0086016497187f10ab100ee01984910086327c0118ae106ea012c05581090076013402c8a490bb20e843e240598212012c337804309220aac0eb82351ade0e1c06486a31005013691381d704b900ee64f8ae10922010c1ba80ab01fa01643a985d9007605340318585027a161c0a18fd10099018e6ed8551148a24aa02cc491193e2b8402580fd0cde02ac3a9803b02b2060403a85ce80771a345708375008612442ec803b0b0a04f42c38143009b251449b403b8ca6157a019c02315c219bc3579175106600cc76f8d668067010c01186af193e05ec0848ae10cde012c2488871095a0e241b286c700fe07d40f080648047018c0118ae0804b040447585b11ea1008e24890d3008600944898c9f0216) (q (ReplayFast.packedGroup 5 0x1614013924c801300f42c2800f000e00740e5800900022e2c0d0802c8013009c93b4007803a0004002803d0b0a013c2ec801700ca005400781cb0036009c02d801f019a012c042811b00b2076400480071e8d007e000803d009e019400d802700b600540078067020e11b200dc001009e176401e8585001e072c2ac87b50e5e4abc03240178002013c01e858500ca005c013800f24f2007200bc001007a16140328015001e016c00e80d300c5005600f804f003e00fc018819b001e0074010801f123e0014160855b00ea2ba401e8015036217ec00d8025002e047a012c005015209f43024021803e28bc0418059007a007400781c303b23d1c0998034800b001401e401f801e060c00e400f801e007200ac5ad0079003e545803d002a003c02d80390742053c546400f803e009c02f8015004a00f42c28023074227840a5819d001d007e0008a76802b007c01e801500b6017c5468dc30f5a1f240aa85ef152208943748a4a803f000401e800514ee0dfc535801f002a016c54685390bb2010c2c28653005e008475e8a9111c2070403d401f8d1e007c52540218bb200f400285850ca6017c66b8463033e0082017c68b0bde1f3200ac001002a009c53b40158002176453b803d000a161403081a3002a00bc0ab80411c4d00560008a77021e439463d8818801f069c00a8ff3001d011602d803c80870a3c02f403d8002012401e810500ca010c0d280448093010c024403d807a017c01e81a500862a12024ca85034a017a01ec03d00860074236803f834a2eda01ec01d08da013a01dc0f70c4a189c81440359bce0b2c0bf813b1ce23d1479f83811e8100160378004806301240024025851a0a3c49340179bbe046c505400d804a2432004c031126e0a3402b4005803a00240468005000201cc2c2800d151a2e545e181cb08da129c93b400d802e000404984d114ee060c5c940058012001404680771a8e00746c480b5151a0e445e14009800a005c01a807f0111001600e800500d201c402d80530d4601b401a800100120a3c0d0804f00ca00f4013818d059a022c7db4009800a01c402d806900a601b40008035003a3e6468a818d001100160398585000a2a34026801d17860a3c2ec8d150f95001601d801d1b1200340f38005015e00fc02e805100d6014c35186a50e6900fe00e8d89000a09ec04740059b12007400681e7007e0154035800508c100fe00e800d03ce00fc02e85ad07b600f4028806b00fa014c5b08001012611a4043805f051e149c7cc40878b0a0074043804f0bb205f2043c03b07b20f6c02e801d051e00ac7cc8f9517262ddc253827d1282044c76540519486) (ReplayFast.packedGroup 3 0xc0228015001e001c5e18009000a00042ec803a800b003c0038bc30012001400585d9003a008c0e5800d00262df2003c133000b001c001801d008a003c00a802b1785000e007801d0006188c01c800501be2ba2001c00300320414007400380360074001800f000e195c00883d3145e2ddc0068017012202e404083e68037003c1c8801c8033003c003801d006e0062002c00500510006000865e802f0014086400d800a02a2004c0011729000e000803d001200740068845021e01e40018032801b000400481a3008d002600280010012001c007801d0a6a118c00681cb007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31605 : (runProg 6 (evenMask 217) (s31605,get4 s31605 0) p31605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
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
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h85 h90 h99 h107 h108 h110 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s31605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4098 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5248,Z969,Z969⟩,⟨Z1911,Z5996,Z1911,Z1911⟩,⟨(R (R Z2875 u120 120) u127 127),Z6813,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z284,(R (R Z4551 u63 63) u127 127),Z284,Z284⟩,⟨(R u71 Z1175 71),(R Z5399 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),Z6168,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3118 u108 108),(R (R Z6997 u28 28) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u12 Z452 12),Z5007,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1447,Z5577,Z1447,Z1447⟩,⟨(R Z2346 u110 110),Z6430,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3489,Z7240,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5128 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1734,(R (R Z5749 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2664 u99 99),(R (R Z6638 u99 99) u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3696,(R Z7612 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1054 85),(R (R Z5291 u63 63) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1949 u46 46),Z6030,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2941 57),Z6854,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4679 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5442 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6226,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z7054,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z5050 u63 63) u127 127),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u126 Z1546 126),Z5625,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3548,Z7348,Z3548,Z3548⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R Z1787 u43 43),Z5821,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2684 56),Z6682,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3757,(R Z7708 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R Z5321 u90 90) u114 114),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u7 Z1981 7),Z6079,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4911 u84 84),Z334,Z334⟩,⟨Z1341,(R Z5488 u114 114),Z1341,Z1341⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6288,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨Z625,(R (R Z5075 u84 84) u90 90),Z625,Z625⟩,⟨(R Z1604 u127 127),Z5661,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2544 121),(R Z6550 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3608,(R Z7515 u99 99),Z3608,Z3608⟩⟩,⟨⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨Z1829,(R Z5855 u114 114),Z1829,Z1829⟩,⟨(R u85 Z2752 85),Z6735,(R u85 Z2752 85),(R u85 Z2752 85)⟩,⟨Z3806,(R (R Z7753 u28 28) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4382,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1129,(R Z5359 u90 90),Z1129,Z1129⟩,⟨(R Z2024 u99 99),Z6126,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,Z5517,Z1379,Z1379⟩,⟨(R Z2263 u43 43),Z6392,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3385,(R Z7148 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z653 16),(R Z5100 u84 84),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1659,(R (R Z5704 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2623,Z6594,Z2623,Z2623⟩,⟨Z3649,Z7566,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5956,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2790 62),Z6773,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7812 u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4123 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R (R Z5257 u63 63) u127 127),Z976,Z976⟩,⟨(R Z1920 u69 69),(R Z6004 u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u56 Z2884 56),Z6817,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z289,Z4582,Z289,Z289⟩,⟨Z1193,(R (R Z5406 u90 90) u114 114),Z1193,Z1193⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨Z3124,Z7007,Z3124,Z3124⟩⟩,⟨⟨Z473,Z5017,Z473,Z473⟩,⟨(R (R Z1472 u21 21) u30 30),Z5588,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2423 u43 43),Z6440,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨Z2668,(R Z6648 u99 99),Z2668,Z2668⟩,⟨Z3712,Z7625,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1062 85),(R (R Z5297 u63 63) u127 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1954,Z6040,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6861,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4702,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),Z5459,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2157 u46 46),Z6244,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3206 126),Z7063,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z5058 u84 84),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R Z1577 u63 63),Z5634,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6518 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3566,Z7390,Z3566,Z3566⟩⟩,⟨⟨Z811,(R Z5168 u84 84),Z811,Z811⟩,⟨(R Z1791 u43 43),Z5830,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6698 u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3763,(R Z7723 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4290 u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1105 85),(R Z5336 u90 90),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1990 7),Z6084,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4916 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,(R Z5495 u114 114),Z1359,Z1359⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6358,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩,⟨⟨Z631,(R (R (R Z5082 u84 84) u90 90) u114 114),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5670,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6560 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z7520,Z3613,Z3613⟩⟩,⟨⟨Z878,(R (R (R Z5192 u63 63) u84 84) u127 127),Z878,Z878⟩,⟨Z1834,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1834,Z1834⟩,⟨(R u85 Z2761 85),(R Z6741 u99 99),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3827,(R (R Z7764 u28 28) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4407,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5368 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),Z6136,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4969,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5531 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2313,Z6400,Z2313,Z2313⟩,⟨Z3441,Z7164,Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5111 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6602 u99 99),Z2635,Z2635⟩,⟨Z3661,Z7586,Z3661,Z3661⟩⟩,⟨⟨Z932,Z5214,Z932,Z932⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3874,(R Z7825 u99 99),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4149 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z5266,Z983,Z983⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u56 Z2897 56),(R Z6835 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z293,Z4635,Z293,Z293⟩,⟨(R u56 Z1201 56),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7032 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5034,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u85 Z1487 85),Z5598,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u107 Z2428 107),Z6448,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3515,Z7270,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z746 71),(R Z5143 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R Z5777 u114 114),Z1756,Z1756⟩,⟨(R u56 Z2673 56),Z6656,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3733,Z7630,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5305,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u121 Z2949 121),(R Z6874 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4717 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5467 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),Z6264,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3303 126),Z7087,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5065 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1582,(R Z5641 u114 114),Z1582,Z1582⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6530,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3572,(R Z7494 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5174 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1821,(R (R Z5837 u63 63) u127 127),Z1821,Z1821⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6712,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3780,(R Z7736 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1110 85),(R Z5347 u90 90),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u7 Z1996 7),Z6098,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6896,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4931 u114 114),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1365 u28 28),(R (R Z5502 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2255 12),Z6368,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3359,(R Z7124 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z641,(R Z5088 u84 84),Z641,Z641⟩,⟨Z1641,(R Z5687 u114 114),Z1641,Z1641⟩,⟨Z2581,Z6572,Z2581,Z2581⟩,⟨Z3620,(R Z7529 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z884,(R Z5196 u90 90),Z884,Z884⟩,⟨Z1838,Z5902,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6750,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3833,Z7788,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4465 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5377 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R Z6144 u99 99),Z2058,Z2058⟩,⟨Z3071,Z6948,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4983,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5544,Z1393,Z1393⟩,⟨(R Z2320 u46 46),(R Z6412 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3449,(R Z7184 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5117 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5738 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z6614 u108 108),Z2646,Z2646⟩,⟨Z3671,(R Z7591 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z942,(R (R Z5221 u63 63) u127 127),Z942,Z942⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R u56 Z2828 56),(R Z6802 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3878,(R Z7843 u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4166 u84 84) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z994 u28 28),Z5275,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1934,Z6022,Z1934,Z1934⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6843 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R Z297 u69 69),Z4659,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5426,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6214,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7043 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5041 u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 Z1535 126),(R (R Z5607 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),Z6500,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3533,(R Z7283 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R (R Z5151 u84 84) u114 114),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨(R Z1762 u114 114),(R (R Z5785 u63 63) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2680,Z6666,Z2680,Z2680⟩,⟨Z3739,(R (R Z7693 u28 28) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4239,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5312 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z6068,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2953 121),Z6881,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4904 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5472 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2187 u110 110),Z6276,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3318,Z7093,Z3318,Z3318⟩⟩,⟨⟨Z609,(R Z5069 u84 84),Z609,Z609⟩,⟨Z1600,Z5648,Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7499,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5179 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5846 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2740,Z6725,Z2740,Z2740⟩,⟨Z3787,(R Z7746 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4346 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5352 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6108,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6900,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4942 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z5510,Z1373,Z1373⟩,⟨Z2259,Z6380,Z2259,Z2259⟩,⟨Z3378,Z7143,Z3378,Z3378⟩⟩,⟨⟨(R Z649 u69 69),(R Z5095 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1655 u80 80),(R (R (R Z5697 u63 63) u114 114) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2586,Z6584,Z2586,Z2586⟩,⟨Z3642,Z7559,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5202 u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1860,Z5930,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6756,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3860,(R (R Z7799 u99 99) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4510 u63 63) u127 127),Z268,Z268⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5393 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2071,(R Z6154 u108 108),Z2071,Z2071⟩,⟨(R (R Z3097 u28 28) u64 64),Z6986,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4989,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5565 u63 63) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,(R Z6422 u99 99),Z2339,Z2339⟩,⟨Z3469,Z7216,Z3469,Z3469⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5123 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R Z2660 u99 99),Z6628,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3679,(R Z7595 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R Z964 u84 84),(R Z5241 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,Z5988,Z1902,Z1902⟩,⟨Z2864,Z6807,Z2864,Z2864⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5250,Z971,Z971⟩,⟨Z1914,Z5998,Z1914,Z1914⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6814 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z286,Z4563,Z286,Z286⟩,⟨Z1182,(R Z5401 u90 90),Z1182,Z1182⟩,⟨(R Z2080 u120 120),Z6172,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3120 u108 108),(R Z6998 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5011 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1459,(R (R Z5580 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2347,Z6432,Z2347,Z2347⟩,⟨Z3498,(R Z7241 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5132 u84 84) u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1735,(R (R Z5752 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2665 u99 99),(R (R Z6640 u99 99) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3707,Z7621,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1056 85),(R Z5292 u114 114),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1950 u46 46),Z6032,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2942 57),(R Z6856 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4686 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1235,Z5450,Z1235,Z1235⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,⟨(R u126 Z3201 126),Z7055,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5053 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1553,Z5630,Z1553,Z1553⟩,⟨(R u16 Z2461 16),Z6512,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3550,(R Z7357 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5165 u84 84),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1788,(R (R Z5822 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u56 Z2685 56),Z6686,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3759,(R Z7713 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4266 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u7 Z1984 7),Z6080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4913 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,Z5490,Z1352,Z1352⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6292,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3328,(R Z7100 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z626,(R (R Z5078 u84 84) u90 90),Z626,Z626⟩,⟨(R Z1605 u127 127),(R (R Z5662 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6552 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7516,Z3609,Z3609⟩⟩,⟨⟨Z875,(R (R (R Z5186 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨Z1830,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1830,Z1830⟩,⟨(R u85 Z2755 85),Z6737,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3818,(R Z7758 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z164,Z4383,Z164,Z164⟩,⟨(R u7 Z1135 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4960 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨Z3386,(R Z7153 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u1 Z1663 1),(R (R Z5707 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z6595,Z2626,Z2626⟩,⟨Z3651,(R Z7578 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z917,Z5208,Z917,Z917⟩,⟨(R (R Z1869 u99 99) u108 108),Z5958,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2792 62),(R Z6775 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3866,(R Z7821 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4126 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,(R Z5262 u114 114),Z977,Z977⟩,⟨(R Z1921 u69 69),Z6006,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u56 Z2885 56),(R Z6829 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z290,(R (R Z4587 u63 63) u127 127),Z290,Z290⟩,⟨(R u56 Z1195 56),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7012 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z484,Z5019,Z484,Z484⟩,⟨(R u85 Z1475 85),(R Z5592 u114 114),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2425 u63 63),Z6442,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,(R (R Z7253 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R Z5138 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R (R Z5773 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2670,(R Z6650 u99 99),Z2670,Z2670⟩,⟨Z3713,(R Z7627 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1064 85),(R Z5299 u114 114),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6864 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4706 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5460,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6252,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3208 126),(R Z7064 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5059 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1579 u63 63),(R (R Z5637 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2488,Z6524,Z2488,Z2488⟩,⟨Z3568,Z7391,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z5170 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5831 u63 63) u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6700 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3775,(R Z7727 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4294 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1106 85),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u7 Z1992 7),(R Z6086 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4919 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1360,(R Z5497 u114 114),Z1360,Z1360⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6359,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3352,(R Z7118 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z632,(R (R Z5084 u84 84) u90 90),Z632,Z632⟩,⟨Z1633,(R (R Z5671 u63 63) u127 127),Z1633,Z1633⟩,⟨(R Z2556 u114 114),(R Z6562 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3615,Z7521,Z3615,Z3615⟩⟩,⟨⟨Z879,(R Z5193 u90 90),Z879,Z879⟩,⟨Z1835,(R (R Z5868 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u85 Z2764 85),Z6743,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3828,(R (R Z7765 u28 28) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4419 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),Z6138,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6927,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4977,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5536 u114 114),Z1389,Z1389⟩,⟨(R Z2316 u46 46),Z6406,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,Z7165,Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R (R Z5114 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5732 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z6604 u99 99),Z2640,Z2640⟩,⟨Z3663,(R Z7588 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z938,(R Z5216 u114 114),Z938,Z938⟩,⟨Z1885,Z5964,Z1885,Z1885⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6799 u99 99),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3875,(R (R Z7828 u99 99) u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z5270,Z986,Z986⟩,⟨Z1925,(R Z6014 u108 108),Z1925,Z1925⟩,⟨(R (R u56 Z2899 56) u64 64),Z6837,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4646 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1203,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z6200,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7039,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5035 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u85 Z1490 85),Z5601,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2429,(R Z6494 u28 28),Z2429,Z2429⟩,⟨Z3527,(R Z7273 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),(R Z5146 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u114 114),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2677 56),(R Z6658 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3735,Z7632,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5306 u63 63) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z6876,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4719 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5468,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z6268 u99 99),Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R Z7088 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z5066 u84 84),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1584,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1584,Z1584⟩,⟨(R (R Z2504 u80 80) u110 110),Z6532,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3574,Z7496,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z5176 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5838 u114 114),Z1822,Z1822⟩,⟨Z2719,Z6713,Z2719,Z2719⟩,⟨Z3782,(R (R Z7737 u28 28) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1112 85),(R Z5348 u90 90),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u7 Z1997 7),Z6100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4935,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1369,(R (R Z5505 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2256,Z6370,Z2256,Z2256⟩,⟨Z3372,(R Z7128 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z644,(R Z5091 u84 84),Z644,Z644⟩,⟨Z1643,Z5691,Z1643,Z1643⟩,⟨Z2582,(R Z6576 u99 99),Z2582,Z2582⟩,⟨Z3632,Z7537,Z3632,Z3632⟩⟩,⟨⟨Z885,(R Z5198 u90 90),Z885,Z885⟩,⟨Z1844,Z5910,Z1844,Z1844⟩,⟨(R u62 Z2777 62),Z6751,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3840,(R Z7791 u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5378 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z6146,Z2061,Z2061⟩,⟨(R Z3092 u64 64),(R Z6949 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4985 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5545 u114 114),Z1427,Z1427⟩,⟨Z2332,Z6416,Z2332,Z2332⟩,⟨Z3454,Z7204,Z3454,Z3454⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5119 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1706 u99 99),(R Z5739 u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2648,Z6620,Z2648,Z2648⟩,⟨Z3674,(R Z7592 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z943,(R Z5229 u114 114),Z943,Z943⟩,⟨Z1898,Z5978,Z1898,Z1898⟩,⟨(R u56 Z2829 56),Z6803,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3879,(R Z7844 u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4171 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z996 u28 28),(R (R Z5276 u63 63) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨(R u57 Z2938 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4670 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5430 u63 63) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6216,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7046 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5042 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1536 126),Z5613,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2438 107),Z6502,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3534,Z7285,Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5152 u84 84),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1763 u114 114),(R (R Z5788 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2681,Z6670,Z2681,Z2681⟩,⟨Z3741,(R Z7695 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5313 u90 90),Z1088,Z1088⟩,⟨(R Z1975 u110 110),Z6071,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),Z6883,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4905 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5483,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6280 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3319,Z7094,Z3319,Z3319⟩⟩,⟨⟨Z612,(R Z5071 u84 84),Z612,Z612⟩,⟨(R Z1601 u127 127),(R (R Z5649 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7500,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5181 u84 84) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R (R Z5849 u63 63) u127 127),Z1826,Z1826⟩,⟨(R Z2741 u21 21),Z6731,(R Z2741 u21 21),(R Z2741 u21 21)⟩,⟨Z3801,(R (R Z7749 u28 28) u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4366 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5353 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6906,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4946 u90 90) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1374,Z5511,Z1374,Z1374⟩,⟨(R u12 Z2260 12),Z6382,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3380,(R Z7145 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5096 u84 84) u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1656 u80 80),Z5700,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2613,(R Z6586 u108 108),Z2613,Z2613⟩,⟨Z3644,(R Z7561 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5203 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1863,Z5942,Z1863,Z1863⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6757 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3861,(R Z7801 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4511 u63 63) u127 127),Z269,Z269⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5395 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2074,(R Z6155 u108 108),Z2074,Z2074⟩,⟨Z3102,Z6990,Z3102,Z3102⟩⟩,⟨⟨Z436,(R (R Z4990 u63 63) u127 127),Z436,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5571 u63 63) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u110 110),(R Z6424 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z5125 u84 84),Z705,Z705⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨Z2661,(R Z6632 u99 99),Z2661,Z2661⟩,⟨Z3689,(R Z7596 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z966 u84 84),Z5242,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,(R Z5990 u28 28),Z1903,Z1903⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6808 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4119 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5251,Z973,Z973⟩,⟨Z1918,Z6000,Z1918,Z1918⟩,⟨(R Z2877 u127 127),Z6815,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z287,Z4570,Z287,Z287⟩,⟨(R u56 Z1189 56),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2081 u120 120),Z6178,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3121 u108 108),(R Z6999 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5015 u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5583 u63 63) u127 127),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2401,(R Z6434 u108 108),Z2401,Z2401⟩,⟨Z3500,Z7243,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z5133 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R (R Z5767 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2666,(R Z6644 u99 99),Z2666,Z2666⟩,⟨Z3708,Z7622,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4190 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1058 85),Z5294,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨(R u57 Z2943 57),Z6858,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z6232,Z2145,Z2145⟩,⟨(R u126 Z3203 126),Z7060,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5056 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1554,(R (R Z5631 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u16 Z2463 16),Z6514,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3563,Z7383,Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5166 u84 84) u114 114),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1789 u43 43),(R Z5824 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2686,Z6688,Z2686,Z2686⟩,⟨Z3760,(R (R Z7714 u99 99) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5332 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),Z6082,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6890,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4914 u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1353,(R (R Z5493 u63 63) u127 127),Z1353,Z1353⟩,⟨(R (R u107 Z2238 107) u108 108),Z6350,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3335,Z7102,Z3335,Z3335⟩⟩,⟨⟨Z628,(R (R Z5080 u84 84) u90 90),Z628,Z628⟩,⟨Z1606,(R Z5666 u114 114),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7517,Z3610,Z3610⟩⟩,⟨⟨Z876,(R Z5188 u84 84),Z876,Z876⟩,⟨Z1831,(R Z5858 u114 114),Z1831,Z1831⟩,⟨Z2757,(R Z6738 u28 28),Z2757,Z2757⟩,⟨Z3823,(R (R Z7759 u28 28) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4391,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5363 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R Z6130 u28 28),Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6924,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4961,Z387,Z387⟩,⟨Z1384,(R (R Z5520 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2308,Z6395,Z2308,Z2308⟩,⟨Z3388,Z7158,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z5105 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,Z6596,Z2631,Z2631⟩,⟨Z3653,(R Z7581 u99 99),Z3653,Z3653⟩⟩,⟨⟨Z922,Z5211,Z922,Z922⟩,⟨Z1871,Z5959,Z1871,Z1871⟩,⟨(R u126 Z2806 126),Z6793,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3868,(R Z7822 u99 99),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4138 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z5263,Z980,Z980⟩,⟨(R Z1922 u69 69),Z6008,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u56 Z2888 56),(R Z6832 u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z291,Z4623,Z291,Z291⟩,⟨(R u56 Z1197 56),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),Z6190,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7023 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5020 u63 63) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u85 Z1484 85),Z5594,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6444,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3509,(R Z7255 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z742 71),(R Z5140 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R Z5774 u114 114),Z1751,Z1751⟩,⟨(R u56 Z2671 56),(R Z6652 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3715,(R Z7628 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1067 85),(R Z5301 u114 114),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1962,Z6050,Z1962,Z1962⟩,⟨(R u57 Z2947 57),(R (R Z6865 u99 99) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4707 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2160,(R Z6256 u28 28),Z2160,Z2160⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7082,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z5060 u84 84),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1580,(R Z5638 u114 114),Z1580,Z1580⟩,⟨(R (R Z2501 u108 108) u110 110),Z6526,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3569,Z7490,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z5833,Z1819,Z1819⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6708,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3776,(R Z7728 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4306 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1108 85),(R Z5342 u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1993 7),Z6092,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6894 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z6360,Z2253,Z2253⟩,⟨Z3353,Z7120,Z3353,Z3353⟩⟩,⟨⟨Z635,(R (R Z5086 u84 84) u90 90),Z635,Z635⟩,⟨Z1637,Z5683,Z1637,Z1637⟩,⟨Z2561,(R Z6563 u28 28),Z2561,Z2561⟩,⟨Z3617,(R Z7526 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z880,(R Z5194 u90 90),Z880,Z880⟩,⟨Z1836,(R (R Z5871 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2766,(R Z6744 u108 108),Z2766,Z2766⟩,⟨Z3829,(R Z7768 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4427,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5375 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z6140,Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z6928 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4978 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5540,Z1391,Z1391⟩,⟨(R Z2318 u46 46),Z6408,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,(R Z7167 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z684,(R Z5115 u84 84),Z684,Z684⟩,⟨(R u65 Z1695 65),Z5733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6610,Z2643,Z2643⟩,⟨Z3665,(R Z7589 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z940,Z5218,Z940,Z940⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨Z2825,Z6800,Z2825,Z2825⟩,⟨Z3876,Z7835,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5271 u114 114),Z989,Z989⟩,⟨Z1928,(R Z6016 u108 108),Z1928,Z1928⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6839 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4647 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1210,Z5418,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z6208 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7040,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5036 u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1496,(R Z5602 u114 114),Z1496,Z1496⟩,⟨Z2431,(R Z6495 u28 28),Z2431,Z2431⟩,⟨Z3530,(R (R Z7274 u99 99) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R (R Z5782 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u56 Z2678 56),(R Z6660 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3737,(R Z7689 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4230 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5308,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1971 u110 110),(R Z6062 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2951 121),Z6877,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4730 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5469,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6271,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7090,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R (R Z5067 u84 84) u114 114),Z599,Z599⟩,⟨Z1585,Z5643,Z1585,Z1585⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6534 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3589,(R Z7497 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5841 u114 114),Z1823,Z1823⟩,⟨Z2722,Z6715,Z2722,Z2722⟩,⟨Z3783,(R Z7739 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4326,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5350 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6102,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6898,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4936 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R (R Z5508 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u12 Z2257 12),(R Z6374 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3373,(R Z7132 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z646 u69 69),(R Z5092 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1650,(R (R Z5692 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2584,Z6580,Z2584,Z2584⟩,⟨Z3633,(R Z7542 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z887,(R Z5200 u90 90),Z887,Z887⟩,⟨Z1856,(R Z5915 u28 28),Z1856,Z1856⟩,⟨(R u62 Z2780 62),Z6753,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,Z7796,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,Z4474,Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5380 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4986,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5549,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3455,(R Z7205 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5121 u84 84) u114 114),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1712,(R Z5741 u114 114),Z1712,Z1712⟩,⟨Z2652,Z6622,Z2652,Z2652⟩,⟨Z3675,(R (R Z7593 u28 28) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z958,Z5231,Z958,Z958⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨(R Z2851 u63 63),Z6804,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3881,Z7848,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4175 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1051 85),Z5288,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1945 u46 46),Z6026,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2939 57),(R Z6846 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4671 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),Z5431,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6220 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7049 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z5045 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),(R Z6506 u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,(R Z7287 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5153 u84 84),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1764 u114 114),(R Z5817 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2682,Z6672,Z2682,Z2682⟩,⟨Z3754,(R Z7696 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4251 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z5319 u90 90),Z1095,Z1095⟩,⟨(R Z1976 u110 110),(R Z6074 u99 99),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4906 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),Z5486,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2228 107),Z6284,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨Z615,(R (R (R Z5072 u63 63) u84 84) u127 127),Z615,Z615⟩,⟨(R Z1602 u127 127),(R (R Z5652 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2515 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,(R Z7512 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1827,(R (R Z5852 u63 63) u127 127),Z1827,Z1827⟩,⟨(R Z2744 u21 21),Z6732,(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3803,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,Z4371,Z141,Z141⟩,⟨Z1121,(R Z5355 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6913 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4947 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z5515 u114 114),Z1375,Z1375⟩,⟨(R u12 Z2261 12),Z6384,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u69 69),(R Z5097 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1657 u80 80),(R (R Z5701 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2619,(R Z6588 u108 108),Z2619,Z2619⟩,⟨Z3645,(R Z7562 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5204 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5947,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6760 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3862,(R Z7808 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z270,(R Z4530 u114 114),Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),Z6162,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3104,(R Z6993 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z440,Z4994,Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5573 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u110 110),Z6426,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3473,Z7221,Z3473,Z3473⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1726,(R (R Z5746 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2662 u99 99),(R Z6634 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3690,Z7603,Z3690,Z3690⟩⟩,⟨⟨(R Z967 u84 84),Z5245,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,(R Z5992 u28 28),Z1905,Z1905⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6811 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4122 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,Z5254,Z974,Z974⟩,⟨(R Z1919 u69 69),(R Z6002 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 Z2882 56),Z6816,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z288,Z4575,Z288,Z288⟩,⟨(R u56 Z1191 56),(R (R Z5403 u90 90) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2082 u120 120),Z6180,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3123 u108 108),Z7003,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R Z5586 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,(R Z6436 u108 108),Z2403,Z2403⟩,⟨Z3501,(R Z7244 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R Z5136 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z5768 u114 114),Z1740,Z1740⟩,⟨(R u56 Z2667 56),(R Z6646 u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3710,(R Z7623 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,Z4199,Z35,Z35⟩,⟨(R u85 Z1060 85),Z5296,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1953,Z6039,Z1953,Z1953⟩,⟨(R u57 Z2944 57),(R Z6859 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R Z5458 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R Z7061 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R Z5057 u84 84) u90 90),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1574,(R Z5632 u114 114),Z1574,Z1574⟩,⟨(R u16 Z2472 16),Z6516,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3564,(R Z7384 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z782 16),(R Z5167 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1790 u43 43),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2700,(R Z6694 u108 108),Z2700,Z2700⟩,⟨Z3762,(R Z7715 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4286 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1103 85),(R Z5335 u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1987 7),Z6083,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z6891 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4915 u84 84) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5494 u114 114),Z1358,Z1358⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6352,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3337,(R Z7103 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z629,(R (R Z5081 u84 84) u90 90),Z629,Z629⟩,⟨(R u16 Z1614 16),Z5668,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2550 121),(R (R Z6555 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,(R Z7518 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z877,(R (R (R Z5189 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1833,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1833,Z1833⟩,⟨(R u85 Z2758 85),Z6740,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3824,(R Z7761 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4399 u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R (R Z5367 u90 90) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2042 56),(R Z6132 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6925 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4965 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z5521,Z1386,Z1386⟩,⟨Z2310,Z6398,Z2310,Z2310⟩,⟨Z3390,(R Z7163 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z5109 u84 84) u114 114),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,⟨Z3658,(R Z7584 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z926,Z5212,Z926,Z926⟩,⟨Z1876,Z5960,Z1876,Z1876⟩,⟨(R u126 Z2807 126),Z6795,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3873,(R (R Z7823 u99 99) u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4147 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5264,Z982,Z982⟩,⟨(R Z1923 u69 69),Z6010,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u56 Z2891 56),Z6833,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z292,(R Z4627 u114 114),Z292,Z292⟩,⟨(R u56 Z1200 56),(R Z5413 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2102 57),Z6192,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7031 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5031,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5597 u63 63) u127 127),Z1485,Z1485⟩,⟨(R (R Z2427 u43 43) u63 63),Z6446,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3512,(R Z7265 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5142 u84 84) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z5775 u114 114),Z1753,Z1753⟩,⟨(R u56 Z2672 56),Z6654,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3725,(R Z7629 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4223,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1963,Z6052,Z1963,Z1963⟩,⟨(R u57 Z2948 57),(R Z6867 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4714,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5466,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),Z6260,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3302 126),Z7084,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z5063 u84 84),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1581,(R Z5639 u114 114),Z1581,Z1581⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6527,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5172 u84 84) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5834 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R Z2716 u84 84) u114 114),Z6710,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3778,(R (R Z7734 u28 28) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4309 u63 63) u90 90) u127 127),Z88,Z88⟩,⟨(R u85 Z1109 85),(R (R Z5346 u90 90) u114 114),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u7 Z1995 7),Z6094,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z6895,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4921 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5499,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩,⟨⟨Z638,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z638,Z638⟩,⟨Z1639,(R (R Z5686 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2579,(R Z6568 u28 28),Z2579,Z2579⟩,⟨Z3619,(R (R Z7527 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z882,(R Z5195 u90 90),Z882,Z882⟩,⟨Z1837,Z5878,Z1837,Z1837⟩,⟨Z2772,Z6746,Z2772,Z2772⟩,⟨Z3830,(R Z7787 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4431,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5376 u90 90) u114 114),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2057,(R Z6142 u99 99),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6931,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4981,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5541 u63 63) u127 127),Z1392,Z1392⟩,⟨(R Z2319 u46 46),(R Z6410 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,(R Z7168 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z5116 u84 84),Z695,Z695⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,Z6611,Z2644,Z2644⟩,⟨Z3670,(R (R Z7590 u28 28) u99 99),Z3670,Z3670⟩⟩,⟨⟨Z941,Z5220,Z941,Z941⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R u56 Z2826 56),Z6801,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3877,Z7842,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4163 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z992 u28 28),Z5273,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z6841 u28 28) u99 99),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4651 u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1222,(R Z5425 u114 114),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z7042,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,Z5040,Z493,Z493⟩,⟨(R u126 Z1530 126),Z5603,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2432 107),Z6498,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R Z7275 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R Z5149 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u114 114),Z5784,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2679 56),Z6664,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3738,(R (R Z7690 u28 28) u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4231 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5309 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1972 u110 110),(R Z6064 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6879 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4731 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u90 90),Z5471,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6272,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3317,(R Z7091 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z606,(R Z5068 u84 84),Z606,Z606⟩,⟨Z1591,(R (R Z5646 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z3591,Z7498,Z3591,Z3591⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5178 u84 84) u114 114),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1824,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1824,Z1824⟩,⟨Z2731,(R Z6721 u28 28),Z2731,Z2731⟩,⟨Z3784,(R (R Z7744 u28 28) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4330,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6104,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6899,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4937 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z5509,Z1372,Z1372⟩,⟨(R u12 Z2258 12),(R Z6376 u99 99),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3375,(R Z7135 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z647 u69 69),(R Z5094 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1653 u80 80),(R Z5696 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2585,Z6582,Z2585,Z2585⟩,⟨Z3635,(R Z7557 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5201 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,(R Z5926 u99 99),Z1857,Z1857⟩,⟨(R u62 Z2781 62),(R Z6754 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,(R Z7798 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,Z4498,Z267,Z267⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2069,Z6150,Z2069,Z2069⟩,⟨(R (R Z3094 u28 28) u64 64),Z6969,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4987,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5550 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z6420,Z2336,Z2336⟩,⟨Z3456,(R Z7211 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z703 u110 110),(R Z5122 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1718,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1718,Z1718⟩,⟨Z2657,Z6626,Z2657,Z2657⟩,⟨Z3677,(R Z7594 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z961,(R (R Z5234 u63 63) u127 127),Z961,Z961⟩,⟨Z1900,Z5986,Z1900,Z1900⟩,⟨Z2863,Z6805,Z2863,Z2863⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4182 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1053 85),Z5290,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1948 u46 46),Z6028,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2940 57),(R Z6847 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4674 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5432,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z7051,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5616 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u127 127),(R Z6508 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3546,(R Z7322 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z774 16),(R Z5155 u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1771,Z5819,Z1771,Z1771⟩,⟨(R u56 Z2683 56),Z6680,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3756,Z7703,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4258 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5320 u90 90),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z1977,(R Z6076 u99 99),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4910 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5487 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),Z6286,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z621,(R (R Z5073 u84 84) u90 90),Z621,Z621⟩,⟨(R Z1603 u127 127),(R Z5657 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),(R Z6548 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7514,Z3596,Z3596⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5183 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1828,(R Z5853 u114 114),Z1828,Z1828⟩,⟨(R u85 Z2749 85),Z6734,(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨Z3805,(R (R Z7752 u28 28) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4375,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1128,(R Z5356 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z6120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6918,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4950 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,Z5516,Z1377,Z1377⟩,⟨(R u12 Z2262 12),(R Z6386 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩,⟨⟨Z652,(R Z5098 u84 84),Z652,Z652⟩,⟨(R Z1658 u80 80),Z5703,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2620,Z6592,Z2620,Z2620⟩,⟨Z3647,Z7564,Z3647,Z3647⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5206 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1867 u99 99),Z5954,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2789 62),Z6762,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,Z7810,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z271,Z4539,Z271,Z271⟩,⟨(R u71 Z1174 71),(R (R Z5397 u90 90) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6164,Z2078,Z2078⟩,⟨Z3115,(R Z6996 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z446,(R (R Z5001 u63 63) u127 127),Z446,Z446⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5576 u63 63) u114 114) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2345 u110 110),Z6428,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3488,(R Z7223 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5127 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1729,Z5748,Z1729,Z1729⟩,⟨(R Z2663 u99 99),(R Z6636 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3691,(R Z7608 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5246 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1908,Z5994,Z1908,Z1908⟩,⟨(R Z2874 u120 120),Z6812,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31605 ok31605)
