import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128649974185995) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 9150611981338590085174) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (node (lf 6308954144) (lf 909828290939273254) (lf 6308954144) (lf 6308954144))) (node (node (lf 900799099506311300) (lf 1117002666804314119) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 9150611993433217990732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 7453160227091591118868) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080077512) (lf 114361558040656) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957257) (lf 1053944574500093976) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 134702523793446) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 7453232285785140805654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 991320)) (node (node (lf 48930482233353) (lf 9150620974244193681436) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 675614716802023432) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 882806692772347936) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195163))) (node (node (node (lf 1335429) (lf 1116978477548142603) (lf 1335429) (lf 1335429)) (node (lf 4362346525) (lf 9150503897146556252218) (lf 4362346525) (lf 4362346525)) (node (lf 112713432342723) (lf 828747003226963980) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442819) (lf 936839987864404006) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017446539126980612) (lf 1035947767908483083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 1103458883646619656) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 7453205263087864905748) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 909834882774548548) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 1117004865827602456) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 134705745100848) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 6125039693076896153626) (lf 13893198023) (lf 13893198023)) (lf 1153055660864929980)) (node (node (lf 120407194820755) (lf 1035922479140831276) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820293658) (lf 7674584199774221926408) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526426865689) (lf 936836689329520672) (lf 66526426865689) (lf 66526426865689)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 100059853537291) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 1117004865827602496) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 1044925282898968588) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041039229124) (lf 8781559999676346351658) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 139275) (lf 837755296490422296) (lf 139275) (lf 139275)) (node (lf 8633913991695816810634) (lf 1103512759717183496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478226456714) (lf 828759098391920660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040911055)) (node (node (lf 1946361877) (lf 8412490002516081475612) (lf 1946361877) (lf 1946361877)) (node (lf 97318457409680) (lf 134705745281094) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 7674611231267590848538) (lf 114912724066449) (lf 114912724066449)) (lf 3293443)) (node (node (lf 17594132365324) (lf 8486457131592242069548) (lf 17594132365324) (lf 17594132365324)) (node (lf 12684992669) (lf 792708307113869320) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1044928583044513828) (lf 122610245066955) (lf 122610245066955)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1116994971498381370) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 9150503904843137646664) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 101164465717260) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526567) (lf 936845485422542896) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433739) (lf 1053936877918584856) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 1103496267982045206) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 8781559987581718446100) (lf 121509793849541) (lf 121509793849541)) (lf 2007251)) (node (node (lf 10256632912558071889926) (lf 1026906483658850332) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3355738132) (lf 5903624711100845686792) (lf 3355738132) (lf 3355738132)) (node (lf 14295916691) (lf 828752502127362080) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 121506572181645) (lf 7822320307239519846454) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 1044943974328483848) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 8781541981979301953572) (lf 1826911) (lf 1826911)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 774704900767711243) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 918836583665762362) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 7231790286609372577804) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 127555698212902) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 1026932871938015243) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 8486484175180238897236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 828747003763834900) (lf 128107132035269) (lf 128107132035269)) (node (lf 60480320978986) (lf 130854232637528) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 9731940489) (lf 119852807749656) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1103496269055787046) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 909828289865531414) (lf 6376005711) (lf 6376005711)) (lf 140754200461496)) (node (node (lf 1269787) (lf 7822239236948668891180) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 6051252706886319079432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967005335) (lf 101165807894560) (lf 14967005335) (lf 14967005335)) (lf 3178785))) (node (node (node (lf 1597575) (lf 94562295316491) (lf 1597575) (lf 1597575)) (node (lf 88521290514576) (lf 9150620990736868098106) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311491) (lf 693631314334793740) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778798148) (lf 792726998811541546) (lf 6778798148) (lf 6778798148))) (node (node (lf 95118293082253) (lf 1117012563684425818) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 1103473177297993736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 6125057704176870785044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 909835982286176326) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1053958868151468056) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 134703463465030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 7674566195271317061658) (lf 16040714439) (lf 16040714439)) (lf 16040845503)) (node (node (lf 8043618172539944263818) (lf 7822320301741961707564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 7305658325498614562824) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426767385) (lf 1071984265401319456) (lf 66526426767385) (lf 66526426767385)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 954863182198259723) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 1053958868151468096) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1044926382410612748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 101166881636400) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 253963) (lf 954848888546885656) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 134702523580428) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 855785094202769428) (lf 44535388921925) (lf 44535388921925)) (lf 901200)) (node (node (lf 83418980732527781374738436) (lf 7822239228152575868956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 450611) (lf 16443572312) (lf 450611) (lf 450611)) (node (lf 114912791199888) (lf 909828290133966874) (lf 114912791199888) (lf 114912791199888)) (lf 3211529)) (node (node (lf 121506840682651) (lf 8486484153190006341676) (lf 121506840682651) (lf 121506840682651)) (node (lf 96111964126363120197550110) (lf 936849886690279432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 7453277329477995986980) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342667))) (node (node (node (lf 581639) (lf 116553870213131) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 8634031099575349706824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 7453367388276404027404) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166999206) (lf 104465953390654) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695879) (lf 954863182198259736) (lf 1695879) (lf 1695879)) (node (lf 130304007577765) (lf 134702523744288) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 7453178242589612261398) (lf 130305886871693) (lf 130305886871693)) (lf 1728691)) (node (node (lf 12282159251) (lf 8043681221830785957916) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 828743704423596040) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 738678305724858400) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 7822338321638029361206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 1044946173351772168) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 8781587017975575740452) (lf 14967070927) (lf 14967070927)) (lf 100064618266648)))) (node (node (node (node (lf 548875) (lf 954848891969896476) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 1053944574500143162) (lf 14966579355) (lf 14966579355)) (node (lf 42336097181701) (lf 666609716570521612) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181459491) (lf 7674728331454972461094) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 3288637449) (lf 9150639019429028773972) (lf 3288637449) (lf 3288637449)) (node (lf 1044949476249747652) (lf 6051252713483388846100) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407546245291) (lf 7674755366246876266558) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715081) (lf 954873077803057176) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1103492970789290026) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 7453340372176197894166) (lf 7449731147) (lf 7449731147)) (lf 2105565)) (node (node (lf 85232590831888008332066826) (lf 7379535393577343860780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513974) (lf 7231844327605877866504) (lf 16644513974) (lf 16644513974)) (node (lf 14899888278) (lf 7453376406470775062560) (lf 14899888278) (lf 14899888278)) (lf 3227943))) (node (node (node (lf 1335443) (lf 954857684640038919) (lf 1335443) (lf 1335443)) (node (lf 10805821584) (lf 981894675969933376) (lf 10805821584) (lf 10805821584)) (node (lf 112713432342661) (lf 6272613637970259607564) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307766132963) (lf 127555698245674) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 112710479093893) (lf 1053968763756265483) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 1103486371437723656) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 7674584206371291693076) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 936859779073704010) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 1117012562409111576) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 16443572408) (lf 401453) (lf 401453)) (node (lf 5436465229) (lf 828753601236353050) (lf 5436465229) (lf 5436465229)) (lf 15973728446)) (node (node (lf 18143888236565) (lf 9150485875051465343020) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 1044926382142177288) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 7674593222366639472676) (lf 50033349713947) (lf 50033349713947)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 1116992771199516683) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1117012562409111616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 1044928581433901068) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 531485236082262054) (lf 7453367408067613327408) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 647215) (lf 1116978477548142616) (lf 647215) (lf 647215)) (node (lf 216197523944275980) (lf 1103472078591655956) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 43985633099844) (lf 7453340371076686266388) (lf 43985633099844) (lf 43985633099844)) (lf 974947)) (node (node (lf 954848892909928580) (lf 837755296893321244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 5682227753418909384712) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 7453367395972985421850) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 103914386186381) (lf 9150638997438796218412) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 7305793433487435923464) (lf 105015911309487) (lf 105015911309487)) (node (lf 999919527894007962) (lf 882806693040783396) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277151))) (node (node (node (lf 1630343) (lf 126450682822667) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 9150566955237920948296) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 909804096448970764) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 127556503666756) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7600842271574581133446) (lf 1116992771199516696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 134702523777060) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 7453205264187376533526) (lf 121510062301325) (lf 121510062301325)) (lf 2007253)) (node (node (lf 13745439023113) (lf 8412634117704157593628) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 1044916486537379848) (lf 105015777091763) (lf 105015777091763)) (node (lf 48384216547396) (lf 7453232291282698944544) (lf 48384216547396) (lf 48384216547396)) (lf 3326229)) (node (node (lf 2214846491) (lf 8486457137089800208438) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 8781587002582412951560) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 828759099599880230) (lf 14967070879) (lf 14967070879)) (lf 109960491499544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913683047514123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 8412616119798322495546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 6272568601973985820684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 909818390100131878) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 1053958868151468043) (lf 1155085) (lf 1155085)) (node (lf 25841543503907) (lf 9150639022727563657306) (lf 25841543503907) (lf 25841543503907)) (node (lf 1044949476249747592) (lf 828750302298767380) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411765419) (lf 8781560010671462629438) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 1053952271081603096) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 1103490772168654896) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 909809594007109654) (lf 14027448523) (lf 14027448523)) (lf 2007229)) (node (node (lf 120407194837147) (lf 918828887084367916) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 720650713075810312) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 909815091565248544) (lf 5973385289) (lf 5973385289)) (lf 3162411))) (node (node (node (lf 1089541) (lf 1053936877918584843) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 1117002666804314176) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 720652912099065868) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 7674755355251759988778) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7526974222789667537028) (lf 1117021358502264843) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 1103496267042521096) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 7674593213570546450452) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 127557308186704) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 1117021358502264856) (lf 14161240211) (lf 14161240211)) (node (lf 532529) (lf 1103496271069052996) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 828755800259641370) (lf 5436448841) (lf 5436448841)) (lf 3195139)) (node (node (lf 144131132739452940) (lf 8633995055385167888428) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 846779546229620890) (lf 7231916385199915925512) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033282596890) (lf 7010528450110397169700) (lf 50033282596890) (lf 50033282596890)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 1035930175722176523) (lf 11074117765) (lf 11074117765)) (node (lf 6778363941) (lf 7822338331533634011208) (lf 6778363941) (lf 6778363941)) (node (lf 12027736546106338197510) (lf 1044931879968833548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 7674755358550294872112) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302673) (lf 918828887084204056) (lf 1302673) (lf 1302673)) (node (lf 26391299260428) (lf 134705744871444) (lf 26391299260428) (lf 26391299260428)) (node (lf 114912724082885) (lf 7674755343157132083220) (lf 114912724082885) (lf 114912724082885)) (lf 811059)) (node (node (lf 116558702747780) (lf 9150422815860589019164) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824083) (lf 7674476113383164837896) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 909811793030365210) (lf 6107586579) (lf 6107586579)) (lf 3293453)) (node (node (lf 121506840682645) (lf 954863182198341686) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325087) (lf 1044942874816839688) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 7453340379872779288612) (lf 14832804045) (lf 14832804045)) (lf 3309935))) (node (node (node (lf 4899151881) (lf 954873077803057159) (lf 4899151881) (lf 4899151881)) (node (lf 100617059360931) (lf 9150539935839179931724) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 5682272796012252938260) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093924) (lf 127556637884486) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 954865381221548056) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 134701180977188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 7453223278585886048278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2039929)) (node (node (lf 48929945346057) (lf 9150539909450900865052) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 6124994647185017716744) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 7453277327278972731424) (lf 117112149942421) (lf 117112149942421)) (lf 3277079)) (node (node (lf 2080595991) (lf 8486484158687564480566) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (node (lf 6376071201) (lf 1044931881713664038) (lf 6376071201) (lf 6376071201)) (lf 125353386082328))))) (node (node (node (node (node (lf 90117) (lf 128652189450264) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 9150620988537844842550) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 6493920523659648335884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6308888608) (lf 936849888703545382) (lf 6308888608) (lf 6308888608))) (node (node (lf 109960357789828) (lf 1117002666804314123) (lf 109960357789828) (lf 109960357789828)) (node (lf 1035923583015338118) (lf 9150621000632472748108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 675621313871790100) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 999913478834339920) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 1116994970222805016) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1103489671985922086) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 747680007421476886) (lf 1695823) (lf 1695823)) (lf 141303956185273)) (node (node (lf 396334361072549908) (lf 9150638988642703196188) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 855785096552530086) (lf 5903651732698609958920) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9003002017000365523092) (lf 891813892027105312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315))) (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 8412670162993851039802) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853827) (lf 7305604284502109274124) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442787) (lf 1044949473899970598) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017453136398098442) (lf 1053962166686400523) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 1103463281693196296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 7674566191972782178324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 936856480538820676) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812111379) (lf 981901273039798296) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1103512762401538096) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 6272613645666841002010) (lf 14966972619) (lf 14966972619)) (lf 17248936159)) (node (node (lf 120409073868947) (lf 1053936877918748716) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820228122) (lf 738665111585325064) (lf 34088820228122) (lf 34088820228122)) (node (lf 8120901705) (lf 8191291205416773091360) (lf 8120901705) (lf 8120901705)) (lf 3326251))) (node (node (node (lf 1409392645) (lf 900819985864507399) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 981901273039798336) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 828753600296828940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229092) (lf 882806693846089776) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 253969) (lf 85766202163224) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 1103463281961631756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058123378647646346) (lf 7453277320681902964756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040911023)) (node (node (lf 5704458261) (lf 9150359765465805717532) (lf 5704458261) (lf 5704458261)) (node (lf 11879694480) (lf 1103512763877933126) (lf 11879694480) (lf 11879694480)) (node (lf 114912791199944) (lf 765696604954247194) (lf 114912791199944) (lf 114912791199944)) (lf 3318163)) (node (node (lf 88521223397525) (lf 8634031084182186917932) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916332482716) (lf 1044931879700398088) (lf 103916332482716) (lf 103916332482716)) (node (lf 122610245066907) (lf 828759099465662500) (lf 122610245066907) (lf 122610245066907)) (lf 3162443))) (node (node (node (lf 73735) (lf 109960223064128) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 8043735289215570313288) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 999900281742016524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 1044949474571059248) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695883) (lf 1116987273641295896) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 1103475377529241626) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 936830092259754004) (lf 130305886871749) (lf 130305886871749)) (lf 2007219)) (node (node (lf 10256632915856673923078) (lf 1035913683047809052) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 294932) (lf 6051198663690790535176) (lf 294932) (lf 294932)) (node (lf 1794259) (lf 7231862355198526914592) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 6936696433977169445004) (lf 8043681236124437119030) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362584112) (lf 7674755336560062316552) (lf 4362584112) (lf 4362584112)) (node (lf 6376087631) (lf 7674755351953225105444) (lf 6376087631) (lf 6376087631)) (lf 85771235328007)))) (node (node (node (node (lf 155655) (lf 819740897712504843) (lf 155655) (lf 155655)) (node (lf 14966595743) (lf 954865381221597242) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 7305577262904345001996) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181475939) (lf 1071957877524906022) (lf 7181475939) (lf 7181475939))) (node (node (lf 221195) (lf 1035940071326973963) (lf 221195) (lf 221195)) (node (lf 3288653861) (lf 9150566961834990714964) (lf 3288653861) (lf 3288653861)) (node (lf 114912455598217) (lf 7453178241490100633620) (lf 114912455598217) (lf 114912455598217)) (node (lf 60480320782378) (lf 130857454469230) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 10805715085) (lf 125351036977176) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 134701315194918) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 936849887629803542) (lf 7449747535) (lf 7449747535)) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 8412535047308448284716) (lf 50029725442067) (lf 50029725442067)) (node (lf 855784546461073558) (lf 6125039683181291503624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14161600663) (lf 127555698163744) (lf 14161600663) (lf 14161600663)) (lf 3211553))) (node (node (node (lf 1204363) (lf 900814488306286603) (lf 1204363) (lf 1204363)) (node (lf 88521290514576) (lf 9150639005135377612858) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182403) (lf 8781343810401557757964) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778798116) (lf 1044931881982099498) (lf 6778798116) (lf 6778798116))) (node (node (lf 112710479126669) (lf 1035953265466703883) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 1103475376321282056) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 6493992585651732906004) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 936857580050448454) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 1117009263874179096) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 134703731900490) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 720660608680460314) (lf 16040845519) (lf 16040845519)) (lf 17181819102)) (node (node (lf 8043618171440365453450) (lf 8043681230626878980140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 7453232278088559411208) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601361141784) (lf 828753601907441700) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 981884780365135883) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 1117009263874179136) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 828755799320117260) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 127555698294832) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 1026906483658555416) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1103490769752735756) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 936849887495585812) (lf 44535388921869) (lf 44535388921869)) (lf 901168)) (node (node (lf 117108525670547) (lf 8412535038512355262492) (lf 117108525670547) (lf 117108525670547)) (node (lf 483379) (lf 134706147213400) (lf 483379) (lf 483379)) (node (lf 114912791167120) (lf 936849887898239002) (lf 114912791167120) (lf 114912791167120)) (lf 3227913)) (node (node (lf 86322065875085) (lf 9150566939844758159404) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 101164197281800) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867162) (lf 7674638258362913259556) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277145))) (node (node (node (lf 1122439) (lf 119852807749643) (lf 1122439) (lf 1122439)) (node (lf 125355399856260) (lf 9150539933640156676168) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 7453376395475658784780) (lf 40136939708425) (lf 40136939708425)) (node (lf 1044962122311188646) (lf 127556101013566) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433759) (lf 1026920777309929496) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 1103492970118201376) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 6051252714582900473878) (lf 121510062301381) (lf 121510062301381)) (lf 134155586912434)) (node (node (lf 12282224791) (lf 8412616103305648078876) (lf 12282224791) (lf 12282224791)) (node (lf 65425170161703) (lf 7453151213295266594824) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 6494001599448057430048) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 9150503894947532996662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 8781559980984648679432) (lf 4765294659) (lf 4765294659)) (node (lf 1827035) (lf 1071984265669754916) (lf 1827035) (lf 1827035)) (lf 9060220952)))) (node (node (node (node (lf 286739) (lf 954848888546885643) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 1116994970222854202) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 8191020978444014092300) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 882796792335859750) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 1026937272333533268) (lf 1269899) (lf 1269899)) (node (lf 3221536804) (lf 8486529214475047567450) (lf 3221536804) (lf 3221536804)) (node (lf 936859236700815496) (lf 6125039689778361270292) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900137643) (lf 909831584239665214) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879456905) (lf 981894675969933336) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 134702523875376) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 7453367393773962166294) (lf 6375989319) (lf 6375989319)) (lf 2105533)) (node (node (lf 85232590957989897477251082) (lf 8412553061706957799468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16644513974) (lf 7305631303900850290696) (lf 16644513974) (lf 16644513974)) (node (lf 14094483606) (lf 7674737335355692335136) (lf 14094483606) (lf 14094483606)) (lf 3260711))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1597587) (lf 1597587)) (node (lf 10805805200) (lf 1026930672914726976) (lf 10805805200) (lf 10805805200)) (node (lf 125908377215173) (lf 828750301761896460) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 7453340383171314171946) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112711552835717) (lf 1117019159478976519) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 1103489669972656136) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 6494001592850987663380) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 999910174259609674) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1053967664244621336) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 134706147819630) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465225) (lf 7453232287984164061210) (lf 5436465225) (lf 5436465225)) (lf 2105593)) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221098) (lf 7453250292487068925960) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 51683154083914) (lf 747687704002871332) (lf 51683154083914) (lf 51683154083914)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 102258876825611) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1117018059967332416) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 828759097855049740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 882802289893998640) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81605370723245044590002182) (lf 837764092583575576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309604) (lf 1103473178103300116) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633099788) (lf 7453367392674450538516) (lf 43985633099788) (lf 43985633099788)) (lf 974931)) (node (node (lf 116558702747794) (lf 7379535384781250838556) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282388643) (lf 5903588682303826657288) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 7453376403172240179226) (lf 5704933443) (lf 5704933443)) (lf 3195149)) (node (node (lf 121506572230797) (lf 7822257256844736544822) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 7453367386077380771848) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853205) (lf 909828290805055524) (lf 14832853205) (lf 14832853205)) (lf 3318163))) (node (node (node (lf 1122313) (lf 126453166161984) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 9150611991234194735176) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852101) (lf 8191264172823892541452) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 909835988728627270) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 102258876825624) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1103489671851704356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 7674566193072293806102) (lf 121509793800333) (lf 121509793800333)) (lf 8121147495)) (node (node (lf 48929945346069) (lf 9150503880653881835548) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 5682272789415183171592) (lf 101717107957927) (lf 101717107957927)) (node (lf 48384216547348) (lf 747685504979615776) (lf 48384216547348) (lf 48384216547348)) (lf 3162391)) (node (node (lf 2214846487) (lf 8634031089679745056822) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 127552476348424) (lf 13624713411) (lf 13624713411)) (node (lf 1827023) (lf 7305703377987562766374) (lf 1827023) (lf 1827023)) (lf 112155286503435)))) (node (node (node (node (lf 1106053) (lf 1035913685531148316) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 8486403096093294919738) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 7453160222693544607756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 8191264187117543702566) (lf 15772475619) (lf 15772475619))) (node (node (lf 42334217805837) (lf 1117009263874179079) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 9150621013826612281444) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249731208) (lf 7010483405318030360596) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 129207851638955) (lf 7674737355146901635140) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 1117002666804314136) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1103492971191943216) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1044946174291296278) (lf 14027448519) (lf 14027448519)) (lf 1941725)) (node (node (lf 102814874558611) (lf 954857684640202796) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 828752500516749320) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 8191264183819008819232) (lf 8120901717) (lf 8120901717)) (lf 3195179))) (node (node (node (lf 872488965) (lf 1116987273641295883) (lf 872488965) (lf 872488965)) (node (lf 3422855203) (lf 954875276826345536) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289221) (lf 7453223273088327909388) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132901) (lf 909820589123387434) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046280383705464964) (lf 1117021359777448042) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 134699301928968) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 747678907909849108) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 1071971067906162768) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 6715389547731715719196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 134705745264708) (lf 97318457409680) (lf 97318457409680)) (node (lf 663629) (lf 7231889373497756303386) (lf 663629) (lf 663629)) (lf 3227907)) (node (node (lf 17594132414484) (lf 9150503889449974857772) (lf 17594132414484) (lf 17594132414484)) (node (lf 855786745484361882) (lf 7305703361494888349704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350219) (lf 7453250307880231714852) (lf 122610379350219) (lf 122610379350219)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 1035930178205564986) (lf 13221601413) (lf 13221601413)) (node (lf 827429) (lf 8043699260418551283784) (lf 827429) (lf 827429)) (node (lf 13490512067) (lf 882806691430170636) (lf 13490512067) (lf 13490512067)) (node (lf 131407277777063) (lf 909823887658270768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433745) (lf 954857684640038936) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 1103472078725873686) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 909808494495481876) (lf 121510062301387) (lf 121510062301387)) (lf 679987)) (node (node (lf 1237015) (lf 900805692213428252) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 1044912088490803208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 1044946174559731738) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 103914654638221) (lf 1026920777310011446) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292335) (lf 7453376393276635529224) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 7674701308757696561188) (lf 14832803997) (lf 14832803997)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 954873081225707592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 8412697194487219961932) (lf 127005338427555) (lf 127005338427555)) (node (lf 396360752573235208) (lf 5903633724897170210836) (lf 396360752573235208) (lf 396360752573235208)) (node (lf 128108541542600) (lf 936859785516154954) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 981886979388424216) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 134705745002532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 7674584207470803320854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121139288)) (node (node (lf 18143619751945) (lf 9150566931048665137180) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 6493929528659879837704) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 792721501253402656) (lf 121510330671253) (lf 121510330671253)) (lf 3293463)) (node (node (lf 4228112411) (lf 9150566945342316298294) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 5903624713299868942348) (lf 14161600707) (lf 14161600707)) (node (lf 6376005665) (lf 855785095410728998) (lf 6376005665) (lf 6376005665)) (lf 125351036649483))))) (node (node (node (node (node (lf 155653) (lf 136348502523928) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 9150639002936354357302) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 828743704692031500) (lf 1613893) (lf 1613893)) (node (lf 5906235424) (lf 101166210547750) (lf 5906235424) (lf 5906235424))) (node (node (lf 109960827576454) (lf 1117002668079775816) (lf 109960827576454) (lf 109960827576454)) (node (lf 1035927981061849222) (lf 9150639015030982262860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 5903651739295679725588) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 127557308973136) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 109955995140120) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1103490771497566246) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 7453250300183650320406) (lf 5436465227) (lf 5436465227)) (lf 140754200461544)) (node (node (lf 396330512580509704) (lf 7379517379178834346028) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 855785096552530070) (lf 6272586614173472079880) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269653250196) (lf 909828290536620064) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277083))) (node (node (node (lf 1204359) (lf 819749693805658123) (lf 1204359) (lf 1204359)) (node (lf 4362346521) (lf 9150539925943575281722) (lf 4362346521) (lf 4362346521)) (node (lf 125907571876035) (lf 7453178237092054122508) (lf 125907571876035) (lf 125907571876035)) (node (lf 8634112179769926238370) (lf 828759099868315690) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81000834017453136196747268) (lf 1117012562409111559) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 1103469878763061256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 720657310145576980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 1044949475913236548) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 1026937269984591896) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 134702926594110) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 828750302701420570) (lf 16040714443) (lf 16040714443)) (lf 17248936127)) (node (node (lf 6862900449933387776138) (lf 1116987273641459756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32438948806682) (lf 1044925282630533128) (lf 32438948806682) (lf 32438948806682)) (node (lf 5973286937) (lf 1044949473497317408) (lf 5973286937) (lf 5973286937)) (lf 3211583))) (node (node (node (lf 2483134469) (lf 900819985864507403) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1026937269984591936) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 7453232280287582666764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 909828291610361904) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 385041) (lf 900805692213133336) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 1103473177566429196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 7674638249566820237332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1076488969238724782)) (node (node (lf 5704491029) (lf 6863008536317934354460) (lf 5704491029) (lf 5704491029)) (node (lf 11879678096) (lf 134705745363024) (lf 11879678096) (lf 11879678096)) (node (lf 941365585509941392) (lf 8191120065332397817882) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 88521223397517) (lf 9150539918246993887276) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 891813890416492552) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 7010555471708161441828) (lf 122610245001371) (lf 122610245001371)) (lf 3195211))) (node (node (node (lf 188423) (lf 109960491499584) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 8412670170690432434248) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 127555697999884) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1071984266475061296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 100059853537304) (lf 1302663) (lf 1302663)) (node (lf 103915728511141) (lf 1103472079396962336) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 8191291198819703324692) (lf 112713566560397) (lf 112713566560397)) (lf 1859795)) (node (node (lf 10256632915856606773254) (lf 1116978477548437532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 6124985639985762959368) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 7453223284083444187168) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 8633977046484216512566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362584096) (lf 909801897425715208) (lf 4362584096) (lf 4362584096)) (node (lf 6376087583) (lf 936838888352776228) (lf 6376087583) (lf 6376087583)) (lf 94567060045848)))) (node (node (node (node (lf 155659) (lf 837755296490422283) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 981886979388473402) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 7453151215494289850380) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 7453340380972290916390) (lf 7181492323) (lf 7181492323))) (node (node (lf 352267) (lf 1053954470104891403) (lf 352267) (lf 352267)) (node (lf 2617548809) (lf 9150611997831264501844) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 7674539170375017906196) (lf 128106595131529) (lf 128106595131529)) (node (lf 58830449360938) (lf 7453367415764194721854) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 11879456909) (lf 136347495432216) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 134705745018918) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 101165136805910) (lf 5302214727) (lf 5302214727)) (lf 2105589)) (node (node (lf 50031738724379) (lf 8486322023603420708908) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515702) (lf 6493974564656153624584) (lf 1515702) (lf 1515702)) (node (lf 14966907031) (lf 7453340377673756033056) (lf 14966907031) (lf 14966907031)) (lf 3244321))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 1335435) (lf 1335435)) (node (lf 10805821596) (lf 918844280247222336) (lf 10805821596) (lf 10805821596)) (node (lf 117111747322053) (lf 6051252709085342334988) (lf 117111747322053) (lf 117111747322053)) (node (lf 55531914428452) (lf 909828291207708714) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552868493) (lf 1053967664244621323) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 1103478674856214536) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 828752501322055700) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 1044949476047454278) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1026940568519524376) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 134704134553680) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 7453223280784909303834) (lf 1712209) (lf 1712209)) (lf 17181819070)) (node (node (lf 8043618172539877081226) (lf 8486403088396713525292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 7674593206973476683784) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 7305658340891777351716) (lf 1794139) (lf 1794139)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 1035927976698888203) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 1026940568519524416) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 7453250294686092181516) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 7453340386469849055280) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647179) (lf 1035913683047514136) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 1103492968776024076) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 101165002588180) (lf 42336231399437) (lf 42336231399437)) (lf 7382630448)) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 117108525670533) (lf 117108525670533)) (node (lf 417811) (lf 134706148212846) (lf 417811) (lf 417811)) (node (lf 114912656949392) (lf 127555698114586) (lf 114912656949392) (lf 114912656949392)) (lf 3260681)) (node (node (lf 103914386186389) (lf 9150611975841031946284) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893667069982) (lf 127555697967112) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253801626) (lf 792723700276658212) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211615))) (node (node (node (lf 1237127) (lf 119856096297024) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 8412697192288196706376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 7674737324360576057356) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 909834889216999492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 1035927976698888216) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 1103473179177041956) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 6125039690877872898070) (lf 130306155323589) (lf 130306155323589)) (lf 2040053)) (node (node (lf 819742003734659206) (lf 8486403079600620503068) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576742) (lf 7674512142180183867400) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1744981) (lf 828753601639006240) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 8117414157133615890572) (lf 8043735279319965663286) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 936823495189987336) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 828755801064947750) (lf 14967070879) (lf 14967070879)) (lf 4295163915)))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 7527172404258653405242) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1044916486805815308) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 7453376409769309945894) (lf 15772459235) (lf 15772459235))) (node (node (lf 1400971) (lf 1026937269984591883) (lf 1400971) (lf 1400971)) (node (lf 3221520392) (lf 9150612001129799385178) (lf 3221520392) (lf 3221520392)) (node (lf 8560226109437932765320) (lf 6272613642368306118676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411962059) (lf 8191264200311683235902) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940553) (lf 1026930672914726936) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1103486374122078256) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 7453376400973216923670) (lf 7449731143) (lf 7449731143)) (lf 2007277)) (node (node (lf 85232590957989897410068490) (lf 9150422824656682041388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644513974) (lf 7453205256490795139080) (lf 16644513974) (lf 16644513974)) (node (lf 14899789974) (lf 891800693055733792) (lf 14899789974) (lf 14899789974)) (lf 3309863))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1035937872303685696) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 7453205258689818394636) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 7453367404769078444074) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552966797) (lf 1117019159478976523) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 1103490769484300296) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 828753600833699860) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960551) (lf 127556905533514) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161207443) (lf 1117018059967332376) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 1103496270666399806) (lf 4362477613) (lf 4362477613)) (node (lf 663631) (lf 747682206444732442) (lf 663631) (lf 663631)) (lf 3162371)) (node (node (lf 15944730714125) (lf 8043699245025388494892) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 7674611221371986198536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51683154083866) (lf 1044926384021225508) (lf 51683154083866) (lf 51683154083866)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 954865381221548043) (lf 13221568645) (lf 13221568645)) (node (lf 3020202019) (lf 1117019159478976576) (lf 3020202019) (lf 3020202019)) (node (lf 12027736542807803314182) (lf 7453277316283856453644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608643271) (lf 7453376415266868084784) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187979) (lf 94562295316504) (lf 1187979) (lf 1187979)) (node (lf 26391299309580) (lf 1103478675661520916) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336164282380) (lf 7674728321559367811092) (lf 42336164282380) (lf 42336164282380)) (lf 974899)) (node (node (lf 116558232961156) (lf 7822257242551085383708) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388627) (lf 7231754255613330292744) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 7674737332057157451802) (lf 5704933395) (lf 5704933395)) (lf 3244301)) (node (node (lf 88521223348365) (lf 900819985864589366) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325111) (lf 7674728314962298044424) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 101166076330020) (lf 14832853197) (lf 14832853197)) (lf 3342687))) (node (node (node (lf 1677860873) (lf 136347495432203) (lf 1677860873) (lf 1677860873)) (node (lf 6912663591) (lf 9150639012831959007304) (lf 6912663591) (lf 6912663591)) (node (lf 44535120437257) (lf 1044946173620207628) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 936857586492899398) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957193) (lf 900822184887795736) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 1103490771363348516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 720658409657204758) (lf 130305886822541) (lf 130305886822541)) (lf 8121147447)) (node (node (lf 18143619768329) (lf 8412670146501176623132) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 5903633718300100444168) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734747664404) (lf 8191102054232423186464) (lf 46734747664404) (lf 46734747664404)) (lf 3211543)) (node (node (lf 4228128799) (lf 9150539923744552026166) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1071984263790706696) (lf 14161584323) (lf 14161584323)) (node (lf 1826975) (lf 7453277330577507614758) (lf 1826975) (lf 1826975)) (lf 116557292929048)))) (node (node (node (node (lf 1138821) (lf 1053928081825431563) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 8633977048683239768122) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115941660810297348) (lf 6125012663782550487052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 1044946175365038118) (lf 15504007363) (lf 15504007363))) (node (node (lf 80999653353768227677749252) (lf 1117009263874179083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 9150639028225121796196) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 7231844334202947633172) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 891820484265033796) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7674638256168252833928) (lf 954875276826345496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1103496269726875696) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 936831191771381782) (lf 14966989007) (lf 14966989007)) (lf 1941693)) (node (node (lf 120407060603027) (lf 981879282807078956) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 7305649318299359805448) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 1044946174962384928) (lf 5973385241) (lf 5973385241)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 1035940071326974016) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 7674584201973245181964) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 8191264189316566958122) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046286980976582794) (lf 774704900767711256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 1103503963624030216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 7453250299084138692628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943823)) (node (node (lf 1220629) (lf 774704902110019612) (lf 1220629) (lf 1220629)) (node (lf 11879694508) (lf 1103512763743715396) (lf 11879694508) (lf 11879694508)) (node (lf 663625) (lf 7305676349792728727578) (lf 663625) (lf 663625)) (lf 3252619)) (node (node (lf 17594132414476) (lf 8043735273822407524396) (lf 17594132414476) (lf 17594132414476)) (node (lf 12685107373) (lf 7453277314084833198088) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 7674611236765148987428) (lf 122610379350171) (lf 122610379350171)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 1053944576715079738) (lf 11074183301) (lf 11074183301)) (node (lf 3020201989) (lf 8486421118188385828936) (lf 3020201989) (lf 3020201989)) (node (lf 15503794375) (lf 909828289194442764) (lf 15503794375) (lf 15503794375)) (node (lf 128108608413863) (lf 8191264192615101841456) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 1026915279751708696) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 1103478675795738646) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 8191264177221939052564) (lf 130306155323595) (lf 130306155323595)) (lf 64877763379250)) (node (node (lf 84022336846697872777953286) (lf 954848888547180572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 409636) (lf 5534689829625983565832) (lf 409636) (lf 409636)) (node (lf 14698586323) (lf 6125057710773940551712) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 121506840682637) (lf 1116992771199598646) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292319) (lf 7674737322161552801800) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7674728330355460833316) (lf 14832738461) (lf 14832738461)) (lf 3252619))) (node (node (node (lf 79174032212100) (lf 954873077803057163) (lf 79174032212100) (lf 79174032212100)) (node (lf 127005875298467) (lf 9150566957436944203852) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 6124994653782087483412) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 111063023157322) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 1026922976333217816) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 1103512761596231716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 738672808166719510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 991350)) (node (node (lf 48930482233365) (lf 8486529180390187106332) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 828744803935240200) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 1044931881311010848) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326231)) (node (node (lf 6375596059) (lf 8486529194683838267446) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 6051198665889813790732) (lf 15235342531) (lf 15235342531)) (node (lf 5973352481) (lf 882806693175001126) (lf 5973352481) (lf 5973352481)) (lf 126452897726488))))) (node (node (node (node (node (lf 286725) (lf 136348770959384) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 900822184887844922) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 7010429357724455305228) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859683) (lf 999900283486847014) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 1026932874287022156) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 8412697198885266473044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 6272586620770541846548) (lf 128106595147913) (lf 128106595147913)) (node (lf 60480320979018) (lf 15570763864) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 5436219409) (lf 116553870213144) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1103492970520854566) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 7453277321781414592534) (lf 5436465223) (lf 5436465223)) (lf 1153058410180968632)) (node (node (lf 396334361072533512) (lf 7527091331768779194412) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 828762948696850582) (lf 7453178234893030866952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967005383) (lf 936849888300892192) (lf 14967005383) (lf 14967005383)) (lf 3293467))) (node (node (node (lf 1335431) (lf 837764092583575563) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 9150566947541339553850) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 7674539165976971395084) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 7453277332776530870314) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 1117012562409111563) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267570048622602) (lf 1103472077786349576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 1044923084412551188) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726117) (lf 127556502880324) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570256915) (lf 1035944469373550616) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 134703329247300) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7453205266386399789082) (lf 14966972615) (lf 14966972615)) (lf 17248805055)) (node (node (lf 8043492070650799079562) (lf 7527172396562072010796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 828753600028393480) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901657) (lf 127554086961184) (lf 8120901657) (lf 8120901657)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 954863182198259719) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 1035944469373550656) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 747674509863337996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 936849889374634032) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647185) (lf 918820090991050776) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 1103478675124649996) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 792714904183635988) (lf 1679437) (lf 1679437)) (lf 7449747505)) (node (node (lf 5704425477) (lf 7379517370382741323804) (lf 5704425477) (lf 5704425477)) (node (lf 1466419) (lf 1103512764549021776) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 7453277323980437848090) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178761)) (node (node (lf 103914654638235) (lf 8412697176895033917484) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244535) (lf 909828288926007304) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 7305703376888051138596) (lf 120410684874907) (lf 120410684874907)) (lf 3244363))) (node (node (node (lf 319495) (lf 112155286831115) (lf 319495) (lf 319495)) (node (lf 125355869642914) (lf 8486457146985404858440) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 7453340366678639755276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999238) (lf 909831590682116158) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1433735) (lf 900819985864507416) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 1103478676466827296) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1044949472692011028) (lf 121509793849485) (lf 121509793849485)) (lf 1859763)) (node (node (lf 100615985488019) (lf 7822320292945868685340) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680295) (lf 6493920521460625080328) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 7674584212968361459744) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 9150485880549023481910) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362469408) (lf 8191264170624869285896) (lf 4362469408) (lf 4362469408)) (node (lf 1576312102422429726) (lf 1044949473765752868) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 94560952975371)))) (node (node (node (node (lf 286731) (lf 85766202163211) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 1026922976333267002) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 7674512144379207122956) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459523) (lf 7453367402570055188518) (lf 7181459523) (lf 7181459523))) (node (node (lf 614411) (lf 1117004865827602443) (lf 614411) (lf 614411)) (node (lf 3288653833) (lf 9150621005030519259220) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035209) (lf 693635712381304852) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407546245347) (lf 7453376422963449479230) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14026940557) (lf 918844280247222296) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1103478677137915946) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 127555698081814) (lf 6375989323) (lf 6375989323)) (lf 2105581)) (node (node (lf 85231410240267290920763402) (lf 9150404810258172526636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16644513974) (lf 828750301493461000) (lf 16644513974) (lf 16644513974)) (node (lf 14899888326) (lf 7453367399271520305184) (lf 14899888326) (lf 14899888326)) (lf 3277089))) (node (node (node (lf 1597579) (lf 918828887084204043) (lf 1597579) (lf 1597579)) (node (lf 88521290514576) (lf 954873077803057216) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840344261) (lf 6125039685380314759180) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778552356) (lf 101166478983210) (lf 6778552356) (lf 6778552356))) (node (node (lf 95118293049477) (lf 1117018059967332363) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 134702523547656) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 7453223277486374420500) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 127556637098054) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 1035947767908483096) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 16443179096) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 6272640667264605274138) (lf 44535523156041) (lf 44535523156041)) (lf 17181687998)) (node (node (lf 1286173) (lf 8633977040986658373676) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 747672310840082440) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 7453232293481722200100) (lf 52232909840411) (lf 52232909840411)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 1116992771199516679) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 1035947767908483136) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 765688908372852748) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029808136231) (lf 7305793455477668479024) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 1053928081825431576) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 1103512759985618956) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 127555698065428) (lf 44535388872717) (lf 44535388872717)) (lf 655408)) (node (node (lf 85771907383428) (lf 9150404801462079504412) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959873587) (lf 5460866824533992112136) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7453340374375221149722) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 121506572230805) (lf 9150620983040286703660) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732412989545260630046) (lf 7453340364479616499720) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 990912328639266970) (lf 1044931881579446308) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244383))) (node (node (node (lf 1368199) (lf 125351036977163) (lf 1368199) (lf 1368199)) (node (lf 125355869642884) (lf 8486484168583169130568) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 7674755338759085572108) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 936856486981271620) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 1053942375476805656) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 1103478676735262756) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 828750302432985110) (lf 114912724033677) (lf 114912724033677)) (lf 2007269)) (node (node (lf 18143619768341) (lf 9150485866255372320796) (lf 18143619768341) (lf 18143619768341)) (node (lf 531458844581576726) (lf 666607517547266056) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 48933972254741) (lf 7231871362397781671968) (lf 48933972254741) (lf 48933972254741)) (lf 3277077)) (node (node (lf 1302559) (lf 8412670160794827784246) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1044949471886704648) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 7453250308979743342630) (lf 14967070927) (lf 14967070927)) (lf 109960223064088)))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 7822320309438543102010) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 8781316788803793485836) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789635) (lf 7674755353052736733222) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 1035944469373550603) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 9150621008329054142554) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 6493974571253223391252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411962027) (lf 1044946176975650878) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 1035937872303685656) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1103489672657010736) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 7674755344256643710998) (lf 7449862223) (lf 7449862223)) (lf 2007261)) (node (node (lf 102815008792731) (lf 900814488306450476) (lf 102815008792731) (lf 102815008792731)) (node (lf 2031801) (lf 7674566185375712411656) (lf 2031801) (lf 2031801)) (node (lf 122059885166742) (lf 7674755349754201849888) (lf 122059885166742) (lf 122059885166742)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1053952271081603136) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 7674566187574735667212) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 7453376411968333201450) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 1117019160754192486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361715875) (lf 1103492968507588616) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509461699) (lf 7453232284685629177876) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 1071967769371279434) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 1117019159478976536) (lf 12013756563) (lf 12013756563)) (node (lf 4362477585) (lf 1103490773510832196) (lf 4362477585) (lf 4362477585)) (node (lf 5436448841) (lf 6494019610548032061466) (lf 5436448841) (lf 5436448841)) (lf 3187075)) (node (node (lf 18143888187405) (lf 8486421102795223040044) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 828759097586614280) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 51683154018330) (lf 6494019616045590200356) (lf 51683154018330) (lf 51683154018330)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 981886979388424203) (lf 10000375941) (lf 10000375941)) (node (lf 368677) (lf 1117021358502264896) (lf 368677) (lf 368677)) (node (lf 12027736546106405347334) (lf 792710506137124876) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608643239) (lf 891809489148756016) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 900814488306286616) (lf 1187975) (lf 1187975)) (node (lf 24741830492172) (lf 134702523645972) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633050636) (lf 7674737328758622568468) (lf 43985633050636) (lf 43985633050636)) (lf 811091)) (node (node (lf 954848892909928580) (lf 8412553052910864777244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 7453115184498247565320) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 7674755346455666966554) (lf 6107586627) (lf 6107586627)) (lf 3260685)) (node (node (lf 103914654638229) (lf 918834384642506806) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325103) (lf 882780299661443080) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 127555698196516) (lf 14832853149) (lf 14832853149)) (lf 3285391))) (node (node (node (lf 4899086345) (lf 136348770959424) (lf 4899086345) (lf 4899086345)) (node (lf 88859811120685952352403462) (lf 8634031101774372962380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 8781559983183671934988) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 108863999901766) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 918836583665713176) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1103496268921569316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 1044923084546768918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986798647)) (node (node (lf 48930482233367) (lf 8486457122796149047324) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 6051207670890045292552) (lf 105015777091751) (lf 105015777091751)) (node (lf 48384216432660) (lf 7453250305681208459296) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 6375612447) (lf 8412697182392592056374) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 5534689831825006821388) (lf 15235326147) (lf 15235326147)) (node (lf 6376071249) (lf 792724799788285990) (lf 6376071249) (lf 6376071249)) (lf 119852807421963)))) (node (node (node (node (lf 1204357) (lf 1116978478555529244) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 9150485882748046737466) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943860034904068) (lf 6272586616372495335436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007331) (lf 8781559997477323096102) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000833945388945089052676) (lf 1026940568519524363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 9150639029324633423974) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829174317131) (lf 7305631310497920057364) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458690218) (lf 1044943978355015748) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1204243) (lf 1026932871938015256) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 134701986283568) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 127553415872534) (lf 16040730831) (lf 16040730831)) (lf 1810621)) (node (node (lf 120409073885339) (lf 1026915279751872556) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293674) (lf 7453223270889304653832) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526426865737) (lf 8781559994178788212768) (lf 66526426865737) (lf 66526426865737)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 837769590141796363) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1053954470104891456) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 738667310608580620) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 1044946175633473578) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980775231620) (lf 819740897712504856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 134705744773128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 7674611227969055965204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943791)) (node (node (lf 5704425491) (lf 7822194192156302082076) (lf 5704425491) (lf 5704425491)) (node (lf 97318457409680) (lf 1103496271203270726) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 7453250302382673575962) (lf 114912858317001) (lf 114912858317001)) (lf 3260675)) (node (node (lf 15944663597068) (lf 8412670155297269645356) (lf 15944663597068) (lf 15944663597068)) (node (lf 12685107357) (lf 7674638242969750470664) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 765702102512386084) (lf 121510733373595) (lf 121510733373595)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 1116994970222805003) (lf 13221666949) (lf 13221666949)) (node (lf 6778363941) (lf 8633995070778330677320) (lf 6778363941) (lf 6778363941)) (node (lf 15503777987) (lf 936849886958714892) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 1044946176036126768) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 1035922479140667416) (lf 1302667) (lf 1302667)) (node (lf 130304007577771) (lf 134702523662358) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 1044946174157078548) (lf 114912724082829) (lf 114912724082829)) (lf 2007267)) (node (node (lf 10256524826167014998022) (lf 981870486714056732) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 409620) (lf 5682263782215928414216) (lf 409620) (lf 409620)) (node (lf 14295916739) (lf 6493992592248802672672) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 103914386137229) (lf 7527172402059630149686) (lf 103914386137229) (lf 103914386137229)) (node (lf 860289795624386718) (lf 891787498916200456) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 995415378645057692) (lf 7674737337554715590692) (lf 995415378645057692) (lf 995415378645057692)) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 981894679258415176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875364007) (lf 8634103159368411021388) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 828744804740546580) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 127556906319946) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473609) (lf 1035930175722176536) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1103478676869480486) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 828753600967917590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121139288)) (node (node (lf 48929945329673) (lf 9150611967044938924060) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 7453160220494521352200) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 855785095008075808) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162395)) (node (node (lf 4228112407) (lf 8634103147273783115830) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 6124985642184786214924) (lf 14161633475) (lf 14161633475)) (node (lf 6308954192) (lf 891813892429758502) (lf 6308954192) (lf 6308954192)) (lf 126450682494987))))))
set_option maxRecDepth 524288 in
private def p37598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeda7edcfdb0f0941de1b48d07051e2dfa3d4c7d30f5141d67229073851e2f1a3e4c7ab0f9141c60298f268eff1f7c3bf506f85f641b60868342a0d7024c108904ea0d304ac01b506780de081c1bd816ca0cb081c0785063806a1122830c23f04d5417e11f8268a0bb11742c94fbb9f760aa276cc0951db1416e0358053010116c62d886dca0b3013c78047638ec6034a82bc0531e0141560d7818ea00f019c8035053890e0202828c11b0a3603c2827c11b209b14740784fab9f560282825c16d003e3d6a824c31b06851dbe3eb876ea08f0f84113504587de3df23ddc08d1f1d1d8606987610fba1eec81050438f6e1d1a820c063011e1d14811503f9f021ee281ec1af045140ee2638546a073046c81a50378f721f163f087c4a06b025418a80f08983025c2605033822e08aa3aec0d30eba1d843ef87dd0e8e1eec03d800908a1131604b84c4a06301bc18b80f0a05b07ec045902ca05f0374077833ea05b04941b48f8ea0570aa4009818ea05300ec050502781ba0d0a811c50500c60fbc811502580c6408e2378452a043018c2378456a03f0b9c7c6474180c600fc11c874105511d9e3b380d2a03b1e743ee87772037018c0ba815ea0330364075833ea02f1a142544fdf82ea3f7a80ac75d01a5404e1cd83c88e6f018c03d87370e8d40462778544a01f018c0ba81628f4f1f5c3d3500d81b2402e0758342a0130b9c1a25007824a07e4046839b06d2063c7f48f950f053dee1f585070032034c7bd8738a00b1f4c3d04f7f812a3dfa801c0ef0a953fee0fd808b1ff540063ee87b09fff090417c4ffd82523f023e0c7ab0f813fee1e4818f1ff31ea43e987869f573eac0694ff780b20b847fac24104c93fce3af80d29fe3043419d4fef847e3e227f6c06301ea027403d8feb8e961d527f4c12502b90a8e1cd82a29ecf01bc7b34fe7811a0a8a7f2c20f07153f8e19783e69fc3045c7e74fdf80c603f40f9822702ba3f767ca878c9fb71f5c3cf4fd9854a3f5e04e8fd58f421f4c3ac4fd381e60d0a7e8c10d05ce0cea7e7c31706853f36048810d05ce3ec23a0c7a100321f4c3a04fcb81b203947cd4f67862e3d9a7bacf750f393f267ca879c9f8f0ce41f147658eca034a7e2c34b06bd3e2e0858f8a8ed71dac3f087489f87147c0784fa982123ea27b4c0d901be3da27e0c06d04260de40b64fbf822208a27dec34b06b93eee0698f7b0f351e663ef87989f73042403e4fb7847a193c13b47918fba1e423a5c7dd0e953ed6032815e9f6705d41134f8f80ca3e3a78cc0511e311d4e3f087529f63016405b4faf8fc21e6a7d6c1f10366034c04f8fab8eba1f7c3a84fa98122013c05b4fa7809e01440f547458f82034c3a287669f4b1d840694fa381a6114c3b08fa18fba1eea3cac7950fa61efa7cfc3ef08b13e760298efa9f37014403e4f99812e3e5e28c80f09f273e4c0694f919f22034a7cac7dd0eed3e4e3bb87dd0ec13e463b18f1502b93e3e06987610e7b1cf43bb81649f1b01641324f8b812207547b447738fbe1dca7bcc0651ef13dae0698f6b0e8d3e26191806f06ee0a027c3c7d70f093e160fc815c9f070c8c1c347378e6e1dcc0af4f818fc21e027bfc24105891ede3ef87b69efb034c3b0873d0f7611427bdc7e10ebd06a604981a89ef304947bbc0d30ec23dd639e877702bd3dce094816c8ef31de43eb87929ee31dcc3ef87469edf1f843b5426f812a09ba785c0971e151d0e3a187949edb013c03e426f863e0b02133c267004209ba0d6c093026206b27b5c7df0eb93da602b80b69ecf08fc1404f6580d6020a7b1c06f064608fc1414f6186323bba7afc023006a09927aec0551dcd3d6e088807c9eb3024c0d64f57889a164a7aac6f1085a17642be47098de21c227a9c24904961baa7a8c6ed0ce61c127a7c0ab0a013d3637986fa9e9706340dd4f499e1a00da7a3c22507c93d1611083e49e870d2413a836c9e8304dc3754f3f80ba09a279ec3b5076e0d5c15f4f3b806200cc3124f39849e0c8415f4f37863e0af279ac31d057d3cce2ec86ad087213da798c4190a9b00643d687df0e69150e2a180dd0a993cbe00f803308853cb6121824107713cae1da83b9012a090418f82be9e5316342c3813a9e4f01ac089807c9e4b04b40a74eed87f23bb2791c0970a420fe42624f218252053a78fc14f006209aa78ec3bd07713c6e2368be09e3301ac088807e8003002400280010a0e11b4228815f1e2f1ef478ac7d70ef13c4e2318f118caa1baa787c0e301d200da786c243048a1baa785c52309893c260888f07840e08a2782c52b01e13c0e37285909e03044477fc06b00f908ce0948150845b08cc06c822c9dfb26941de8a129df701ac24780809df31bb43844ef78a3a152a77ac3431de703ac1174ef180d612340404341822e0d02777c11706853bb604b852109793bae10582289dcb025c1f98ee49dd3146c038847d07e2118a771c51b1dc53b9e0358115091601fa772c4d90a3212f2771c4850a951bfe37a85a70dfd3b862ee83c10e413b7e2ee87209dbb12842d94edb8d223b6619082c09daf091c15e4ed589421a2a769c4a10b713b4609c81a69d9f1b943358667064a0a02766c5a30e013b2e37a86fe9d93157c2b080369d8f1bfc36a835c9d8b0cd43674ec3869e0f1c1cf4ec1848e0c741444ebf866a0b4a75ec2750525) (ReplayFast.packedGroup 6 0x1bbc32246478dde191a2c2c6f10b09160637885808afb1bc42be45838de2160a040c06b01011c1e37687068e171bb4385479b81263b420d3c093034d069604981a48357024c0d5475f822a3e720afc06f1d81034e1938fc280ff057c03f8e0d1c9a353c71980670606022c11e87b11b1a07c40818f5b18ce0b2c0d982a50f361e843f087d30ebe1d64069809d007200ec0238ee7179d3d6e7268fb9210539760c08e928f6338cc11e8d4f01163934181908d19a21ec463380f90596010c0da8fd88f63079484247818d5a1c820f2c06d1eb501fe0af806d00fe1e043d88d47177a37d47138c55011607ec031830f073608f407a82a90f361e843f087d30ebe1e1c06981e520fa35e40d9819302da08542f18e5c8f6342dc85c87b1211608f4147909b860a2e5484d8b568f63022c1828def175635c4622839b01fe06cc01d82cb0f6142de85790b7217342ac69950b7a11a081c182806d03f60e6c858816d060a08f408f8fd7051e42d65b581b516ad42c60468c45196e0b2c09181b5054e3f6c0c7508d840e3dce0368f728f0301fc0af87811a8e2ef46fa8e27011607ec1cd8063061e08f4154879b0f421f843e9875f0f0e42c46bc80fd01a642cc6618129011601b40b68215211a39740d785e3032542ce04581230362063a858c06d040e05b408f90a88f0301fc3c090afa11637ba856c621006d429e0c08e3aa0ab05fc71d43298d7e0ca23c0c07f02be429c3c090552155424e0c08d58a0ab08f4046830507360aa43cd87e10f4a0a3c0fd830521262e523c0c08d060a01b45d58d331ae203fc0fd839b07c21e2c65b812902da036485687e10f021e6c1548fb100264152856c7a507951e2e0bd81b10f16089a853c07f02be429c11e8207060a01b40b6811f215242ae1478b86a153042c81e8fd6a14f057c699820700da429c0b64785840e023411481af031e1e143eb879f065e0a9a853c11f073607ec0468305010606bc0c787850fae1e7c19882a6a14b05fc70c4083821608a203fc15f00da01fc6a38df51c4e022c0fd839b061e08f415487a10fa61e1c7dc8c5503ca41f46bc81b31fae048c0418cc2a0fb01b4103816c83cb022c08f8129031e06d4661407f82be0c1403f907d20563ee485190a083c7079438f81e2a147014c1458dbaa14301b403e812901073f2c0b6407d989a35dc0818d3f0116019c65e804300fa020c71f8115090e123471c8e371c6a141c2678faca13f14242898e39090a38da83ec067060a01b4046823d20563ee483e8c251a4e03e416581f5054a1e6c3f0875f01a60a2c6968d5b00a601f4041909d822a121c6ab85071aa5426e07c82cb0366412a83ec305047a41f4036828b02da03647e5807d20f6014c7eb8123195d41f608f81291fae41ee83d81b30362303283dcc35036a3282825c08d07360aa43d087d30eb23f5c002809ca05701b4103904aa0270b2c1648c3a9faf02340fd839b20fa063a03fc3051bde34cc04681fb073601fc6b881031f72311416581b3054e1e843e987590f0e41ea3c5c08d0f1e1e2c3eb87e10f3e1e048154fb9809e01b47dc407f811a01b4103816d006200ac00f811f025232dc03f8c4501f20b2c02181b50f633f5c153407f80da044403f8f0908ca044404681af031e1e0c3c287dd0fae1ec43cf82a9054e005c0038239058e36bc05d84c704da189c217841b1c1d057e0af90131c1a39346a78e331a22019c181808b03f208f484c8d8d02063e3463382cb03660a943cd87a10fc21f4c3af875901a6027401c80471dcf3a3403580831dce120474885071d1d4266145908fa0ae37627adc04f1eb5404e8098d471bea389c683808b03f60e6c0928067061e08f41b4908ea0273e3480e90131a7e341462680f9051636ec82b8d7707c206cc7eecfdd212305dc71d4fdd83f63fa47ee8226a027404c1c68d08a0f70274002818ea02708f4046830503fe0da48439013184a349c16583e1054a41ec3cd501386d207fc11e808d060a0e6c154879b0fc21e9480983e1071a3612843d077051641fe78080531a5941de1b481ff047a023403383050736424280ec30500d637bc6998d01188a02340fd839b024a0b2c15387a10fa61e1c0c781b3036a35c465b81111f353fa60fd806706d23fa27bac0651ee93e3602781091dfd057e0af90868eef00d4019826d1e66055a39ec08b20fd057e39e90771bea37bc5d58d331a0202341cd81fb024a3e340c7815f1ae206c465b901d00ae023418282a9054e08d411c82c704ca36ba0afc1af00c60c140858fb10f3a1f743bb815e9f63023404882a9054e08e41638fb11b5d3e361cd808d060a1e143eb879f05520a9c11a8239058e3e346d75097824a07ec031839b060a42560b2877b0f520f3a849c3e10795423602b814ea0ef0e3483a473da10e1cf483b8df51bde2eac6998d01188a0c14046839b03f6049416582a70f3a1f743bb806302bf057c840c1791c311cf68409087011607ec8468df51bde2eac6808c45060a0e6c031812505961cf4153508d83f6022c033830f211a389c683839b047a4246092908f85521cf639e879ca11b0c3c03381fb0116422c1cd823d05521e743ee8777051e2dfc0928164a1170a3c5d9508982f238ea843ce0d210b3934841c28f179d42066998b87051e351a83fc19520fb3f6c154507b8fc21e941e65079877a)) (q (ReplayFast.packedGroup 6 0x4943b98f1aa117043c27780baa10f11e470c508587e2111a841c1771c3141de35582f8a097011411c8fd5813a3f5415250419eea0a9227ac30100fa13d462282cb01f241045d5904b1c01414e0da809d0eaa41467ca8fb4a097311401d8063041202348258ffd1a020e340fc83651c3205e479c87751e2a1d4c3a68763013a028403d81af0a5e08a408c8e16a097311401d8cb7036a02743aa8f95071a0d941bc8d0102e23ce2820c7a5196e06d4021809d0ea21e64152823920ae36ba27ac07d041213d40418cb71c0241046d7805906ca2c1c1bc837120b234045d5817101fe00f479c8e1d1e2a1d3403d84651c3211dc23c8e0f1c2e393431e84ef088941061489059175539361fb83f50dd513d6085807d04122c1c82c8bab052236bc7008e1d010641040ed81dd1c9a386465b805905e202ec27a86a91c1e1614198856f13854106085902d841208ba726c7210eef1c0c1c7407f8e663be203ec07f06ca1ddc03e8e4d1a8e389c185839b03f608f480ac2a90f3e1e9c1e74fdd8e420b1c31d82669e6b017476b8f2107151e9608883cd80a23bfa19bc1b50f2901f63d28777066e0f34719908b189a35dc69f828b1b762c44181806b21463cd4682807d0252053c0aa85db0ab607a478683c10fb93cd60d980f907c23f721e6c3370eee0c0c3d2807f06ca08f479a879f0f4e40541e68d4ea02b1ddc03f8365047a0c0c3d28f35051e0a2c80287590f3e1e9c19b9041202a36148168e66a083426c5e75015a08203e416590151b1a376474b81b300a602747b28047091a3a3280ac0f905963d6c80a83e1035e41ec6ce8d6500a23c7c1cb86751ec9410661a8c67205b0f847ad4f35854a3cd41658c24866f1ddc19b902585160a3c6dd905717651e4e3c98f1502c90cde3bb87a500fe0d94812833705160a3c6969057170d0cde11e83031e6a1e7c3d3828b051e0cdc8478bce866f0a3c145823d1eb60cbc19b902d16ae2e7c80a81af216a3cde0948f36a05b3c2478081af00a6405461d50258eee1e9403f8365204a353c67490872155409611e83031e6a1e747ca828f204a42645e75025851e0a2c0fd90251f622dfa812d05720ee33e279ac2a9054a0e6c1658c668f4b1ddc03f83651f1a1e947268d471c4e2c6c5de830b073608f4154879d0f3e3e547c3828d1c8a372472f8059204a35e479a8cc32052341c0948155029e0e5c2ed81df0e061c8431d82f104cd40a60ba8f38a04b0d94713823d1c9a0c2c6a39025040e020c6618123215140960fd8e2707360c2c11e82a90f3a3e547d88d068f4b3e343bb87a52115020e0ea80828f4b1ddc7c6807f204a420c11e830306ca0a3c5ca8b8707c20e6c7ad82a91f5e1e921e6cd2707c207d41e65025a10608f41818365204a081c1478b8701060754854812316d5409611e8303051e2e1c5bf839b03f6049480ec2a920371e747fdcf9502c91e560918fd68f0b1e54229477780fe0d946998e0d1bde37d41cd830b03f61ddc62290b1059603e4153879d0f3e40147ca87a70eb23d6c1f08d710f0a2eac01d809d035e3ec468081291e6e0a446d74fb1824a05923c2cc4501f237bc1658d33203a415c7848daf035e08e480a47779a6638340fd8def06160e6c6fa807f06ca02447c68bab01fe425c680806d0f0a35c41f083c90f161e9465b8faf00ae04a415482a7046a004c11c82c7006e3fec6d781af1f6202fc08787768f0b34cc84b8d01040e020c3c281d5196d1e1669990971a02081c0418d330246042c84b8d0103f60c2c1cd81af0f0a3fea80bc20321291e2e0f8878aa02b0c2c825477780461dda7d5c0891f553eb607b8fac9e2701c47894741811a1d027f6c50d20813f5e1858fd6854702341514fd9811e405a7dfc5170bcd3ee6187902c9f6f01a47db4f9f8a1e3e7a7cec0891fd93c7e02e8f1e9deb045c77a4f9b80e2414a7b6c1131ed93e1603890509e3707cc80d47e18a0e40923efc08920511f7602e82648fb711e478d407b80c601ea0c7c08b031d028604480a0814b022405242a5811a0a920c8c08b03210656045819488ab01a422a445380d2114a04ec0890139129604784a488a301a4228445980d2116222bc06908ad064e045819284ef019c13b416580ca05920b0c06502c1058e032816282bb01940ae44a3811e128a253c08f094d027e044809e8147022405147d98a761342154c08d055112a604784a8854f023415347d780da3e6a39dc7dd0e751db63ee876c8fab1f7c80a47358fbe1cd23e1c7df0f851eae3d587da8fa71eac3ea47b58f561ed23e8c7d30fb11f2e3eb87d08f5f1f5c3e5478f8fae1e3a39cc7e10e711cfe3f087ae80331cfc00c473b8e76006239cc73900311cd639a80189eb70e6c0fd830b07913ce609280651f093cde02e814e9e6b07c48594f2584123efa773c0951e713b8e04a8f349db7025479b4ed780ba3c92768c1151dc53b0608c8ef6897b025c25e40bf812202fa05dc0910175190e3778642850301bc14044bf812e12fa261c09709850a260378288850b01bc142428380de0a0a143c06f050d0b1604a82c4857b025415e42bf812a0afa160c09505811ec604a8ed68587025416147058dda1c122bfc6f10afd1e8604a8eda88c701c4231416d80da05b2042c06b010902e604880b8816f024405b40bd812202f2320c6ef0c81192637786488c8b) (q (ReplayFast.packedGroup 6 0x28c6268bb302060a2c6dd8e3f00a61d7c71c81b31dfe3d9406d80d9091a42e471a8be5899e027a051c0a318d200e45f290d72082010c0238f6519a63ff468d848d1a25334e66f848d19a52f96634817717ca05dc01c8c71008e3d9475a848d1d4131a611e8303215e31a4820cc1b1ffa30347bdc17d18e131a6181823d215e05dc63840a3847a07c404581030606019c1458f7b0072410486b8c69059606cc0218047054a3ebc8028ff30eb2028c29890cf1ffa344c7ae8d16a19f336466f8efb822a3bea634c03918ea306c7fe8f65181a12340258c68a083019c181823d05163dec00281f1219e438c1659040a1c700e40f88c7518761d7c6378f65090e31c40008c6aa1bb17642bf4f7b83e2022c08190af16ae31d461d80530ebe31bc86e8c1b1f823d9408f8f7aa1bb1d7c637805303e2022c0928f651ef712342438c691ef631aa86bcb5716fe010c7fe8b6aa19f0494045810316ae0b2c0d990cf054942be08181b3204b0b2c7ea4f25853a0c0c178807d204a34fc6128d27059603e485590571e4a34b40d7904aa04b0a7457590251aed415682a8cbca1071d1c7bac77321510a76699829d1bdd0bc603e8f8d05e237d46a38e27177a019c11e830921aa35e40f88f751cb20a346e48e5f215e420c6838ffd1986048c0d8839d9fb60e741ae50af80b2010472884ef0c7a12242229099806a09aa841c12520ea03f40f88737011607c40929075173e372472d847708e2394472a8059213141d60bd817519863ff46834f758bfa396a5f4cf0d04d52e7e24184891caa39441f587779f6a3c5400c47358a361512278c10b0a950bc67c682f1215d102623c8e3a85e33e3403e808d0602438c033823d0812043c145828f173e2e1c5f4805915d6040c39a8ffd16fe078419882a521ba2e1c7fe8b7f024a016455b879d1f2a3ce41b2877705de02dc0d790ce85df0bc4177872083c3043c0f084f101711cd65b5907506022e1c5b581b10246040c04690cf21ad1026871823d00ce3e3403e873501e6042c145828f173e2e1c5f18b9503e243a45b58ffd16fe049486e8ffd16fe01641808f75054a0b1c3ee8267210600c40d78408a1d307c40d8907521070c040469083054a0cbc11387891a2a1f52873c34f0741436e1f884428e6b438c11e8067060202347c6809100fa0a3c5c38be315d607c4083873521b543960c081751a31336e0c08cdaa1c70a7469950e18ade052286fcf2d04c943760bb8be48e6b140c28485070a162f9c5ed8beb042e01c439a50cf83e21e743cf8faf1f2a3e1c7f981910bc62f9c3948beb0a2a3ed45ed909b8b1a2dfa841cfaf1a2a3fca66ec50319b214242858cdd19c2085c39a507582fa2f92809c1491b1f1dbc00c4aeb853a08f4180807d05160a3c841901315d630d45ca8d651b3a0b2c07c8053054a40143ac82f7217a3d940d7848d013a011c6c75013851e0a2c11e830121361e9483a90131ffa0e341528b7f06ca1e740fc81251ff5426e1809013054a40143ac909b020e03e486e8b5718761d7c63a509ba1363c0482b8f250072433c61d50138596404c82b8b56a1bb2f8c82b8de2a1070a3c86a9082a18343045bf50db8eca401486b50d9821608c286bc3310549435608590d1841208c2639c5090a16434463950d382fe31c2868c72918ed433e0d7809c9b3333c40bc8d98a19b05fc6cc4fdb831e3f6c15450cb9b2e142c2848d9f0e52366a864cf0d04d9431e29483f108c543160298efea1870f7c193872aa18305cc5f250bf87d6114a85ac6ab05e942c61098f7285ef30d483d82f7194142a60fc81251f69426e5ab90b516d60bde021809c85e70bdc38e82f2a12b075411450839f1a2e52808c265048a1a8a774c3f108fe111a68ac5090a162f9c3948bea8f171aa43904735864e03c227acd131a2e3ba468a429d80fa13d46b890831756380414e817b21510a768418bab1c02040c14e8c4521620b2c0d9803b1ffa02746808755024a430214ed0831756387470082911b5e040c583830100b24044163832f053a32dc7fe87dd1a02099c01881250c7610240d781df03c23f7c39083650eed102605b8157017e043c799429d80c607c404681b1024600f43c58227053a1e343c487350e961db41f4807b02921194204856d1c1e18f422350119c02426c65b8ffd1a02386484a87470bfa17e470b8e1b021e147485f807b0082383c2449010a17f043c23284770a8a13bc707509b9b5e42fc70c812300b2430c3cc82a5046a4314232847708e211e484d8e0ea18b00f4091807b0e923dbc13581490c7a15bc70750c3807a1d1c3b4807b0b32052285fce01035e06c465b8ffd1a02049470c90950e8e42fc00382a50f3a43067ca8f1aa17f42fc03d84791c2d42fe02c8b07021e02dc05c82f105de13bc2788e0f0e4211dc381807b071e1d1c1b287731e7142f678f8ed7029e18d485dc12f0dd5420e70090bb217a32dc7fe90831a0142f60be8e18a1770c040818f8d188a0b2c0d9904b1b5e014c0f8808d21623ff47b28fcb1dfe340406d811500ca385c85c809d000e011c1528e0f1f5e12047f985071c2942e609281f10eaa1d447ca877f02ba063c1b290b787320f7a858c3010206311416581b3209607c47de90b0a167178c2d950a9996e05d47fe8d00a14718f4133509b9c2e385484cc63d09de425e1f88444a12b) (ReplayFast.packedGroup 6 0x1e747ca8fe90fae33c25f5c309047a178c5f58bcf073607ec19b900705522dac5bf879f211a1e9c6cec365079d2fae184873717d6423a635c31b067d2fae11e833720e21e9465745e3861208f40d781b50bc62f3c1cd82a90f3a3e547f48f0716fd178e2f187a519a1178e184823d07360aa43ce8f951fd23c243d28c8085370544184823d011a019c03e829b1b3a386c6358bcf16ae0e6c803809105522dfc3cf8faf00da3e1c7f981930a06178c5f382150b1a03c45ed831b0a2a2faa635c151047a37d46354d9d8536054411e8d9d179e2d5c7eb900702462dfc5b582072129367614d8151047a4164635cc671fae401c0918c1b0fae303214dc151061208f414d8e1b18d62f3c5ca839b05521e7c3d38221079531ae184823d1f1a383c633429b853606bc0a88309047a02340338c6b179e2d5c1cd81fb01220aa43ce8faf1f2a3fcc7f4850316fe31de036906498d70544184823d20b2319c1cd82a90f3a3e547f48f0918351d060fd81f91a210a6e0d7815100fa0c6c779829b179e2d5c1cd87410a6b0bac17683b7203d0a6e70d831b061208f40468067053614d46338c7720f60e6c02882a91f5e3fcc28a8c6b090a020229ace1b063606bc0468fa9009e0b1c17582ed01023b4415283b70d42123c7d78ff30a6a0e6c74c85151d1d14d650882211b390a6e18d8309047a019c29a829b18dd14d670d81af061208f404680671f520b1c152879d1f5e3e547f985351c29386e0fd81f11b1938567488d971fd206c468b87d719b1383e83d839b0fae0aa460d879d1f2a3fa23a0c1af1f5202dc5ca805703622daa14dc08d18ce31dc1cd81fb0a163eea0a8c07d1a6637bc72d8bab02a2311401d80f50e820c647508f251ae207c470d830d1c3e0d0c06e811b1c2e383c03d8f9d0e8e0a6c3bf818f0326049c2fd85b29c1f119423a846f1c3a383c70a83f10cb2118a70dc07d1a6637bc72d8bab02a231143a08f251ae207c475080f50076018c04587371b5e3f7408d8e171c3601ec3a387490faa1d4c298c531013d386e07a803b00c6119423a846f1c3a383c70a80610c7a0fc470d84450ea2131c04f4fdd80fa389c3a04fd58236151a792c07d1ec21d0270dc08b0faa142c2848e1f0e52386a750c1af036635c4739c117205939461868fa48e83396c5d58151188a03d401d8def1a6601f470687411cfa1d443a3809d013e01ec16384c708ca421c70b811b067603bc2a247419a660544622807d035e06cc77a8d7082a301f40868e2702a237bc6998e0d1d4234cc6f787411ae2383418581511cb62eac07e839b03e239f43a3807d021a022c03d8e51201236ba728c46500c608e41548faf1fe6140c2998fd48e83054403e810d1bde34cc79281d5196e39440918e731fad054603e810d1c4e01f408681af1a663c946b881b1196e015c05b82ed05d60b1c05c8e5b175603f40f88fcd1b5e387401f8def04720244031808b1c1a0edc185839b05461e747d7874b1fe601ec28184651fba1d0408f81250316340403680f102a223ec10a85d90b991d0623285031bde1d041f4844f1c2a118c32c901f8d4224027eec5030636387c2858fd58a96385a792cef500f93c1610b83de9d6b17643904ea1800a001c7eb4e7d87360c2c3bf87991cbe004c1544e73846a08e480f8dae9cbf0e6c0fd818e9cb734cc03e8df51cb635c462280f70366044c6f78e5106161cdc8388dae9cb71e9465b8c45022637bc82b8daf0472395619b8e519c1a389e18c83429beb076403e4dc98632085c8274d79842e0e72689c61b0d45341e2ad8f54977b0fac22841d980d63db203ec07d03b23912069c21300da034a5cfc64b08c5076603e81d91c592bae1be86ea873b0c9c78242f18c2a1a8a14ec76d0ea9076603e8d49053a08f418181d905960a9480280f9011a019c03e8aeb03e206cc85787651a3600e40238bc71cda3d7473d85071ce612047b241d980fa317414e807d1f1a41ca051c1811cf901f603e83c505e2028c6fa8d471c4e3154184823d03b235e40f881b301ee1cdc6e4839d177a41d401d8d1b058e099c72f863d1ca2396c23b8b9f00f5330e3bf8190973f03dc3a6878f07c6089a1cecc551bea0c246a38d79036603dc39b8dc9073a3ff46838b9f02ee396a5cfc0531dfe045472c80db1eca3f2c07b81b303e242e45cf80471ca2120472d80011ca92e7e04e809f058e133c13282671ca200c42198154873b31546fa83091a8e35e40d980f70e6e330c6fa830903e208f4091839c8e6f0b3482541d99c4e351c62a8d13177a1cdc661823d06122c6c1468dc91cbe01741cb90bd0e0606bc0eb81d91fba346a39bc73702fe396a39bc309047a06d468d82c700ce0a346e48e5f16361cdc683837920fa00c400f8135026609a431a86ea8e6f06d4091808b03f2396c01d80f520a21d547d2809f0a06131c39b8e5902322e7c2a3473788f21cda68dc03b01ea3f52689c20919bf044411840a385e201f414e806706063c9408180a31a7e3094046823d05960a947d78cdf19163ff467481f31fe642ac1818d3f184a08f466f8c8b00a23bfc7b2909d1ab5337e08181b700864092051c28f014531a61a5839e8147028c63490911a0a3ff4669ccbd02fa38ea634c0a31766086c1818c691a0a0de47e0801f214131a60518c4d176631a401c80471c6a3d942468e3e98d3)))) (q (q (ReplayFast.packedGroup 6 0xba618c8d3f051a36ec71f8fd11a32313471c803b05d23a8471a863d04ce0b1c2048f9c85d306bc0d98e731aed0b960938e2d024e34fc71981fb02a20c3c175808b1622019c03e828d1b7638fc6748c4d0a660174639852f1fd234140948f3702aa176c0eb81e90e3a0b948088267072e19d431e89191c6a11dc71d41d79e6e017409481550bb6075c1cb87030ab61c8478682e90fb914be01d87751e2a1d4c3a68763013e01ec28184c708ca14bc7ea8e3898e706bc6398ed707160e32299cd3f03f60c3c0338533022e046c6bb8e390bfa38ea299cd3f1b7633a46268cbd036a022c684803b1f3a027423287510faa140c299854b1c7133a6086900898e706bc0d98d77022e3c1a175c1271a7e01f45d982eb1c5a0c640898e1d1d1e076419d8d05197a313416381f9024a010c82944f5836a06cc65e87a51aed0bae03e8127176605447198d3f03f6044c74781d9197a313409181b509ea31cc7c082eb1f7a063a639c1fb061e01ac04580670eea3fcc7f485031a0a3bfc042801d213e03c410a8e3c89eb34fc0ec8c4d1d1e32f40da81fb061e022c18d8e4109ea41c46dd44f5989a3a3c65e806705d63fcc28585151c723b4471b42eb80861d4c12b809c824f054403e823d0612049c175831909ea31cc612803b19d2346608d834298e713d418c828d1fa234b227acc7303e207e41468d5306320c2411e8d59186a13d468c4d5998e607bc5cf4d5386323f4486a8d6498e70c2411e8067089e31ca6a8c47f08c531ce6398319011a1d948028d5098e7389c08d831918e6354c0d98d199a32346a6a9c11b022e432a639cc7318dd353e036821301e1113e18c906c85d701f41758d4f089e07bc0fa8d27173f045c118444f824e0bac03e81510e82309401d8d4f061208f42278b9f01b6046c674cce900f61d1c3cc8d51854a3466163833c99d3355c23c8d58973f309401d8309047a354c6ad828d1a5a3094184823d173e3f74184823d1e6e33a41b48df5054a0b1c133863d1aa211dc6ac4b9f9a4e3094184823d191606dc68c444f9a9e35241468d2d184a00ec184823d022e2e7c2278d5380f61d1c3cc8d0905492e7e08b8f34889f045c612803b061208f4645844f19d23f74783444f88ca0c2411e808d00ce0da4090815d0eea1dec78a87390e861d8c1f4844f04ee140c5cf8d528e83043414690091a590bae093815100fa0bac086811702361d046338d8d1d2206cc7508e8d047a0c2468d82c70e6e37648518e969d4300ec23a84cf1ccf01ec68bcfeb013d1d0670d8309047a0234033839b05521e743cf8faf0e963e547c38ff3051a3fa427a8e5f000a048c03d87411cce345c7d485331cf5345e2998d169ccf14cc6f147418a66336227ad07b1e72306c0d98cf085d7049c0a88309047a01f414682eb03f6386c3a08dd91e0e40240d78d1918cd0bae0938151051a0c2411e807d05d613d46ec8e6718ce3a846688f35871a3cd47eec1af1a313a860da8d199a363426163834489eb01f40a88127051a0bac184823d011a019c1cd82a90f3a1e7c7d790050e963e547c38ff30eb23fa428184f51a12346479c8e5f000a01ec2328ea11f52317404f84c70a6e151473d4fa980ba04a479b8155071a176c1ba81e907761c74172901112013ce60d78f37187606cc6b24d198a06306c678803b036601ec04f853308ca131c2a28d169a1341ec72f8005024601ec6068465013e131c29b854519b113d60a88309047a0e6c154879d1f2a3fa43cf87a70f221d2c03e8127051a0bac79c84f51b3a423227acd09183600ec1c6807b06ca346413b847908e211dc32584f49e7313c4792c20704613a6661d8337195d13c660d833719010bae17590091bb10bae184823d011a019c1cd82a90f3a1e7c7d7874b1f2a3e1c7f98fe91d3213c41758e5f000a01ec8048ea188ca140c299854b1bc5338610a816c85d706bc7e68d65036232bc02b80b705da0bac1db890106860c6c35044f180da140c048820701e20c6c78381af1cbe0014091807b08ca07542818ce10a1613c466c4e99a01233e270fc6a90d45049e0a8807d024e387c5c381131c4d3a3e08983cc9c3f0c2411e8e2701b2044c086811702362d5c5ca8be3036607c470f8e5b96fe2f1c7fe8e0f16d60e640918fda9c3f07c418c8309047a023403381251fb60e641ef83651e723c5468a8762853740f414d4e1d9f82007c77f419383263fca70ac6150c81383e109831906f20f7a5f5c1f103f233c2298d05918350a6e1048319061208f40fc81251fb60e641ef83651e721dd40c9c33b1f5e0b1c152412782a20c2411e808d00ce01f40938113021a045c08d8b87179e2e545ab8e1b17c60e6c0d98fdb055239f40028faf0ea214c47f9412782a20c2403e81271a9e2e1c0c98d2703b2309414d8ce917d606dc3eb8c8a85370da40ec8c250326349c0fa829b061208f416682a51beb1e747ca816283270c240c981af20b230945f5c737053741c46964193a0b230940c98f0919d1064e1b481ff03261e946454193861208f4090815d0eea3ebc15282cd20fd049e0a88309047a0234033807d05362fac70d8df51c1e2f3c1cd8fd70552049c3cf8faf1f0e3fcc85981929c1f0c2439b8e0f20e23762707c3090e6e08f419b90071c1e1f5c8388cae9c1f41c467c4df581320c2411e81b320f62e546c6839b0552) (ReplayFast.packedGroup 6 0x30c0798127047a031403e82f70f4a2dfc71b81250a690bde2988c8105ee389c19b8d108a6304942f18fd71c4e14c22f1c1af1de914c666881731d25064e051807d0326086c082853303b22f8a0c9c0a300fa0ba40c980a3024e14c403e4193814601f417480a3024e01f4079900b032514d6184823d179e0e6c1b4901c832703cc71381928a63030c0798309047a3a3c5bf8be3024a03ec5ab8f8b0a6a0b1c5e782a506d2406a17bc53116fd0ba65ca81d90a65064e079823d05d203ec11481af0bc64164606879518cd028e06282f717b6028c8498d2681472f6c17b8127018a01f40518e3700fa031409382f717b6028c5f3874103252eae08d833e832730ec70d8bab025205b41b2819303023112637cf0d0fb931166458e928327386c08d823d00ce36346cd81510a2e064a5d5cc4521ca0e6c184806719e22eac6cd474197b601f4062812705ee1d040514c1b8c4642b23a0ce1b047a019c3a0858d183606047498ea902a2145475b831b1a31306e70d811b047a019c6c68d9102a214540c9d0491b3d028e0c98be718de3ff40518d8483272f9c184823d00ce023470d8c7501d603643a08215032608f403381511836060475885091d651d0670d8c4521ca1d02650c65f0dd51d0611e830907360aa43ce8f950e8233c263ace1b18de04a40b6836518ea322e184823d0736405263ace5d1b1931be8728d98988b36340ba8d10987703ac68c4be797ce05ec8664c1b9b2e14246cd4beb863603c25f3ccdb19410f2e1cd82a90f3e1e9c1e54bdb80fa2dae08b900b173d2b3631286ea83273a440c98e948e8304941b481648e6f03ac11842f7824e0c2411e80c500fa2b3417b8b87172a0b945c3873702361d047138bce8e831cdc18481f1047a0e6c27882a916fe1e7c3d387408eb3176c3904741861204a468c80eb1b3a05b239bcbc717c61cdc5e78319061207c411e808d1ffa2dfc0928e2701b204345ab81b31fb60e641ef83651a2a3e3a39bc1f1047a019c0a885090a0e2f9c5ed909b09e308f4184839b05521e7c3d3812506d23f5c10e8f5a85cb2e540f88b6b05ca05bc72d85e285ef049c184807d05ee13c4747873689e3044c1e69071061208f43ac9071022601ac7b68eff010a41ec00e848509e21d0470e8dc90b290bde03e80c5024e3a3c18482f70e6f41c46938c8b1a5a076461281b70e6d0bde8388309047a019c17b87599f1a41ec61d42f7a0e2044c035808d1eda3bfc83d801d007213c43a083191c3a0cec5f582c7054a3ebc8028ff30eb2337417b809d02de306a566c127018a01f408b8acd0f4a2e1c118830900ce0824103820b179e2dfc5f3839b175704941b49016959b045c11e8acd170e2dac5d581af21a2178a5d5c1171e0e4302566c30920e22eac8388309047a3bd40d7811720b2389c5664c3b98ba1cdc6e94baba0b23bd46968c25035e1cda0c9c50903252b36278874198ce1cdc6ec44f19fae3a64091873718190ba611e8be31aae336408b90591c4e31bc19b8e90824f03140938bab05d235c40c08e1885d70ff41fd86ea85d3049c5d580c505d603d462290a505d232da175ce0100fa03140938bab214a32dc69982e9188a00ec27881af0e8238347fe82ea8e83045c73e87511a120272278c1171e0e0bae8408d0085d30754116412780fa3a3c0934151811a0c2c1cd8fba824f01f406290711b5e08e40898d33196e048c0938d7102de06c47008d011fae3874706412780fa41c46d78cb71a6608e408990591caa3112062c07d02a2049c07980c505d22ecc08080f51c7231341468dbb1bea3f32174c0c5024e01f41748d7701ee076462642e9824e03cc0629059189a03ec71c829b810a123c71f40c5824e054403e82e901ea03143a08c24818b049c17480f5020203f406280f302a201f41758c3518de13c45668c6718ba08247fe829b18352b36566823d07360aa43ce8f951fd2306c1468c3b18ea075c62e44f1981a048c2788e3718cd13c611e839b1fae0aa40d7879d1f2a3fa478384f085d7049c17480fd02a201f4175828d19d2075477a42eb824e01f41758cae99d333a46b24e378632346267cce4d088532be09382e901fa054411e80c3018a01f46578d8d19420e6c0918fdb035e3f341468d64995f0ba40a88127018a03cc03e828d195e048c67c8ce91bb133e611e839b05521e747ca8fe91fae06bc7e68f0719f132be6748cae9beb0d0c1a280ef016a15226adc51b08c50ba6093807d05d22e1c07981d91ab3309407d8d57010a123c6ad42e9824e01f417582e89aa705542ed81e8997b156c2be453584124252299c53301ee04146374533986a03ec6cb42eb86323f4a174c12700fa0ba417585331d1e2d5c07b8b948a670bac09380f300fa07645ca810517c62f3c1cd8d19068a0c6c29a42eb85d201f40a88127018a03cc7478f2505d50ba60a8823d024e0314079807d05d2178c29981d918e731cc0918fd718ce03dc6c64c73994203dc606453382a201f409380f3018a0ba479285328bc72f3c3ca8b6a8a67031407982eb20b2021429980fb0bc63a442478e968bc708f480384f08a67319c8038c1a85d30ba483d81d905c90ba60d785e3047a3c1c175905918ce0ba460d42eb847a2f3c5bf82e987363fa47e482a885cb2dac0d88b94824f054403e812705d60ba4172452f86320d02204c5510b65)) (q (ReplayFast.packedGroup 6 0x17432351078dd644162928695080212fa881d1031196050c4ba510382820514492510180de0a0c01680f0a1ff156c37550fd80a23d9287dc67b0e0943e63058628a1ef1b4c2b950f58ac617242258596a1e7103c31450f184123a52877c71d0e3643b60f481e700ae02ea875c4b309fd42e630990b8a1d31854156869ea1cb026c26b50e38d6a183434350e187821ac405a82f8a1af109421b80369a27025c04a8d12a1ab094c7de50cf974e37f42358dfea19b37b470086851c15432e30990c188ba19aa85ece3118ca0b2c72550b98ce21902859c6f70c1a1b72857c5390d9142b630486dca157025c04985d70b99429e18487d4a14b14f436450a3882a18a2850c5dd09f9322664c8c890366301284fc59b0df54276359872ca13705041af5093827a42461a4835ea11f1284343508982860d7a843c59d210315442b9507f812e024c2e9907e9aa70244015801d0126354c0f1507f8aba173a83dc0df005605b283ac34305e5419632986eaa0b314b4364505585f2414e07080d50685412e30986eaa0870074016826aa03b025c049901ca083182c315503d8a9613f27f5c03b00f63fac3ef502d878e0f92613c1b70362309a812c0e101aa0cfa80fc6f50df930e60da8c38a03b158c2f585d0a0370c741238282a02f3dc40ae5015862e3f6a805c05b017540262938f12a00f0a841cf4fe9849a093c3754fdd8dd6093c1dc4fdb847e0a0a7ebc11b0a9135461f88d509fab14441f7864f08b13f4e32784569fa312fc26285d51a113f3608682dd01753f2610783af03493eee08b8fa9841203c27c9c1171f17082c0784f77862a0cfa7b6c24105793ce62a885b49e6f182c3164f359d2a03c404983b89deb0cd41f14337866e1142778cc1102f22fda768c6a50d5212f275bc38d1df13ace294872a9d6304640858c0e9d5301740aa4ea18d0a129274cc31907bd3a5e02590e09d2b025418f80f09d271aa434f476b88ee15bc3b5807a9d1b04dc1d68e738bd63d62092c121024a2fe23b5c76b0291397609b8f589cb701947bb4e5580c218f41354e4180c200da71ec61d0dd538ee180823905920a9271ac0ef01ba0a0c0108080889714842254e3383e63e4c0b14e2d841e0ebc18f83de868b0ebc76d42ed85da043405d433d868a036c19e4e1b8bba02d40f64e198c1218aa0acc12b0349054e0ac801f02a5383633a87049bb315f437286409b7715742be4daf821e1522225c3f908c5110622080230895367e08780ba9b3b016c27283f30885366e1a4835c9b33174c2ae857e9b2315742c14d8d811202346744d778872160a6b2c4331ab3156c2c04d278ab615fa68ac4390c8d22d61598f1c9163185434e48ab8baa12cc2e4488b8bae222a450c4050af9222e0cf85ca90b3186401b484d885e140240cc3390d9d1ffe36886288d1705342c143a58c32185c01b43a387460e942f588a0874b0e8c2f0808b011e16da1d1c3a30e6622d41d285a70ffd0e9640c88a111160e8c39988b50e261c34765884d11561bac1d2885907aa1cc41d986b30d2e1a2c45843a5811602341d286d50df522ae045808d068e0d44455488b8116023c2a785b890332064458856307461c4404780890b9212cc63a888a90e315742e44819874621c4388808b011e0234639868d10321b641d288591a23067c684c5630b953406359872a8d17023c046868a99e30ef43904ce9866a0b5266ec145037d3346193872e988b0acc34f48ab874a21621d1c8ab19a20e8c450887119a6216462287210dc231cc40c819f0bd6172a669c08b011a32da44bc5eb0e5d0e8e1d18cd310310e8e66888ab0116023c5f385b7112e1784378872f0e420f141d14cdb85660eca1d1c08b011a0efc1d1885899a3334c668881899a731cc4384cd18116023c2ed85d7112e2f9c4504cb786960e92657c241057d22ae645888b0d521ab44588c811155322e047808918e93206047808d17d531d629d84d298e7022c04481bc988b022c04483bf103206f611081bc97d7182c3464be78aa216e25edc08f0a221f525e7c091021603c25e3c01f04c92ece2ea85ce96ff016c05c43cf87360f3a3cac05d04d51d0608c822e8bd31d4c3dc45e380ca3e7c78b81648a6b06dc04e43c9860a0f841e445338dde09aa298c61b0d3913d618283e10eca1ea41e444f181f2133402380a0879701042358453066f410c03d42f7809e02e2178c13120f90ba62f482e58ac6172214dc20d02620692111c6b109fd07662e1879a83af044c0c9c0551de1049e106816c818b03ec02384cf0141028e35382f080fb01f406280a31bde049c5d98193214e35da0c9ce2d024e2ecc5888193051a36ec71f81d7211234120c9c12720aa2eca093c1271aee3a3c669412780d6064c71c812701f63db4626419382260a6a093cd3f1c72044c035808b00ce41647808c4d1c4e007401c805509ea02147198e35061e07ec267809f0ea21f54281909f0a1638f4720820b17d5028e06280a300ea028c03e8193024e2e1c693806b01ee3db461241278326028c09380c500fa07641728223178e028c07983cc8447030c184823d1d1e2e5411182e916fe3ff41e58bce85d33a3c2788e37179d0b96184823d05ca01ac0798f6d20f6389c63941d98326028c03e853305d207640828be28327028c0c980f3170e41646ac4193814603cc79281930146) (q (ReplayFast.packedGroup 6 0x47f626084bf0aba0fcc2c151fb8dae16e28fcc19f23ef172c8fac6e907712226295886f864203c2433c53b0bfd20de387872a85ab322c16a482f8cde1c1216bc23f05010b56044808d05ae1abc356882f05aa0cd443342d785ae022404688890d6220dc16a833510dd0b5e16b91f50d561ac4640888c85af0234044825f05ad47d641786a9190220e28f9c351070547c612d862aa3df096470c51ed862e0a1a8f5c031003e09aa3aec75d0006004419b51e980620eec1d98f53077e158c0d351e786e60a128f2c23f0509478e30a86a70c853b46768869ea3c31ba41c351df8e8e01ea22ac3eb08a9477629283210d321b12888c23d2221476e2b185eb0b1d47662f58d08a3af01740ab4d2b9cfe3a2c3428e309873105479b4c29985230e46954e9f88de3a7a8eac6130ccd3abe08983429a6b0ee416d8f2a8fb734d45f787db17e534d669a8eae8b8704e42e1439d80d604241ce510b809e123c88542f782120bda8e9c71f0e360ac417d51d185b618f4134c24104d1473e2ae85caa39b08440ac51cb8dd639348e4c61f006d471e1f684c90945471632c912a9dc7091c7714dc78272171c7ac4d1f9a3e0a3c6e34083840e020a8e1c1311f814706354862109621a728dfc25704b625028dec02307e644e28ddc12906ea05b28dcc2b305e946de36f86e5236b3d4c8d9c317050546c623984cf008e141c1f5913d0f721cfc2ce8418a35f0fac28380c50eaa3e8422851ad8de61bf28cfc59b233d46ae2ee81eca35317642c151a7838a02e28d2c5510ae1468e2e281a6a33b07cc8ce51a184ca191a614c1b7036230a28cfc7eb100946760818e5aa3371ba41c5519983e6465e0908fb4a32b08047da519389b23b948c8cd990885463e2ed85849d3f3a7c23a8eac83b7076c3904dc7851a371a8c6c1b701ee027a8c5c5db1a4d462602181b502910a7602180f70539461e3728582a30b17642c25183859e02828c0c6130c8145fe038806d0dca165a8bec3bf034d45ee3748596a2f311bc7404e7588f239d269ac47108de3ae2623cd350366311a8bbc25f06c545d65f184cd16b145ce0cf917186a20ed28b7c5d9197945b636a835e9d5f3ab423c8eaea2cf1ef47d08f151f4a00347da51658c26190a5e1c6e50b252ec65e18bb0a2b71a0433f86130c8d3eb60458fac9ef318243144d7b8bb2349a6bbc28d19610a760db829c9a070eb41ad4c7d8ab617646bb4b7b89661a725bcc6b1016a14023a2c74508b12d7e1f784a296a307e47bc489384b63ef2443c88716c22d3c0d98b5e910f221c5a981b51705221e0db81b116a10a7604f829d029121ee1df915a90c71d1c3db84508bd317a404f47f98d5e1c823f7c38d00fd1fae443887b0ff2456407380d70036009c43187ef0fd619d41a1826b18fa0ce48b2486381ca035c11880e70036009c681828d051e45bc135867510c60d0c6bd488790f61fe407380e501ae01bc035801b004e2ebc399870504622e64431867506862dea43dc53d16f11fe65bc887b22ce14b4038806b0932124c33a853b110e10b4449859d0ff1459e12d852d00e201ac24984050c5d37ce19c83e687970fac1e54dad8e9a1ebc2d54d1f9b5a0a446f94cf786921b72679c25b1c31329e145828d178121ee653916b10f52de65bc88190fd5329e3f7916b0b321fd25bdcbc104d60a2c5d14b7981ca035c118806d00d6009400d8b7916f633cc653817702fa45b45ae4ca799e601b4035802500362e5c5ba916702e645b46534cf380da05e40c08cf322ce33da5bdcb7b1a3e36848b38da69a3f01b40ba8d1d22ce347a5bdc06b17da459c5f94b7981ca035c11880e700d6006c013826b16f22dec8b7828d17da0a2c68c8bc0a2df01b40358cfd174605d46b44b7b81ca035c1188b790036009c13580e700da01ac0128b7b22d605541a1916f16c605cc5bb516f851e05fc6554b7b81ce035c036806b004a006c146828b22d605541a18b7b02e62d9a5bcc01b004a340c8b68b789a0701bc036806b175e340c0ba8d72a2db45ac0aa516781d2035c8b34c7d80de006c013826b0ff2096c6d94b7980de01b4035916d16f205fc63e516d80de01ac0bc817316c945ae038806d22d3156c2c9487b8b3a169443d51678cea152a8b2c28d1b99458e39f8418a2c32f2c0bb8b7ca2bf05bc5be515da2ba05d40bd8c7ea2bb32640b88cee8f271e4c13b4bc385162f0a70dc3c11c35456e2eb819f03cd218e3f7822510c545663998704a2af039c06b8342a2ab175c390515380de01b41ea8351071545463998708a29f01e45c7514d851e0a346e1514b8d5e19228a4c07100de451e309866aa28b3bfc0108280a2871d343de846f08a2002403d43c983ea0f228a0cf7102c544fe1de83b4a27b0fac2348450a27703d428785af07da133425187c70f9240043ad841b04b2028289cc155029e44de2ed857ca26b013c8855133804600a401780351d921602898c5050992128c20c912fa0021f1a896cf0f08c544ae2948462a253186c35251278cba3f6a892c6bb0c36199a891c4e522430fcc25e511f860e03e47d245c38b863d6288ecf5305013b7e1df8edea23716bc0ca4fb183f23ec288cc56508021baa88bc021029d445606b80d507e6017c01b51138b8a3bb2888c30904ed443e02f8499088944360ff81648957175425582e8a21704240405109887e) (ReplayFast.packedGroup 6 0x1b9c30c83b326821c9c8bf53678c8e4d4e129931da6a60d72074d3670bba03a48ec83bf260a4dc498e840526e54c761df93590d5a4c7432353758852191a931c59d26a903a61df86ad0bba40f40cf936901d210a4931840526ce4dc49b9d3730ae2469436d931913954dce9ae834906ba166412b89b0a6e349cc9b3d34526ce4d6e9a9870126b60d729a9c6d50df9498e1cb935281d3067c35685dd01d2498a9b7cbe71b3627ea9b6c6f50de627c2931c19f26d21ab493186410c9218641325263833e4da40cb83bf0bba4c3c356867f22b609949af803506ae08fc1eb87252512498c05584611e694dae791858ea443177435680b124414da62ee86ad004602c421e9288a6cf29ac4e293658a7a4d8e19886cea6c30cc4169535b8b464d6a9afcff504ca0d5c1d9535d8b32279a9adc25713514d66373861925b94d5e6cd89f4a6ab246c2cc892aa07b024404b80d501c640f29a9c3d523e601bc7719269a67a0eca7a7c093005a4b7215ac1191e9d03a606b80e924d2152c27b40e7a45e039c15a9340a34300d4011861723414d46260934f8a461494976534d8a761b229a5c3bf21b20ed410481e6a6930ed41db809526794d1e0498095076d4d16988843f08560efc9a1855b25e245ac9a0534381aa037c1188d52a6830efc99e8037267f066c96e533d86ae0d6401b533b8c32094299cc23103d149ee79184c124f6165a99bc53d1d8943660f390d903d54a2694484fea66b13fc087854aa6670c5415f533186421cb2997c35107aa4b841c5532d8e1e1cb2995c35124ca0f54994c3b31dce1baa993c6e924ca0f541d983210dd21cbc1d9870f245d4c961f984bea5e31bbc97853239a0e152a990c66f0e154c362a786db26194c7e29c84d0a63b094c795931b868e0d7298cc25706b94c5e0c48ed2a62b4a74322531383120a5c8fd53118bb632f292dc6ad24b54c3e37786ad1dbd4c369378582a6174a7432353099e1a0992983c14506c54c161a883d507694c0e1a883d507654c0650292ff84ae366a97ec5a31d954bee19a92d694ef270c5248a7725f30cd497bc53b0d9d4bd635986caa5e700dc1ab91caa5e30d5c30c86ea9b77174c6dd52ef87e6130a976c7330e554bae2ad858ea5d304f469352e7843e06ea972c9cb255227ea971c61f0dd54b8677183b2a5b31b9496c52df8876140296ec3b9076a0c7c15f52db9c060a3c5e452d984fa19b296bc22107cd4b5637383b2a5a70d4490352d180be1112967c09b037945b68b686fa830708940c152cd855e0bea965c35107a20eca964c5d30aba4b1e030805d0b054b1637683510dd548be91782bea58727bc95c8988a5830d441dd52af86564aba95fc3ff0b1d3d3e2ee8f4ea45f186491752bd80c2111a95dc189076d4ae612f9040a55727049558988a56f0f6439743a9a3b20ea439752b586921bdc36e48598c92190c21e8858a567171c37552b186560f8a957c21b07cd4ab622e858ea5571bdc37e52a984be366a61cc41517d613541668c38a3f3175c1df91f8a54f1b8439050f78b36051487b52a580b202e2951c349253943de87b86faa5430d7c36d8574a53f026417d529d84a60d7294dc2f705f94a6628c84bea52f026417e529587aa1cba949c3511c794a461fc8521097d4a3e3058686a51b176426c85190afa157c2ae84c4a51714642a55289898a14642805287843e181290bd21712c14a162d185a7122941a604b857d0afe0fcc834528380661312345c5d908761a2a940c12b029d49fe399872ea4fb456c324527b81da05b293cc3150589497e07580ed24bd49de08a8080a4eb062465b52738b361c02938c03300460552937c13d06bd49b62a080f0a4d300a4934526b8aca00da934c0e90989499e20084c4a4cb0f5439852638c2619b2930c5250642497a8fdd1fb0d19497e162803509894976372858ea4b710bc85c5259841a495e09881a6a4ab1b6c2b952538232152a928d16d0df9493e292924da23213120e0c221038146063379180a497182c8f85249878a44fa923c60d0d1949160b68596a48705148485241806e0d6491fc5670dd548f62b381690b2d48ee0a28143118548e60b492378ace04ea91ac06104d548ce011826aa46311748ed522f8482191a916c0e7006d48ae2178646a4531504218c4310a01489e21e922584c6191a911c20501e1488621e8500a43f096c3174e3380ca38ca90ec5990b3629ca90dc5990b3629d290cc3150685485e10f890aa42b08840dd52138a7a1b3a908c247063a0b12907c205045d48361108604a27700fc89d415183f605428a1c101228544c61f69130a23f022488f520b842e3a322f1c2010bc50f3e18583ce9fdb04047f64e9f8a5a3a7a1cec091073946e635591b8a413045c7925189824646228c1c0452305446e0fe911aa1d7175487552078de243fa7e9c5151fa52f9607d8be49f770c647dd4535808614d2151c30b05453f662888fd89f7f080c7df4fb7861a3eda7cfc0691f3d3e7601d8f9ca3cf09248f351d180c247428e3c505238d481610891a2a31b010c8c64b798bba2de2901c31b1ddd43a635590e89a23175c68841278262049a3a0c20b0e8138760898e1c9f37044c7cd47df81ea1f7a900c64f074522c635388b08b8708442e151b78cae46da0ecc21103b1078602b81e09dcf1a5c77351ff8e661cb23d8c31d0f61))))) (q (q (q (ReplayFast.packedGroup 6 0x270a36ec60b26e226241a486f525563b2c36e85a30a9e0dbc4d4815b20b94dc677a92a913b14dbe2da86d30df94d8e2f086b30e614d7e20b89c525722a429adc2971d7d4d661a49345a5d20d7a970c35125c247ca947d149251d4cfe1df8031267d4cde05891aa8e170e3438553278312079a61cc4a118714c5e2ce86008c0b14ec30253158aa62492980c59d0286495692a835ea5fb050c1b15149893a0cd416c80991d7e3cdc34284052292248a97ac3350aa549b6202862ca48f0efc0f390d901d6082479e521b8c161a228fac25b1b353f767ee92dca343097c8c4c35d0db218aa8a4c52d09f1430608881eca1670c848ff4cf799ee2922843c60d0dee1ad4328c2750ca1412e39991ff202714ac3974f2b804200c40aa453f8a7e49b276ec25f06b93af625084d09b1f044404244178e661bb420b8eb699ef291495c899a94ef105487c4a5d83ce07a452cc05702a9293e192911c948719040308264947f19d48ac4a3d8b4a29aa4f2c33513c70f8c1e292f523fd275e35985e125d926f608c823101da15224dcc6b3078a47fa4dbc339132d26ce29184c093470cc436549a18aca1baa4cccf6f0f71248e19a86cc916710342cc91a4913714ec30140e781d2039a441c9230aa60cd44de484fa6ce20c602d81ea81cf039c37784170e664c3c8ac86750cde20c4441884f149e155c518484f909e14ec3648ec50d6a2722441c8831136128429d90e30d9e0cc44d0489b9332275c51e825706623af2441c843109f213c4d38557136d213e19a8ec50d9614f435a8a5c906320c451f89a3108f14ec9b148319062210e29d8818906326e499b8a5e8c2314ec36645e5a1ae19022acc3472539155e35a90a48a9b0cd4365441d886e191220bc733077e0cce1a883d5265e4c0c94a91ff1dce45fa196c333065a1d8a208c5630dd5101e29184be81cf03a4073425d8c2620c209fc143210d039e073840704ba04fc4e5841125fe27ea208c9cb077e4c0c52882970c21102e333834d864a0a020c7c45d093104fe1df841d0aa204fc0c7859d0816153476984a11dba06242f085f709a2134c2b784112122263c20b84a10ab2280c1a69247059a0d822a6c9bb25fe27aa205d30503123b4c490418f8b3a24e209fc41d0aa20efc8d28573080a04f409f81470a9a211c2ab818f1376263c7698edd216606242f08411139d063e2a884050aae0efc0d783990ab242cc4218ed308163b740c4808b0bc217940c78783109e19c48a490b90e1e1c6c395872f03ce07ac36086c307b22f3a427c8b313c5210e54186130ce24c522acc551077e06bc1cc89eb109e2144769840b09423b740c485e10bca10440c78a030f06491c14f873a8aaf0d1c1a48843262e27aa2a6c41d13a2211c980441da68a11941df862726be27d4548889b138a227453c8349094214ec26884d3008e220c36b85570ab21a3420e829f0a99220e5488ed31dba42cc0c485e108222a3a12ec25d24e6220a452c70f0c91220e9a289bd11064d144de83bf26060a5c3088a4291074bfc4f6425d81ce49cc12e48818c261912423c3bf0dde4c140c491a5080a3ce42f093272655210e1df8f2a90631174333461184ae3afa307c5e10e5d15562f0859488234d64338845d0cd6163c77191f484bb4d140d785551086183c25087010b4e0e6412e8833106226241a486f51b360d7c02484110dae155c2ac868d029208e46c744119b3601241a48cf70c22104212ed01f09421c04423884913b2097476e85f71d8909762d386d70db61a341af835d053e097416488810bf20f9a440c5b70b66048c2ab901290874d141df93052606062414b904b14ed1f3e30986712181183e4e192ff13e515569a289b314760cd448e8553844a0f9a208cedd0dba3b4c0fe860f02464d6a203d1a101ce06bc2038411108629c44fd8a99114a229c4e58a7d0b32103429b85710aee18142ff84d10aa615540a381f7093e179c4f187ce908706bc2a888431102486c2cc8edd136217e47f18a38910315441cc8573234a04fc0a3840d0816279c4418881136229d476e8ed30bca063c3c189e38e7609546cd48439376298429e8ec5148110462cd841110863b2c2cd89e3081a21162b886d30df5210e20885510b360e648d28ecb082e10342058845108627944c285731da63b7409f85e5031e1e0c76382550e7510462cd8ecb130e277c29e8ec513ad101e9a28a5913ea2a2c5358a911136271444e8a79069214dc25084d109a6104420392fd0b4a0d7c1ae8255059a47ec0918d8f23114bf65458a7915221284269809913ea0d24302821b1b360d7c166813d23f606240f14a5993d229642d1901f13c1296676589e1131214dc76289d893d327a497e8a58a6b7063c7c380189e574d6479592dd0c8e008438d9366a343039c8d0934526be0efc982930303124d6c2f08f3914fa29c429b85990bfd4d6e94a92650e1e0c849ad536783ce07ac08580baa6bf0efc5458a9114f212849829313a6264c0a9add22f057e4d5e010803508854686939934526b545fe2c486eaa09712848fd4d118dde412a073c0e701d317ac68840e78d5a03a421791a1261e0efc2ee934526d24a2404880ab01ce4c0c8bf864704a6437c132935f0312065c01383d701e214fc27b849d26ce4dbc9ab53678d5a03a421785dd261e46849b492890122039c9b3917f877e) (ReplayFast.packedGroup 6 0x33424ffc5d713fd4e9635793a4a37b0ffc8de505182e641428f4c10f045d459e1ab91e89f2301947c844f583ea13d26fac10f1be913ee032916689f313ec38d84f89e3711d4020807a866f05d48a1846f1e2a3c6c00a8005066d4f2e0458b50a793014c7a44cd199a21caa9e3c05101014f16361872ca78705147e253c180be110a9dfc1191f854ef639683210da60edc09b81a6a7770c6c7c94171999a2f2c0b88d0ca77301547b253b7a7220cfa62bc0930122315a9dac091012e13fa9d9c44b1ab613da9d8c1690b264dec2c853af82d20e1a9d6d341247d424e049809101aa037c84953ab8dd20e129d4c10901754e9e30b842b0c810ba62eb82e8a45b0384916526d8b46169c3f851499f021d22174d1490b9e0ba410880f093c3278493653a58c320984321473781b61cda9d1c2051eb14e860f681e902563aa29cfc3551eb14e7610481e2a73700dc0cd9348a7332f2c6ea828d1c090a861508cb6a2bf0a84169515da2ba2e3c8af8b68a72f10ac2af8582a713156c3455339852e31a2714c093012a0ee26dfc71303d9315e06a80df2671313e04b9388987f30fc7148c57059a373261fcc3f05920b3c6274c3f987e0b2c6df5395872e0e0a9c9d341082127fe0ce89fea7230c5418d869ea6bf1854321935f271f01843204be5808e2f929c6c2410585290e373824314854e2e1078f58978f00c45e3538987e600da641c4bd0a4616525c0cb81194a2dbc0ba8c8299eb166c47c4b81a70e2e040bd8cf4a70f05bc0b88b98a70b0c7c16253838d0a0a929c0c3ff097927862d189e08fcb1ba437387e4a6ff095c4d2537d86460a0a7fcc1231cbe3fe41e7537b8a4e118a4f3c5d70ad606744f39379880e173a4f3c5d72292172c25f819d1e1d06660cc85ca93c327842cd89e6a6ef4d04375521b807a01ea8a6c12103e6396a5cdd21b173645346d550078696401a9b9c2571f794dc609a86ea9c5f39246ea82c91c5d4dbe1ba8592a6bf18543518ff50c854d061a99340a117016c845535d93624d662cc89c4a6ab03b4231532b8ac6452290dd32b24354d061aa8036a67f14742a25331864a0a0a997c59b0b4e2442931c5db0aba173c0e58d98a2a7454c86c4a3da4c628f49aa532b85220a2c5d35315979a392c972c28f1c114b0e86b92ab8ace0d5437552a98bb63b2401b814b0afd4a3e05a90a0a4f71ba41c1526da6ba27d2923ce691c920f846c4521b9be245345db51f786b639323aec0690eb9472e02f8154a17704b485d518b81ba03b4118484d8bba21328a9c20b03cd088e2ee8222a293175c2e444038aca100a849c23103c508660b582189fbb1bac09985929d8f08f40a849ff8ad6172a2d4c16b0b2d00a61e086150d560acc34f8029033e175c8fb8729076d00a630a86ab05661a7c35185251fba12f41f986411d8e00a4776809707821afc35c85a901520be47578fd70fde27fa7eec6150d560acc35180970d3e0f0405a85dd244e438425882fb063609841a180d7022e00dc0cd81e89d8f0acc1e0930293ff124c33f45a98d7e03c41ec8197076d16862d4859f0b42235a2d4c9a90b52236a26ec4dd0e4127de2c98ce10b1d276e0cf85ce93172a0c2508a968fcb100c99e46dd882a1b7237fc3bf07b2065c1da46dd88262982369c3d726620eca20bc5db0afd060e2ed935881cf1f9420b80e70da62a740c185a71265060e07384170fca1b4c54e818306a21b720c1c6d30fca039c0c18417153a454c36ececb13fd1b4e1df86ff0306039c3f2909301d24d0c1a883470dd2176c8a4835f13b6262c4fb88eb027a3d1c1ae85a7044a491c1e286fb07ce062436886d30db91bfe0c1915301ce060c37880e90bb6424c3f283bf0ab61bac7ee860703121bfc8a489db11d6169c1128f470df63b1c1f383c50da6262c36ec2c90db945261a491488dff27dc37f892ca127060c2ed918b0fca105c07381830bb6156c8a9857f212628028e4c9b324f51f963f281830bb6462e1a386e9229349bc2bf4f4f868e0d7a79bc6eb11c318748e448df884e160a3f2c7e52292462c2d3818311c24aa48a988ee8fcb45248c585a7267e0efc7a781830de2176c79b8d270ab605342be87e5239646b446f4f3784be0d8c79b8c39827a30e28c5c7012291454e8a992070ab6176c37883bf1e9e4c0c8c5824f029a15f4726934099ef097c67b51498306156c2ed8417077e45243788cf704be27444d288e326064cac11282970bc2180c1f386c7243545260c185db082e4522680c5e11a0145262ad8cf704be4d644c74cf786c60d7409e86d924da160a61cc4050b0927ce1ea92e09387018486441839386039c0c19273137e291419a93149387060c20b80e7151a039c20b80e9152a04fc49a46dd8b6a4d8c34441838dba49cc0c149298dce199a0c1c6dd01d2105c0c189cb027e238a0c1c9c3082e1b740c189f3125204fc49c49298aa20efc61c825f1d7e0a5c98189290bba4a3c8a486b30b66178439849f38306105c09f890c8307105c07483bf14a24b94997893102b6050c2ce81829387105c1ea89c323ea263a4e1c41707aa4ae49548a0492534aa44f548838be61caa36ec0e901ce0efc9af86dd11061c042d388da910733dc4e193052606062414b88830d66486c494825f0b4e3b1a441c7310bc24dbc44149c3a03e4b0c4f946dd878a0f5436e8a491dea)) (q (ReplayFast.packedGroup 6 0x53baa87ca4b028a2592a07d411281d54369a083849b8b37140a08143127d371646d8145117906662eb819889ef177427b4db99b7233642668c0e9b73133c2648c0c9b6f37146db83051b713716180830b1b89542e559949b156d54263779060aa0f008c231550183aa5402a82c06108913fae07a8feaaa071bb41cb8ac8aa03015c0ab549b80b61bbc378949aa9ff017c0ab549b87e6526aa7ec6ed072e2b5a551cabb285a2a8aa7dc6ed071e2abaa7cc397070953de376838f166153d672d84fb29e7005422854f19bae38241468bcca9df3c7410783b2919b23340a18976a9db1bac1d586a2a9d704dc0d254e98ade11a448854e788de119c5ec54e580aa02022ddc1130109138627085bb287d538e0108035088d53861108f4aa9bf11f432054dd828a0d7a647c6ad29b930a66148c8ea2db05048b654dd8bb210e49da54db8122025483b54d9886632f2770c6b11dc144a604b80952251535e7a28822a9ab09ac17954d38d5a40f421793b4a9a30d4471454cf812a024c1a88f1ca99b0b5c8b25453812a024c1ea92c0a0f31f04a29503f812a024c83c4f9f9f3e40fc88d54718c3651c2a65c5630ba12166356885889fb112c6ad84fca99300d4019835aa98f1ab432054c58c2651f28c3c5d90872461c68a52df815a0ef435882fb05fa0abc08d92df006d530e1de94c3055e49a2a61c03703464d22a60c095012e028a912c6af087e48928dcc2b3077a46e4a5fc2fb297b043405c54bb8c32098468a528d88722de49468222a97317ac39554b78dde1bc458b8ee9163152ce55f94b3168952d629d8920a96711bc5a054b1820203fc58e54af82420582a56c58d092542660309099088d52ae37786ed0cf1529e2418680a85b50b4a5354a98dda0e5c557542d82fe05f40b986ed072e2b7c574942d155d529ea5386ed0de224ac2b786ef243e24d2a53d46f0dde1bc4a52c59b1249528e26f810f0a32151aa50c16b0b21527e3a9918ca93b1edc3d6549b89ca1122a4cc4ef16fd17a607d93f1099617a2a4bc1ff232d525608b82fca927040478d521da43a2a32a48d21d14c9523e2d38926a91b097c49a548b828625e2a44c8d10b3a25e29f4c04b27d1521e334866d08ba1a02a42c6ab0c361a7a328c6f70ca1495e2f59256a907186ca40c6b90d3d51fe37883c10eb151f6a14866ca8f70ffc2e084c4a8f342ec01b547784be18aaa3ac2af1e3951ce35986c8a8e31ae433340bf80ae02faa2ad4551a4d51be12d862aa8db1abc321546b8e6620baa34c5390d9d519e2ec84390af94eb69d68036a77714ac9dd4de98bea1cba6dac6b90cd12ec62b19380974b36d45d88ba49b6b36d4147828d1b9d36d66da82911bf137860fc81f116e9377e6f48de10a16377a6f4c5070a2a37a2a32c71b0e3a07a2013c035005a009c01083bf24d1518e11f8794a8c31bc42e98720a8bf1c6c38f82f8a81b176ca06512f87da1294897841aa753013c9d4499384b6264a16fc2df067951762ad8d270afa3c8602f8f20a8ab017c2be52b3a5660ee28b0c6ab05660edc1d986e7026e48143514d25a8aa34948b0545b8d5a1922a2cc12b025e172aa2bc5db0b0551560db9160a8a707d40828766a027404c362545186420b12a27c6f7069f09d41a7544d9bae392c1458e08991f304464781b31949458661981b1184134960da8d2499fb45840c081751a192dde5bb818119f92dde5d1817716ed512e7a98282a89300c40a7544780760272a22d0bb029d510e7868794a8833fa415e543f8a464482a1ec5ad034d50ee7f48edaa8730fbc2868452a86f00ec03d53258a324c9204dc09b11c550c600f9430a86b08440d25433811a022c60f4c6d8a1614546365431806611128fbc035006647da3adc7b50eb550be029826b04ca1abc320542d82223c923f2c7e5076550ae309866f0c8550a6123831d05013f2e0948fcb02d9509e86c820703cd50960288f20a84701440aa54218ab616428dbd1b7202a191aa0fc3f3080d4f9e35393e6976712cc5d9541d864a0a1aa0dc5d323b118ae37e86d10c55418e030906304d950660a1859d198e42ec0aa44018dca172c2e78401080d505e39585eb282b148c25e54138dd21642a08c5a70b36236aa07c9c50b3a238aa06cec90af9502e25d85c8a813159c2c9536b9e164daaa03c061189d36be26f8daea65717ac995540580da4d240988036a807193c73c540185720aac0734f97840a024c08c8f9683b707740ed53ff8d620cf29fec5871fd14fee0e581a6a7f319746a85149807a048c0d880fd0322452403d53f78402465a9fac51322794fce283913ca09b0454035821720994fc628683ef08a1399e23b84cd1ccd4fbe16082bd049e1a729f6c13124091dae01e876aa7d708040b253e987d611a42b78418a7cf185434f51cf8ba6473a67ec17519f939a670283691cd14f961e2860ea7c710cc35790b8a7c31d3403d53df8c3631129eec3bf07694f6e24e869ca7b30d2c1d053d788d63a929eac5630bd6165a9e9c06f00da0db63738386869f0d3c1e3836c99b70ef466d53d1988a0acc96a4c458d5631129e7c43321714f363329330a287141c8a143cf83f60f3a8ccc16f2331088e05a822293b7175c4ed52278d62489a930c69924c134563568d14873b085c1ce51b9877a46e28c1c0f9230543ae35490ea8a6b03dc29a4cd18e66) (q (ReplayFast.packedGroup 6 0x30027f0c46900824fac7f08bfaa7d703f40c0807aa043046c70ec01104611d863b0820303ee38723b0c46f2a661454034830d011a1d8c3b38f150f8240843b0864f17fe47b41b2953117ee53cc9f54761811a0c3428a80692a661d82810c0692a661d9c3e09020aabb1a1435b5383861a4e0aaa9d5531f9f3f3c5ff55538c96141ca9980690022193c60b852b06361b143948683180e455c81a80f11802024c11e815117f13bee08a80849d1b3a340118c151df631b4aa78bfa9d1b4dec74693cbaa6e2ffa746c5270b1a2fdc2c3937b0c9600445619553181e5574a998c150cb23c4c60b8311279655945fc8e8d180d5576aa98c0f0a16305c8e28c1484e71d0c888420788f230420f7cf1b18110046608955d181e00442848c13041617f45fd4011aaba303c0088c07042e049660985f718210046aae8c0f2a6609cc0928bfb002255f45fb401180222ffcaae8c0f2a660c3cab24125aaba303ca99801117fe07bc6368207040a08245a78bf717f20494603808b061e0da4ab88f90aa6704040829532aaf331b45fd42738c9655e46058273169e54e4abc8c0b01da0364231957f80460202139d57f002209cc5ff557f8c9655e460580ed2afe30246a88c14aaff55c4aae8c0f00222ffc03381ef1e361d1c13a87730faa022c0068bf902ba08345fb5579aaf22fdcaae8c0f040e2fecabec2150bf6304aabdc467177955e6608955d181e141c0088bff2af22fec636820504122d3c5fc8c0702023ee2abcd55d0bfa303aaaecc152aba2d3c24780d9010955de1478bfeaabb00445ff80eb051e346460155459fd20b122a3c4d90a8d550e08180ff2a672fec6368b4eaa5754a460351458cba0a0a27dcbf702cf31b47198bfa8023036407584fb002245140b3954289f7059c5fb80d901d655c45a78eff004254b4140416789f6059c5a79571002113ee06c80eb0502008427d8eff2ae22d3a27dc0eb050200d400884fb2aa2305227dc0eb050e557460580eb0502008406c8011010250a4600808d04960a1c0f78c170a2a0c34333846518da2fec2478c0f020a53d20b3c1670c9631b45fd8c150cb6197460b8c0b09f638ce0bb8c1089f703640c98c0906ca31b45fd95330a2a0fac082846709f6114c60387bd041e085c78a812527d6304a0b3c0d901d60a0c0108efe81cb145460b401181d62d3c0088fdb1c65004660a8b4f00c607bc06c80eb0c96196c32e8c17181614540088bf7042608341038c0717f22fec189808b01fa0f2c7f98c091f5e03941409429046a300415182c706620cfc60140e581ca037c561827d2a8a0dfc0b38e4117f9004660a865b182e19746058515169e00445a780d901d60a0411f8bfd052201de1a18c028023302c60b864b03de0d940b1877d0f82115c22c8077002200547c88313061a54ac6035575aaba0a0aab9c7cb0f7955c66088ef10302081c5fd4e3397fa0a448068c0289f707bc189851509f638cc046801118021164325901aaadf0b6c19f556d86ca0a02a95d52b180155ae18283131806305c08d851f206140863259020aa630c5c80a82872a8a2ff2901c50507da1292636cc152ad6302ca988bff18da305c82b920317f955ae2438d8eaad30bac23152038516480c601556787360652ab2c1ff00ca0da43c98fa51f1e1e4400982768f2700340078792aac70bfc18b831917fe301c11e836904ee1de47d85561982e036c28585150a2e303c6058c1308ba3bda807cbf70702301a7b8cf71201d0bc610081fd03ee2fdc5fc82f117f5557ea94815f2abb196c60a555b981e55662418c14aaaf198c37555558d060b12aa9d553091e3052aa9c1150102014c5fe828b0b76300aaa8c4870cba38d4231554faa82303aaa6c06b022603c2aa5c399035e0692aa4c1f5060a1f52aa3c08d06163e9281cc3030612300c81c8c00aa8b0a34602837b17fd39067268e40aa8730141bd8bf6a0571b1c81555418bfa3042a9fc6c7180554f60888291169d54ee2858c16aa73121c60a55378cba3052826c513209a304aa98cc6d182e0c9432d828300423c02636c6b32a622fdc6369537180531b60eb8c090a2a304489e87bf0e8641c45fe8fe117fe0c44327823704ee0da463655378222021424795358d8e303aa98c1112a6254ce607848f010954c660b8111040e545c6018f01003a54c40778eeeaa6301ac818903517fe1e14600552f88da3042a96c37b180951ee291947aaa5750a4a94c3771809549e1f783ed18163024a92c48129c9548e1b28c011c5a2fe2a90c75f1829547e145828f182a2ff45a786c70ebe303a992c4d9264941362868507181a303c04b904caa3b1714791551b877e46aaa8cc29117f943467d08456a0f32d3c2388c109f6f41e45fd907d02623edc5fc8c0303fa07ec6098c0721a21ca475895178d8e305a83cc1f1024e2fe2815c729182d3ede0938bf903e207ec70ecbfb18db3d846034785982a16ec23281d71812121c2478c0b18da193c1f5878503ae3024089808d0622019c3278fb70a2a0fac1b2902b17f6301470e8c07010a1194247845320f2303aa8ac64f07d6145422c551388fe4712751c3c1015207b25ebd51317ae11bc751551388ce11ac5f64a3d947a4cbe2d1932e9a4b23242cd88d09913349464455118b0e3d4a677cd89171e05e46774c7b82f205fc0c08c7a9f6703f47d954ef877a) (ReplayFast.packedGroup 6 0x34c03b813117f2022c09a8133019e2b0c1e78c03062a0c5c6008bff09521cf43c28b4f182a1e7c7888c0a8f3f2ffc03385151fe654cc07e8c0f20422fea39ec4a900ee0f3c601831717fe019c0988bf90632301c18a8c01073604cc1dd80d30116033cac38ff30e7a302c3278785169e01d447f473d80ee0f3c6018131063204cc3598f290e6112a60988bf900ee0f3c6018319180e0c54600839b062e2ffc11e80d301de033c08f80331f5e3e0415481950d061a142d684c518190f3ea8f8bff180a04cc09a803106f655d4142436baa72118a1b3c28b17fa1b1ca908c0e867711947898c1481a701dc077813117f2009401581f103f62fec6038c6d1f760c8c5a79577180501de0158025002201dc07880f306ce301c81c8bff00ce04c45fc808b026a04cc0678033158630540698c0b1e26119423f8483090e30246078b4f182201041478c031f762fec0f893eb0bee1d1c60987d50e5254ea069c02b004a004403b80f101e60d9c603903917fe019c0988bf90116033c08f803301a6305c327951f0a2a300caa68fbb02362d3c5fd8c0f03e230143b187651fda383c7c387d1181a0e640ca85ad0d6e1a0c26240d3806604c4099813500ee00ac012801101e22b0c81c8bff182a41947e880f306ce301c0338bf90116033c3758729182607f43b187cb01a6303434a958a81a707f42d785e680ef0d9c603903917fe019c0988bf9011604cc067802b01ba140c1b580770952302c19d8c1701a614ac29283cf181d0ceea8f8c03180a383c78e833a895340e45ff836b00ee300411e850301ba0d9c603806702622fe404580cf023e149c29085291826303460b81fd0b5e1a143b3873d0f920e647ec9527169e0a3c6028e0f18050f3e6098c0d03fa54bc822436b86ce301c81c8bff2a663efc6078c172a3e38dc601407786ce301c03b8c0506f23eda03bc50301ba40e45ff806702622fe404580cf0ec61d9c7c387c906d6305ca8f807686d7140c08f80310a5214ac2928c0b182630342d7911b07de55521b3d03917fe019c0988bf9011604cc067811f00620f140fd879f1f7e32847c383670a0614a429585250ece302c6098c0d0f9216bc88d83ef07363f4c25443678f3e04d40998ac32b0a32847c3879f1f7e04c45fc81fb078a40e45ff81350266047c01980311fa2560c1b38c0d2a2a55e47858c010b5a559a1b3c0330f3e3efc0988bf903f640e45ff8133026a3f4465087a71f0e0f1408f803115863b1cabc8c0107360f3c375819506d60d9c30385b09d8f019c56186830dd61a5c76355838f3e3efc0988bf920722ffc0198133026a3f446508f87078a047c0188ac318265634606911b07363004ac19578ab1b2fe4a8a958b898a12fc2ea85caaa2b019c34186991d8f3b1c6004fd195865454609850f181a3f4437555159586163460595150a1a3032650c79f1f7e04c45fc81fb20722ffc033808b026a04cc06780330ec63284609958b0a0e1634605558b806604cc09a879f02622fe40fd808b019e40e45ff80671f7e1d8c01580250022140c0788ca11826303c82781152b13300cab9c28f169d54563628fd58d2a1baa650cac30a12144c6058ca12ab644aa7dfc02500560044079953301e2147c607479f82622fe481c8bff004a00ac0088c170f3e03cca9980f1181e146c28e85191816304c60685af1f7d3f4e341957918013efe7ea95731f7d1e7e60b813117f207ec81c8bff00ce022c067879f2b0e1d8c7d287cb1f42562460595151fa6302423293b920f156260988bf90066009401580110b1a304c6088fbf0bee16b42d78c0f181a356c29f8eec8f3f305c0988bf903f60f1481c8bff00ce022c09a8133019e047c019803115861bac30d9579180208f41cd879f05521a1460695870ec63e1c0ca85ad1e161cc2ac3c1330262145c28a8c131e52302a3cfc08b019e047c3cf8faf1f0e3fcc0ca85150a2216b46058f23181955e6162913f057d40e6a969038aaab12a41cc9554aaeb2b0c375952b8cae305281cc0310501033e06782ff00620a040679039182e0c4ca955039819e0bfc01895749a6b198437543a7a27e3b8c1dd40cf85fe00cc00f8025005600445ff830f06060c246038c031802033caa68b4f20724cf41d783a72af234d41468bfcab0b419460a557997fe0c246009039006600ac012801f0622305c0188ac30d2e490281ccbff00220bfc1878c07061230041888c1700622b0c162869725560f7a067cbff0622305c2928c0d0a52302c1f7852b1826009481c8c0f061230041818c03061e301c06780cb05fe047c01886bd057e0b1416d8399075e2ff45fc823722361e0c39d803f169e17ecabc50398622305c008851f2071560e34b86ea9fa3149434a8fd0ab03080c7db8379180d55f6561951102494b661a992d925c5546628585150a22303c6058c0d012e3e127b8cc03064a305432d8fdb2a311df60ff81750efa3dc43f0d533040f081c03d477d83fe0194a9980030012001401f815d17fa1df47ca90150f82192c3f08c0b0cca305c28583131f4955c660381f517f6045c60381f51c3a2fea9b8c35526e13f0e18d8fc29fc30fac28a84690c96114c3e0874f00824fac5fd8fe117fe4084a98d51f18053f8602083eb0a2a11a432584530f821d3c7d080691fc2300c07f829100f62ff47788fef06f6301ca148fb72a8e)))) (q (q (ReplayFast.packedGroup 6 0x4d40b38c13034601dc5fb80cf023e07cc7198e5a84e7059c60981610346034c5fc8007181601dc5fb801f004a09cc601906b181e0a8c5fd83371e4e2d3a151c16104e63bbc601427383de0596a8f8bfe82c307bc5ff8007181601dc5fb80cf02c20a8c60b864f2aca301c18c953082c303bc0f78bff02ce304c0038c0b00ee2fdc08f80c32a66550c6078c0302c20c6c18a8165182e30043bd864f04e50a8e0f78bff00ee2fdc067811f064e0c846038c0103fe0da43dd41ef83de034c5fc8139026e55d20f7c1ef062e300caa1807717ee0c8c60381ff063a300404683ce83df034c5fc81390066007c012802b00622b0c14082832a564dda0d1c02500560044079953301e21474607413581a62fe40198031011a023c6008c0d0a4a1a6416281a30989034e06981ef182e01dc5fb808b000e302c06780250056004418d8fbf026a03c4aa6811702362d3c5fd8c0f02ea141c5a8413583de305c03b8bf703f2022c0038c0b00ca033c28185250a3e1d9c6068c0f0f8204d2069c1ef182e01dc5fb81f90116001c6058065019e300caa1833b0ece1f0406985250a3e3034607813587de54bc22840d39806550c03b8bf703f2033c045806506761d9c3e98ff31f5e04d45ff82a306d2301c1b280d303de305c3948c1306ce300409a8bff047a01dc5fb81f9019e00cc00885e70b5a16bc60684c50d0642dc154436780ee2fdc0f78c1718060a8c09a8bff06d2301c3948c132a8607e4067808b00ca0cec3b387d30066179c2d685af181a1a64262433b80ee2fdc09a8bff05460da460381ef182e001c60585130e52304a151cc0301a604d45ff800718160a8c603833b209a55ca19dcc032a860cea151c0d32a8604d45ff807717ee3ee40038c0b004a00ac00885030a0e03c460781152ae5034eaa181ef182e04d45ff807717ee07e40038c0b023e00cc07783270642301c60083690736034c19d81950a1a16b460686bf098907be09a8bff00ee2fdc0f782a31806550c1b3836b169e0da427d8c06854707bc0038c0b026a2ffc327807717ee0c54ab18c0083df001c605813517fe193c03b8bf7023e00940158011054612a4079953303de03c460783690a3a14646038c13181a42dc7cf44a9826a2ffca98807717ee04d45ff836b06d2301c0038c0b0a2a07e4067808b00ca1d9c3e087650fa23fcc7c082a30c9e047c019801107be0e6435b81950d0616b47578b4f0686346406e8c0f098a408c606436b800e0dac60542a3800e302c28a813517fe193c03b8bf703f2022c067811f06ca3e3c0f7c007181601dc5fb811f004a00ac00880f32a6603c4607851d0a32304c2f18c0c826b00c40f781352a8646cc6014135831207bc09a803105460cea09ac007181601dc0188515182e0c9409a828883df00c40f783232a520a020f7c1ef2a66550c6078c03062e34620f7c64b180e305432b865b03de001c6058c1706d7145419dc07717ee022c0fc811f019e3e3a0f7c0071816305c28a807717ee07e40458065019e047c019803106ca12a46019543050250a47f9876701de30047c087c1073606542d68ed1098a30341f78458818f146c607400786d62ffc19d8b4f00ee2fdc0038369180e13ec60a80c70caa001c1b28033003e0094015803100222b0c0f744fb86320a3c601436baa6e031a19dc0c708ba0cec03b8e8d0ace164219dc07709f507be92083de82c301dc5fb8025005600440f740c78066031c23181612ab507be6e4811b180e40c41b48bfe82c3031c03b8bf7004a00ac0b38c1302c207cc0ff8bfb180e3eec8158c0282c300cc03b81ef169e3bc4a998bf7023e3ed40b08f150a161d3460b8f1b1812544c60a41ef8066031c1b541678ace01dc2f0859082c300cc063846308ca01dc5fb80cf023e05847da8e5b1e2a000c9f0416180ee3bc2063c07717ee033c08f85030a4e148428d8c13181a303c100808f2a66396c5fb81671de22d3a003c07717ee033c08f80070a06149c290851b182630346078201011e54cc7c74007803e031c0038c0f02c249dc5a7416182c2300c01980c708c60a3c9e54161800e303c01980c708c6009401580110676046c7c28fc32ac1001e01980c708c6192c03b8bf7019e54cc3bc8c1318221e1c5a7878502c23bc423c8c030ef63c540f787430e9a2ffc03d800704ed1e1e6368e8d02ee2fea3c2c07702c23c54778874d0e7a55da3bcd5330066031c231864b0ace01dc5fb80cf023e2b0c10085091f1e022c3c98bf917fe04dcaab40c780ee1de478a874d2a722d3c0638bff03de300caac8c0f1de21cf6aa18f1b18124fe460a41ef8062004419d83170e79031ea9c8b4f0ef23c543a6828f03de300c063833a83df01dc60a848308fe3bc40f78c0e8ef301dc5fb877903e62fec6368b4f02c301dc5fb811f1de205823bcc07717ee047c0b2433b80ee2fdc03280cf023e00cc19d831706320c545ff8c07180207fc0468ffb1f4a54cc607955908c6192c886877922210cee03b8bf7019e047c01980250056004456180f12a9a03cc08b8b4f17f605d40f9815d1f223c5404580030e9a2fe403d813702720cea39ed519182e199414144a9862e00c4ab643cf819e047c0188f8f05470d94142413586aa48da069c7870f52401411e836905460cbc7ad407780ee034c60b832517fe007c06d831b18060a3c77f8b4e81a7) (q (ReplayFast.packedGroup 6 0x2ffc0018007980a0ddc1c64005800604945fb80c701e60cec5a78063051e0a346018c1517fa046c08b8c0f17f605d40f980d70faa1d1c00380051cb5035e0928bf7018e045c5fd81f306762d3c0ba808d0116548c1514007818e03cc19d8207169d000e0928bf7018e03cc06e833b169e018c60381ff000e300c08d8117181e2fec0ba800317fe0da41468c1505e22ff2001c0071806000c603800d86762d3c7b38bfd007e031c0928bf7022e2fec0ba811b181e07fc079806328523004aa3874b0fc1001e001833b169e0a44147800717fa08fc5ff4007818e036c19d8b4f051e0a045ff4003980e031c06b833b169e001c13d8bff079e02340478c01181a091c0018c09280e2ff4006815d981e046c1488c02801b001c0468c01048e023c60680c701ae501c5fe833b0a5a0f24601811d2a7a031a001c3cf001a000c1b2812517ee07fc06380f306762d3c0ae8c030236045c6078bfb08ea05d480b807a82bb0f3c0458bf9011a30040068365024a2fdc0ff80c706762d3c003801102c23ac45fd817507c205747ef877b035e1ea41394161982a058480d43cf86ca04945fb81ff018e03cc06d833b169e018c3ea8fa50f123e847ca83fd07920f3c6018c09052230545fe91271fb6302c325831c87fb04945fb81ff018e03cc19d8b4f00c6001c0088c0f1d62046c5fd8c0320520f8427a8bf92a963eca1e7c33b018e035c06a8007158614b41e48c03023a30141b983cf2a7a2ff21e7c23f1c810f26063833b169e045c35b427b86ca04945fb8c0703fe031c07980dd06762d3c031827b051a0a3c5fe8c151806046c60782f185461f547d28f910e8e1e4400280131e3601ec13b8c0908de192c6a88c0a8547031c08d8c0f024a2fdc079833b169e02340068c0102ba474478a8c090e9a3c6a13dc33b169e049477841ef85b60cf2092c0c7024a059608b8bfb0236553a092c33b169e300cabb8007002254b40b640c7818e04945ff833b2ae504d62de81a6824b031c0928325182e54d40928325182e031c19d8b4f026a0a445fe8c15180a120c2448c0b182230247f08164826b30545618135181619746ad83fd1342479c602413586762d3c09a8125064a305c063829117fa05946024135824a0c9460b80c704f60cec5a7829117fa301472a8c091fc23042092c06f018e550c19d8b4f00c600440928c0f1f32303404781ef181614341f78291026a2ff46028c171fb63fbc16b837b060e192c6038bf703fe1d120f7c125181e01bc008851b01e200bc60a865d0906356a092cc15018e04940b0c65b2a2d04960f78c0b018e0cac008953f05060bc488040c7980605843b08c0f018e2ffc18b82a2818f1d846078c0302c201c400883c9018e142c2828c17181a0c6c04b80f0818f300c0639049182d031e60180c7079e30041848761181e54cc19d8b4f00c61d940468fa50f2244441e4816100e200443b38c0d012e03c418c8c0706d22fdc2c681248ecf300c06383cf18020c243b08c0f2a660cec5a780630eca02343b387ab2ab91d966018e272ae10f261e78c01047a0c2419d8b4f180a1d8460795331806058403180ef0a06149c29085291826303460b83c92b0208045fb43c9811a1d9480283c8879f0cec5a7828d079d1d866018c1502c2146c241854a82c33f3c60a87850ec2302c19d8b4f0f0e30343cf8c0908d6302c60a87610f0a1e1c606879f18120fac09a8c170a2a031c19d8b4f00c6114c7d08e371c3a0d0c6038bfb062a03f40b0479f8912151a3c3cc0b0f0a04d460b8515018e0fbc3c384530f723ebc1a1833d062a0b1c600823d27051e1e19d90788f0b302c607850706762d3c23795330ec2031c031878518020d0c18c8c072ae24344aa3478580221df68ab90348e7b50a47b382fa8d6f068c5fd40c7818e2ffc8248c170c9e302c35b873d181e1de628d854a8e7b486460a9049182e031c5ff864f1816192c35b844b181a0cec5a78c010e7a30246a8876181de0d0a39ec6850a5a144402084751b7244bc313867a8d6f30542418c11181e00442fe823117f5031e18b80c71a32303a063c64b203630040089049182e0c5c88080c718160cec5a787612aa6304a063c3170546031a2f1c0551dfd13ee0298ff486770cec60a44a9810238d4a8343cf98062ff418a956e87930cfc163938284e709cc0d2433b8676303c1b5c48f1df50d9e02a848d1ec90cee636954117f50c762838467217d0bc660b8525181a14ac609952f07de023c03495330a06091c60083011efa0bc41008203201d0a8e60a81efaafa45120b1c0110a4e058c18b81ef2201058e2938ac318061634a888bf71de21cf43a38773050a0a0c1b2832302c607fc603427387320f220f7d1ed022e2fec08d8c0f034730141b2837b06ee2fdc3be8c0682cb14541839543034630040468165182211c47f791e5180e0dec5fb8ef103fe53d20d1d01b02c9059e30a864682c330040fa9546826b1acc82c40d387e2544a067c11b1f8501de5a78077019e455c601407781a6004403b831b209d034e003802d003a00bc04b8c0d182a14346058659090644b2067c06f2aed01de5a78c03051e3dc45ff4007958600cc0038c0b01a62fe409b813900ee140c28a85130a1a305c6098c0d0b8a3f54262407784e6305c0f78bff02ce304c012802b00ee2fec63693bb2b1101de0b08273182e) (ReplayFast.packedGroup 6 0x101417851018a7a4832868c2211b130f0411686f9072e36224aac7010e3e0ef41e090d1027a349c2cd895521cf08846f950d1827a25440a28d271415430e202825305e142fe217816696bb05dc5ae50b7848a09aa851d37b178541e66778a44a0d7063471345e5a74a1792828c48329bd3e0e77693810b250c8e2c993ab064647824e9c0e126823e0a4a2c945028a274a774c0610c7a3ba27c1cf832a19413626585051f554116822814129154116495814511a140e61e390e6a06b16644ad50318696422280bc6e71ab93fbe1e083bd1fde405a815c6e706aa1792810cd371a5e0a3c5c24fef8ac61c7c38c87130bd652e48ec872f1fde0f6c2e4852505361a548108596a02f0ef438f87130bd6405c8ec5029828a230a7fcc5630bd63fe2810c65f0d89405e397820f1809403e16282f2a00b51742c9430b861e0c2c6f64ffb918a08944ad4ff99a120a6c2c84fef8ac617ac8ec872f0dd6083ca754fe18dc61ba4aa24eb38be63aca7efc1ab0b9d3cf69a38f3c9bc7186c6f14ef393523bca628c1f118a130060948c009fab0ef48b04fd3841608c24f3c03113cd2136356884c96bf14345af4fd18992480a70bc11b1c2d3f3e283957a98d7046c63548df8bb2237a6dac61b1b693f0e07a94369b5f14646d7417382e64fda5a8c1d516a12dee0e18b7a9c2b1a9c70a4fbf811250ca0d6c20d03593ee608794989f6f0f5c9de4fb380d64f227d4c467235d3e7e09090509f1f0efc9cd42e98ac60ba27c5c3f9257d3e1e123916693cf007c4f34f8583f63fe27bec173270d3dc62f892b69ecf0d4c97140a7814e48a21fdc3f107f6160a437c69d0d4614a44374f5b84ce09ac120945e9e93042c5bf473588fa1cd2794c10b234d3c9e02e8f489d3b053c0a9805f1b753a6e165944697bb016c1f984e50889151e28c8546826b084409581cf02692f5e2e28f0a97a30c8434c8cae87fb0ff45eb847108da11a45ea43fd87fa2f4423b847317b92f4674d847917a10ff61fe8e9c9e3b05340a588e08dab0c8c14346d18dfa1b4436a862906be101409e85809e371bec36890f297fb15448d28bfd0b6521c62f585d323b64a444384efb87ee1c22779c0e70d623b7a650c3391941340629e86c91a0217fa778c6270cf13b463998f509d8f1f0418e4eb183b2164a750c225262d094613e82509d1b04f49934e598c26345271bd3a105f938d622e92ea8ff31bbc3fc43fd87fa3aaa719c2450c6a1e52715c1450aed389e0a281ba9c3b175435684af085213fa70bc51f0a95383e17484b901e206662f681989bc71ae429886a50d561ec26e7c61b0c3e0b126e0c5d90af936fe2c9812913ed36e615d82509ad71ad43654d5d870a0e1c191944a85130c8c1444d5b8c7219ea636c7030e4126fe30490a287ef156c693857d00be11141fb83f10b1e164c10a91bb240d236e63689bf11b533f67a99330937f167465088d493531aa476f48dba81e236c4d486750ce626fc67989c099431b3c2fe83e682cf1a9c0b34c6d994231b2677c25b231132862ce8c7e915717ac2b188aa98ff0ce446a4c6d8672266a46dc5990b4a236a3adc04708321d6c04f4c599cb2378c1458e16866f141c19b4c5182f6452260bc1410286257260ac7650c4a3cec88b4c138cb65072608c6c10e55303e217945a8f0b148c3c241ab834a06ac10885c880ef144403b4bd397aa132c5e94c0d80be49c42234c0b86463c12604c0db1de5249e018803526ae216422348cd919a05140a08926980f14042ea84c509f113ee16d84fa980b430c3974c039dda2ffc2494c019ffa37a40b64bff8a3212f25fec4c90bfd2fee091876a97f307a402b81e697ef017402c81ea97bf035406f822e971b04bc9354b7d8256069a5bdc12b040a069a5a8c10b169f015c05c4ac38d460bec29291228fc31aa45bd47d38fa61f845c6828d1ad51f86148828b17151f4e6af8b89051e35723e8c3af0b851f2e0298f648f770e9432247ab8d560acc1de82fa8f5310ec8d4441d8c2619c420e47a78e2214023cfc1411f891e461e081e68f0f187422f86668f0b0fcc262477ba2fa0eca3b3c5f50b511d960198023029d1d8629d89ba8eb3146426f84c08e8b166ca4746b7812e148c7c540e581ca316462082c918a1142e1088f5889eb0d449cf417182e213d463f817f16f913d60bc817316d10ff65eb847517bd0f3e30d86150ced0f2631089a086d3046c77b433b99fa33ba180c55b28cd0bc6357864685471acc9f3427b8d560acc35142738966387a103c6a90d62039a0f7c10f016d068e1df86f10eb10596358928e82c71b9c1c14161864e3ea20aec4e525dd049609593fa81cb039471582cd1b9d039616782cb1b81035e3888dbe81a3083c9ce40c789be367c011929880ef0fb47504011821a0b747bb400d8d5214c2003c4e5201500161d78fc9068a3d642eb8ea28007000c19d8b4f000a2ffc1818309051a300c60081ef17f900160028bfb0006034406380d506762d3c0088007180e0c14ab58c03181e068c00640058006031c08b8c03060a301c1808c01060e305c181955f17fd000e0018165018d000e001800517fe0cecac44005818e0cec5a7800517fa057403b8c0b06762d3c284850b1826305c332816280ef0cec28385150a26303c60b80771825001611f80c701b60a0c60a91270cb603946054003800a))) (q (ReplayFast.packedGroup 6 0x16f439740718ba6364200dc01b0fd60e5a037c3bf22e501b62d684bc80d70f0405a86b105f90096061807a8037006c012916b0fe9009600d807f00e201bc0368805233e009437d86f50de61fa43fe838927a61ca43364025a4ee3b2c3f4401b80da01ac012801b22d605540b84d0d9cd2343293bc07100de01b48f08596a4d7186c91bc6b90cd92ebe1488baea4531ba42b5922385760ee2418c05f10613ab635582b3116a0edc37186e70e422f863928c44949f2f845f793d71d5924a637386e90cd6293c4944e9f8d3a1a8c190944097c33a7ca738be09c1b14f429d8a149bb319d421987050e1e1c446ec48a58cea2294706520d8dde4bc492051d58c3208fc32151aba356177438e8500986f30dc0da81b3194530de00181b1186d47460499222a377078c0738f58a3670e8417e42d785ae1f2a612c089011e30928d3c5c10a464e028b3c77b1eb143461de83b2a0c3164c5e186e91f45417e0468089011e31327e5cec90b053a261f58e889f4726849d64e8980d214547d146638dd615ae2b58569006d198674486c71c910b5e0298eff01b63f6c16b823f0cc6196c330942e8cc73f2c25486629f97014c77f80db1fb608fc868826a8cc7014c77f80db1fb60b5c11f8663285d3b3e219826a85af1234029823f04d60b5c029861d81aa3bfa16bc61d064a0b5c11f80532a1201ac86b93310cc24aaa30ec0532a1208fc0358ecf0c3a0a0c070826b0c6e4b0a767c23f23ca1204029826b0c6e199a30ececf0902014c8ea90610cce417c38d86b10dca18742bf84489d9f3b3c8b3812f06aa08fc0298eff01b63f2c7ed516780a63bfc029823f00d603548b34fcb9a2209aa767c481047e01ac8f28fcb1d9e41728b3d0d704d541868b3805320c1459e8ea84812171459668c80ef205144be8eb94ff0c8d378613d8525188931e602c826a82eb05d40bd8c7896e737845c181f316e5449e355862305621a7a6b9c1791ae544061de82b320ed1dee3bd83baa1a319c48ea44a9890e554432e80350952036c1414889812a22226e5c20f075a53aa6dec0d901da152a61ecdbd187a0b2c6e54eb58de23ad2851d0a31e0517b6035805128f106860d085ed1a1142962b18590a103084c0b650378e5a4eec3975035867a391a814c11b0a9540165af903727e13fbe15993e68cd31b9c3344efd880a4c32408c3db2789183ea3386e51a290e861e083bd0e3e20441d0860f12b20d2c77e934512f13bf61d08811078215b48228efc9e9f478c217867e9dfb20441e083a10c1e0ef4536cfc512b1294e07c8e5a92cf0d2c9a2460fa1ce183a1d0c60f21ce0e8240fc14129c10e861e0860f0e261c7c1d0881f045a054c8be8a53044a259c2ce81431949259e4b38e0d225d294e4628e0d19de232a450ccef150d183e3078fef077a0f04506895f0f3e2422307c8110c1e3d3c525855b0742295438f8a6d14a622847bc4a6d8e261c7c1e088110742183c53682c71e9e3bf40c68a4b14aa536451c853d196e1b2414b86b30d6a4f9c52b4f4f8e261c7c1de83c110220e843078a6d103e282c4838ca18282087c7a54a6d92ca207c4ae460f87820ef43898a6d0b3a183c47993c3206a38348b2460f90220b1c77e83c112ca06349ec83c50e26183a536c3c1027e40a4840481f8e0a156c6938cbd200a207c3b2847f26f5207e2ad91268b6f08440d443a190223fbc536881f0e260b1c6508efd14a20d2c0c685b714960e841e2860f8c1e3ce22dbc81114da0b1c6508efd103e3fbc528818d06961c4c1d083c50e5e1cb42f086b30d7216dc52b84a11482341c8528a389943439c40f4a6d8e3e207c5368ca10e263d3c382866f06960d7c09e81451a4e41e27a7c18d21a1328640f83bd0e2632847a787051ea219bc8808cef1431449ea2e85909e9f20bc7a74ca1877a1c4c382866f19423d3e6778a0e94db3fbc3898a6d0e0a19bc750ccef149929b640f8fef1d4208740a08a6d04b60d8a536cf4f0e263d444178a6c9e9f169403c81869d431c4c7f78ea1105e24b2750c3bd112623ea40fc713077a0f0440891a71d423d444ac8823103e449c449897e9d431c4c1e0881122ce3a848be896e9d430f04389881122ce3a848d9871307821c7c38c855b1a4e4014382813d0eca11847a78f12a36746bc4644ea19d4216742cc88c49d433a842f092ed0c021acc85288c49d433a842ff853d118946be1128df2a34f1c4c1de83c11022459c8d38959129e46a61e38fc6a34f1c4c1e0881122ce3d44382866f078233bc4b5917d8672484a8b3c9650e0a19bc8b2ccef12c145861f88eb308c520464089250a2af0fc49bd514982521642886c49d1b131ae42984a89a68200dc3119206902304f438f8d27102249cc1e08977982e241a4aac607221920464aa813d1fde1c7c6938811028a25dc868818d28de2a1a4bbc71d1b1225547f7871f027a349c7de8253102a20440a290d1031a46b454448158ce24592408c3c10e3e04f46c48d27203e49cc4a48811235a25da408c3c110222054893912f99de25d2893c671224d180611286011e8d37566ea8e4905163812893c7190e3a4e9485c86132585446e33f91e2a22f184c1784601a7ca1802826c0fb2099434696b8fbd196e0cac1298297037b0bcc04c81bc9b1304f437c871f1b12349c51e4d89a1a208946c450d18782434476688c4a21b) (q (ReplayFast.packedGroup 6 0x4f02a89c03308be544a79ac3d907ae3cd2a93c45d0ab636fc6ac50cb8efa0eca1a6d0cb069a0972a91c70f0e260bd2474c59b0b4e23a2a90c7110da1102e22e93a50c26102c86546698dd24474334551f833600da109c2130e5d27f637a86f313f924a63718928aa3303c46a785f50b2150de3729437074927c62cd89f0a94b169ca5255178bb6545622e855b1b7e349a922d3f70ac627fc92255138aca27da952d2a505e954367dc82fcaa0f184ca3c4e6d8de239b227ac4f50715531e21494c6a9eb04345a754eba7ce028ca73c6bd0979517680d945ca80b50148a354e180b201740f654df842a0e2aa6cc037074a2682a4cc6d129321cb2a61c58907155266192838aa91f4da413250f58bd6174c87a548b8ace4ec29f2c42b27c951e621c94c685cb17ac1725467825e472a2f2c6af0bc95176141831705e9516606d80ef0a914f96309843f27c92996094812b14c9511e9d8814ea86f052ca2b54338dde1854955542f8e2207a2a13c48105ae451a952d2a505f150369a0920694871b9c5218642a817185c8514f85836a3e12a03cf3b2175501616b84968ae705142b953fb88464aa29fcc55b0b2d4fde2b18198a7df4fbc35053e58de23b249bb53e187b603c2887d10f09290f4e02b82fc87a30f441e980f0a7a30e0c1c383d11a9d4f2e374837f0b2d4ca61d082faa0d35154834522985ea31e417c5175842e03c2830c16920c145b61ea806e8cd709f433551258d861b0407850978b4e45b2809d3411f453fee1de93d09f2f159479b4e6f8bba3e5a6d3c3c10b0b02d42ee81e88ac3161405a85608d771aec89285210a6135a617c8f0d18f129ce7f482c294cb0e9c1c54a33a4b20e2a3cfc405027a3562368d0130e59081e1038a328ca71aa475a420794ca1e7c103873300fe45641c6867b07aa1cb432992d2840f081c532879f1ad229cc2ad86d1123605048c48f4706be485491493ca9ad308b47fd8da71ad128ce6778a329cdb156c79b479f840e33bc3cf4da792de169c4624d698d02369a50cd4591d3925ae994872c8f3f28644b5879f122933ae35c873098bb39e46328e851f5239c2114c0dd01da08a262dc5f301e115862ed8d990afe15844b34b7796ee316c6b4817919d5316e5bb8b889823304462e84cb0992316a62ece6d099e31723fec7fd22ea13242678b569823317c73d84cd1cdd2f4e2f98c1092cf2f4c0f545858bb636642bf85850ac2157c22293e100b62f4a27ed38b1bd23d62103ca6512ce081c1df85db0de2039c9a184fd0ab635ec2be868b0296109c60d933d0dd513f60738a650bb61bc42ad8d27212e15f40a5814d06a23934544420792ce0efc53285db2686081c982930303360abc27e8d270ab605342be8427006d13f64b383bf07aa0d4453293430bb61bc4693855b07ee0e140a6857d1c9a5012103c96714ca0efc9a193e5016a081c2ed86f11a4e156c0a5814d1b7e15f41f892f309f94f9653290978bb6156c693857d029a425c6df496799de259a77dc5db1df547de8fb844492cf29942ed896714314f864188444a5c712cc9714a7394e64a143808a72a7bf3b641378730a5870f0496140d1980a034439753d7a0de0bd29e9c127284d4f2e12f89b0a7931a045a45249878a0f8a914c189068e492200dc01b24513f2e00d8fca9113006c44451d180364742830c01b20c1198e00d86628ad7006c2b54fa380363e8a906c01b24192a2600d8a889e4f006c7935037803640da4e9c01b13a521be00d886e8bcb006c2f2502b803640aa78ec01b1e39383e00d8e0e8f77006c3dd46b780361ada493c01b124d2e3600d8b8c91c3006c4704f3780363cda7ccc01b1f31390600d8e40819f006c0674161803605829dfc01b29854dde00d9376874b006c1d252df80364b7a920c01b24814ef600d940ca4d3006c93447e580361f929ddc01b277d4eb600d93ba9f1f006c7c742e980360ba2627c01b189d4e4e00d9392a553006c954534180364d0229fc01b0a7d4cf600d933ca693006c9a452f380364bca42cc01b10b141a600d9068a1af006c86b50f1803643c27c9c01b1f253a5600d8e949e6b006c79a4fbb80363eea5e7c01b179d35e600d8d789b93006c6e4504f8036413a078c01b01e100de00d80369d93006c76453a383124852532d3a314c9487e20a921ea74733bc9808914a73f08741f3539d882a243a9cdcd9b21224e1e1299327827a4abe03592af1c354c5e60d8c44a61b088430252f184be4c1a84fc65f0b2d3e5e00d80b51c362de41118f9703d5275e43389d726991ffe20a87ff213d4bae1629451063e1cb2532ccef14c94b8e3548d88a5ab28f438052c38d6202d417d52bf8ffe1bf295bc53b1cf54a6604c81e29bc751c46da8eed1bc51a9630d86b90d494a3e35c932d1b113ab61de8eaca4ef0acc96a827aa43310fc8848582a3f34e447f8519f877e4552535c67f0c851b7653586dd14e545ce00d856b281600da8b5cc1b0dd53d562e9907f0802306e00d8c1a9d9717ac8524e698d724f7a6c8c3d70d7e1cb2151c297054532ce2f5927e99571aac390488b803647e444582af0ad520de30d86b9106e1a7a5e9d3a303d92d9e1bb942896ab109c6e0480596a207540a78153025e3d5208bc11724311ff65e98b548feb0fac20c47eb85162aa23f4cbad17420a2c5df46fb99662d9c1468caa82e3) (ReplayFast.packedGroup 6 0x375647595d3223639648f1833d18261be41c786712bb23752ae9d11b11d6478c60992378c2a574c91b511babae446aaecd01f13c1575e47591e30df20e3c60995ccabab185437790fea2371be488d88eaaba31274ae84279a03609e49eb55d38cb23bb445855d18d6622c2ae7c2af22f13f968bc8b4f01b60b12519ca33227d056614d8fe502b157368f18167091a0cf45cd55cba232088a527ca4f092a081aae4cd190b8e0592ae3c2b115855706ae08700ab8b14fc28055718d5655c25e1c655178555eeabd8c1aab873e341b584f8ab8346b43a2557b81aa570293dd27b2af60e2aae0c34329b556fe51084a1144d56f63d28498a0eb025404880d501c241d2addc0eb07ba1b42adcc6b927cd56dea60959cab6b3e3483882f8ab6724c42508920ab63035c0f183af0e5956be225912b0d41427e372909f0e612f665ec8206ab5b1e6c92c85909753347c5d4828b1775521619c9484ab572a0454a84a1153956a630d86b91b6a3c44336432987ae0ae419454efa9de069aad3ca4114ae128452855a5a27e04d439755a3885223ba566cf0d159920de41b8e2d19d5568641b943b19d5567e5fb9366ab3b1afc35e80f0a48b4cac2f5924499eb169c67a559b8d7230146c48eed0cd9566638089f10df934962d38d24ab2f1284871548586622692602c6b928525214602509da13a4d32acac4b30baa2ecc2e686e50e461f828adc53f09f13d3e7a781669f97456c7e555938d6a1a22ac8d11909fd086607885f507ba0862ac7c43d0c8d4a5e1959296a50f169494346dd99a21b12209c4130db956363728621088a160aac4c6a30d3a1afc7b65587a9d60fcc05154e7a9ce1a8a922d2912489561676c826f0e59560e7fc890cab034e2c2e18730aafb1a7c3508621097955ee2b385891f821cba8a4c1a9041e08443974ff992060f1c4784b8d806e2e348a44e75a372015c3d54c0b8a7a39d2257d01d095d301630d86b90f6220dc34f8c0b265927c637986f513e1084e2f58ff91d961c441098c048037067c00d86eaaaf30894a4854bf87724e745be5491921a087c4b24a7594ea29842508a70a73b0ecc10783b8a5173bd44865247a48e234290ec911273a24526c1d28b09fd36065c78d831b0115a60cf85d70ad212ec2e748e5867623928fed4910b4648728bcd4bf05e9104e8bc8a8d081a104c5405179881e104c53c4fdf8a7a45e225ac8df0ba655e47ef84b523f9491e110890c9b0711ac6c14d0d84422412472d2471a1a2392abcc0330ba612ec7ef48838d7a220aabbc4b11c3d55d61758592aadf1a04ab755738962028aab8cd1326b155be51e8e86aacb55942c842cd859a1d82ab6c8e10cd94dae79189f700664daa8e4d1c90066130aab5c2110b29559e7888dbea6b3186c7cbd23f1f2e00da5f9c44b225622c25b2c61b240d2d8e5b1828b16c92f665f98bd908ee11cc5f74bd997b211e47524d5588ea35522d0c5a126b155960768f729d7300cc2234ea78afa1c6c3234bf39d4e3ae423a8bf2a2f314ec5304e758a76243a5e5ce751795304ea148c1327cd36ce6d98ba69cef37046478ec89b9b38140bc8cfe979739dc8bc8bca9b6737fc2378e02994f0c8415e4baf8d3e1a8404b8c1a97472ebc6538ba3051e37325d7cdf7175e36caab1c05f088d558622083fcaabf36ac62182cd1bd955762678feaa053146c814555b807a00ec0014bb597e22f8c3428bb49ce33a145e684751ce139d673a8bc908da2f1273ac4711ce9556621c85429d6b1ab475a5555979a3a142378e78aaa70c6c3625551a6fa0e1a6aac46b1aa94a1e29e9286a86f175c3fc540d874a50328c3cc8f087250da7e5d187191e10e42ec86ad272e4a2402c8fcb297602dc06e810f098a3cca476c55d11da0fcc2e7554f9c7a23849bb554b80d64b0c18a9544895f0b948ec84af033a00da638c4c9099e31c24f7d01f0e0233bc2cd89eea0ab02540489054aa9304f46bd55438866191c3728580aa83175c0cf8400aa7f461c21c94bb04c63f2aa9ec09501220bea1a6c671069954e6995929123b5198e3098662a8b7036cabc5379a26a075c17e515b887201c2477c6ad22b6516a476c55d26f2473a475c70111d6407c2d388ee91d71c0480f88e9203e54e438088eb0dfa1bcc47685a311ce10cca9348eba03e54e438088eb0dfa1bcc47685a311ce549ca9dc40521f154e62d38700aa6f184c903527980d6045c961440b8ce2102a91dc2fb24f20bf2860c085226a43f48604977a47625daa9ad1871a2a54c60a6814b0749531e8c38d15029a052c64783a498b72de462781648beb17d462d540b98122f3a9a3d5790775485ea988221242d399e07a8e66a157184ca05488ba156222a1a7c6f3069d3a6e07a8e9a924f00b4493479381961e4a19bc0fd066d21669a3885884bb19c412e54678af2519a93bc3bd24ed3f4e08c8fd293cf00cc4f353478c2e531a612c08b1849237e2af88de908b166c4224ac395861a7a96fc0d525bd46f601991bc800b083c00247e5a68e1f927dbc0eb1f6d399e0238e669c1f158c70749278042249a5fdc17f17f51e4e0648792aa67040caa451b98d5646e23b5c17f0ed54d7e353935ea6bb16849ae53bfa07e4efa934d34724d154c64b08225119554be01180b300be4a22a96c05f08912476209840f123954ae22e855b13ed54a63758e4d0af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c93ec43f24f956c6357861904c2191aad2c6e5244a3b22899c7652265566e1028b9eab2b1bb43998ee0a4730d5491c55778c1a1a22477c43911dd55be03080368fc318543f0556b9ec63f6c19291fe90df148443747818bba1e02a98ca1322be295aa77c58b092552760c4948b877a4c12a40c253222951f654781451301250e4e281451285360e6c18542a75f0d549d753ab82d6082c9d58596a86f1d9446f5427a232130a875d3fb21d550662ed814d1062515a9fdc14d086a515a258c4b104454f9686e84450b014ef61a89337077a1b4c1ea86d0a6db188485151799fd245e299bc35107aa336a8adc53f09251fd6a4e87f4884310845aa84b105c20ab48ad52bf855e009a953c6e928a90c8e4e9845b06454a0e1ea91f2a1d74fec9de444780aa111a4f6c4472ac64cda218c5dd016210c24b3c2b1258523a62588036872323ac49d86f90c4e0e444f683c12686445412991eb131243ac4b38d071b3623a2875c6812ade2cc42ad868b1e1a00da4b3c0b50722259c25990eb250605924b3d11523d602d42ee8d0707824e8475481eb12ce065c5cf9100a22b02d41e086a90bba49e4961806b1c3607a415682b11a3204ac1a190a1222a1402941c4891d0d27b638089ed0c4e341c2d1820693db27b438049db8d5217741df9283254e276a941c19f2b29006e2eb89ff003513de35484ad0a3e13da919d2831eb13cd6764916a9d2704ac8e54e8d93123c9a61cd1c11d260aec01b49db8966276a4f6c6f928ee503a4c4c03524652536ace8ffa92933f1474693d8928b097c169493ba03e51dc47593e5128a24ec31582530d4243dc4a446a18d520ef415987ab016602b45aa8091267a49a49ce8f352b3a12b43504949a8ee30e44c4493b91d624ec734894c928b4afc4a493e511d61aa461c9251028a25144f6818d0dfa32dca0c936ca57f4f9445588ea92934f9492892bf0e0204f42b78405230a2522a0cc2972905504630492b49873176461c54058c361ae4a41845d28f94f9684b82530c55425e84b800528de25c49288141123d36e61ab8db8a13b0f1499c5097a12e4f94a0292511e8a0f1409e8d270e224272a02d46f000a1c042d388caa7cb0014a37910324a1425e002946f12c2425c48543c387420f0a7f2cfe5247530e695f8c3924a125ae1ea8351197a25ac6ac87112b4925ae37883d506a2156c65e87110e3e25aa96fc61b26ed4b563888cbca43b16b47764f1b8b463c6a48ac91f124a103448a491d923a48726dcc6231b7139de21c8e7691db174c476528d8066522a737c3c11cdd49b6014928c84a3187c1284b558c4255da2afc55f16a946e62b69418a2e719c4a0245618782158283fc5d925bd4126246942694cb0d64532480580ae201200dc01b22e540ae1a9902a9433174c50c8d989e5f46d41c54ed99faa1cba73ac9fd0df90fd615991b92b4239d400f802300e20b2437394ef11690b2613d8de109790936a6491188037024c04b85cc800b54c412690750c260bc400d86ef000a489476c4005aa62184c12682f10d5e205400d86ef05920fd435788150c260bc49ab8f2f0d7252046c490e907e636749e083a1000a0bf48139120800b1ae4a5c83a10ac617ac38882fd19d6172c1a1811700090fd61d093572476016c1fa844322f20bd41f880a90686412413f866c99f30f04a1b42c9aa62184c12682f10d5e2054a36801b0dde0d441de8cf92a52016c17d82fd0556045c1a180d9260a10441ea83511a221e6c06b95b10cb649ea126d53105924e6400d86131a3e4b4c380926d0ab609324f9c6ef20fe15746dd8f6727c90b26a9892d5102a1c74387867123c6006c37c833d072e375c72589f32b0a38c416494110e014f2e32e93caa7b70efc98152d58df24b5298fc1691ab909e613c945ca15f42bc98f86b327b554c6ae0801b0e0255aca988d64aad749b49d88d592a6304f49284fe580ae3f9268fd4c102ce50cc96c4ba98d3a469c3984b9d9a3e2ea45ce54478dca54c4a2b44f5835a13d280bc6e5202d4ec62ad842b27624b6621f842b28190936309824d1d4d4a4e2ed801f029a259a87fd0bb225d0fd69ab844307ea0fc4949921128a219b2126c6130dde4f9412682509db310ac539d34121fd09461a9825085873e5c01b86e908be165a126c26f1dc60b0c76c8a73049a4b642c5838aa5d3156c69394550eca511a8bfd56b1eb1084e8bf83848037084c00d85db25d2494200dc8eb02ce006c10995cd0d4e0f0430a95c72982478c37795d30df2566aae6c01b23c61be41c78c132b9a566e60995d6a23710dc2128f8e8037059c8f1901f04261be400d911b0df2566c4f0401b8bae18540b394c10dde0efc0cf856910624cf400d55d985764aa2aebd2370cfd574e86b847f2b51566e23f91daa23718540b386ef2b36446a9ccc43326f125368d6894ca6f319c44404e5982260bf26eac6af05f9084e37c88eb1baa084c1c7816723c61a9c21783a126f2304c21c8a3d27312b0e1de82b31585084e47581671baa568410988eb02ce478c72c847f1baa1854a6086ef2b0e0ac486b95a98ace3f7272cc8eb02ce3754ad0821311d6059c6ea8e592b4346e402d87aaab37478c0b3848d071e304c9cc511ba6ae3cbc1ad84109cb3478c37c867f0d4e1854acd4dd591d6446c8f18c131baa1bbcadc85630bd656a467583ab2b41) (ReplayFast.packedGroup 6 0x1ac2af9369074a0bc42148037055e06322afc06b062a0f040b285851c3604ac25886ef033e5724aa2418da01a3d620b2c165031a12c43778615217512c62588615244e5304b028967006d12c621484b0831b06341e085dd016a07ac0b294c10dde18542af81391e8106764758a57140a0f1c5154165816a17741e086ef29a6462c0b28781031a1314346922111da4e9442c856b033a27fc0cc81eb0e4e2e7c118812d28b64382476cb790c7a49e2346c5dd29a63f4c4ff855e831b462c0b286af0066008c21483ff056a08c407591391cdd05960b281190319157eb029278831b0594111842f0a9501be52a818d145201bc4c0868d0abe2a3c110947d1c4e0624a459616916f08841f392970381157e45b8a8300de26043468a55031a28a47a283c50abe0624aa492148abf157c2ec83bd227e4a9c9a448b794aa01bc4c08221116e0634514868d077a131c29d8f450c060f142f0855b0e62163c2c885291dda496493b83b705561b1245bc68d14aa01bc4c0818d1452174c45b8d991b7604f490a81891d5a23b245bca550d1a0634514806f13023d141e2855d0ba6157ca2a93be8d1b273c037898114aa0cbc9cf89368c23175c0cf8eac80df2a6c45b8a830a7601bc0c68a290c22039c62d8297153e1a340748a968d1b128475e89550d1922de037818d145218440738a55116e53649cd8a0280df29540c68a290c22039c19c825318b60a5c54f83e3078a0f9c6cd836306ba086c501813d0db201bc70d898b0d19316e0c68a290c22039c62d92c304a64f6c6cd8a0298b7430c52a924918b5430e19c8a5498b72a0c0c68a290c22039c54f83bf07660edc3738351033e280c54b8d9b0942430c3ec4611831a28a452a8029139e0cd462d93e70d6647043088a82a383316c9f386b3031a28a401489cf077e29549878b550e4a248c934852d24413a8e12982d298b70a5c0c68a290576295401489cf066a185437788b718b62a0c4ed854d05a61acc12991c11f1e490262dc18d145200a44e792f914a92ece1e084d587ca086c4a4418dac2a316c1a58a55031a3ef49c3835e831b295462d83c11f7a094c0c683e507c631a410d832b052e252438d82f4831b063454f8a8314aa14ec6f984d5176537ce1e2872f0e5a1784359860307c21b325d9c34b06be04f462d870f0e22035c3c88099031231d465b8685052e586226ac21b1be506f6388870f078202a4a4a8ea2831b06f40c683c51f7a094c99c92b0837b26040c683c51e8a29520c6ca5509aa26040c682971e8a0e6c0de44d589aa1cb439885e10e261c4452a8c5b06960e647de835f04a604f49578a830a76219c301821b0f2207b42e18099082e135c2b78a8e89ab586c0c68c5b0d6629541a58fbd06be094c09e92af269a2a0a0c6c34b130232dc0c4818d152e53741af8a8f027a06d42e9855d00e2173c5d98405093a1354541561b94aa0a5cb0d961d1e8a2602b0ed0d52563316c1e086ab14aa4ac417a561b852e1acc62d86ab073606f4b0ccc5b07823ef412992c305ea2a0c96bc32b0c2106f652a8c5b13023ef496b8253065606f262dd373139d10c6358853f0862316ab0bd091140558561a5898106be050449b4a9b99de2a6a9b0c25726c11a2634486d906bd55861bc85949cc355841034bed9c4239841478bec8ec7196c1928fda8eaf253c0a289f48a1f095c4dd432d8b8a505214cc7570a1e023c07b85350ec6089c12a8299065a0b4a8bac51d22e9512601094489ca302347285613ac2658545cb846d1731585623784711b41584e6c98b9308f23652b08d4e104c9568e7c78ac2939b096c12b89ccab431be4ad18004a9b30efc1ea9305260645b40cd8f8f15860aec15780e6a6eb1bbca6c4f8f887a059c9b44ac38d5a0e949ba8f8e84e71abc30a80290566059c56182732b41583e8139552ac17582c368560d8b3a1802b05c0291db1457e197915eac13262416456078662457e12b915e933f0ce4198899eac0b098c13080369e5f1b9c7974d35a72605b2494c325289634d432d83731251580e034808f0a1a3e92778c4cf08cf119c77856018c6a47aa778c75520023e841f5831d0836192c77847a78e1e1e9aaffc1ed03d204aca1155fd84b6095c4cf55fb8e3e1c6c17d82fd062a3aba824d049217157e6337946cabef018402d923aabeb039c16055f38b0e3c4aaf8c8b50dce09eaaf7c43302cd57b634286cca4571ab4915520d8ab610ac21f920ca9e711746df50a78b123c327bec5871e1931fe06d80d907bd31ee04690a68a271dcc3db851329e6465226ec4db09b92e061988c7e96eb0824105927e96bb2e0463d8b5d1efa05f45ba4b5d98f62d745b055eb86720cc44cd55e9855a0bea227d23b089e0bd2813c0ef204d566e0f6959b03d53ae600f8eb8abcf446425e55e59f1a396404255e3a316494a764cec90b01578618c91feabbf1b54a0e91feabbb19dc6c54bc580c601a45e2548da91a238a803c8bb200e20f2aedc097012a34ac45d4da9a02a0be2383c66f0e0d35f66d28da90d8e35f2aebc2af04a1274e21b842513a6435a952c2fb022e0bf271bc3c11c6d30dead892a48dbb1b749764c27986e34a461b8c2719194a963578167247546de357901b050646dc06d92a4aba71bbc3728617263d21669d2803704c6216298fd341263e00da4e9c169275e274c14155cd8d5e)) (q (ReplayFast.packedGroup 6 0x381c5a8820b0386310c69885412152380467f80971cde3d5469a4ead83c2381470180a10bfa17dc6b68eeb1c0d3a368548cfe8feb3f3c02384cf0fe931de68384651c0615b413480a1090e11fc5d38dfd1b764c4402094931dda2d3c3a48e0118221cfc63b4e6f897a130ca0a80ed15123dcc2ca4caf8c4e081a62dd49309920fb48b1874883c3316c2a18caf1cde38042328dfd07da15b41348cbd03c2310c02384cd08321eb43da87b70e9e4fc47e18dff090a2e9a737cc5b1cab028470e4caf98b602846578e1d8a321522657ccaf09162e9c62d80a10e6a37fc7028e011c3a381c28e85489c3b09a42fc85411ada37365a88c42995f150c62dc0a118b637fc28d932298ef0fb420c4c5ba2de10e42168e050142081c704847103262e9a431d0a91a611506238851787de14344318fc284d3028428b8d6d04d22e9c7928dcc84d309a47018a29057f123c7044269857e3e3415f85171ada09a465a808318b50afe15f854118b737345d342bf857e37f45e8c0a10bc515062a08517241235b25bec31b0a4a31da134c269174d1f7e02f8f610445150615f8dfd188602842f18ba7007615040d78e0508f205fc65a8ad90fbe382256cd1bd07e238042f48dfe8fbf150405082bf1bfa178c5d38e0502fe32d46e6812908f206bc621803b0fbe11fc6ff85e91c02519c54bc0971602316a3efcb010fbe558c2bc8b9b151f410c74647df8c7a2e6a2a0c2bf1bfa02842f18ba71c0a37340bf8f2119690afe15f851716d635b215fc541174e37c46218a8f099e1d543e387df23061b1c16382cb1b56382c6f6824117a20c8415f8e010d06480a547cba7080a3e845cd8269196a01745478fcf1bfe37342c59138951f32d40948dcc8a83310c2a08e0895072a5c3d64541814202142438e05236237fa28bc0a10a2e2e9c2a08cff02de0f3465a475b899e1d6a2a0c541196a05f47024a29814202122a0c517174e02843eb426982fe3812050c0a11c062a0c0508e03145237f42a08ad9174e524c3a387b70ee61f0c7e78dff0b1a381467f8269215237ec6989497196a17f46b689cf96f616b42e291c71c0115064e781111ada15046ff858d1c0a05dc67f4541945237f40848c43008e028470184cf1f9e1ee43e287530a81273e5148dfd0142380c5d38a8f1bfe38148d889cf18852a3e2c68dcc84d309a4854920b1a6128a606e80db01aa2df46b681111f262e9c6f8826925ca2e6c1218e54926f24dc70149cf8142380c0858d6d126f17f470242698142380c70282691886042c54f426995b22e9c7028a8f0142380c1348dfd139e37348d88936939f09a46fe89cf01aa037454780db16fa35b47c98df115b22e9c51480a11c063f0c7f58747058e0b3c16587c31b5637b43638caf1c161a0c34c8fd11c0109a64e780d501ba2a3c06d8b7d1ada3e4c6f88ad9174e28a470e8feb058e0b3c1658dab1bda0184134863d1c11387606a80dd151e036c5be8d6d1f262b645d38e05160237340bf8cb5025216247268c5b9e4e2e6a4e7c0d501ba2a3c06d8b7d1ada3e4c6f880a11c06273c2638a8f0142380c2658e01234e2c048834b7d9c0a02842fe8e0295b338140508e0302222a7e2fe8d6c9537163467f45418212310c0888d6d231a32d407980d9013e15040d781b30b5a2df4698454181e603648c6809f16be150254bc7b71f9d2a3e0508e031507381c52ac5f71c0928a60508e031c0a11e4239846d174e37f46ff8e090226034c501cdf1139f1b1c7054541996a1504700498b84d237b24c0c47708e237f470480d31bfd25563948dfa926f16346ff4541835e06cc698812b2345028605090588a2f060470240a19c0a24dc6fe811b1be20c1c08a8ba700c6043c621803b011204646b680f308ee4fac3a380a11c0e145c0fb87d4814303cc08d8115021e310c08c8d6d126e37f45d3803b08ee4fac5cd874d0f1e1d243a9874b0302018c6f880dd01b62c040508d31036607c47338e9b013e02741138bfb223e38046f684c7058e0f8465a8515234e3db46578dfb00ba37fc1d5869b0d2609a41fc90511e261902050c7490ea61d1c49b8dfd023637c41838115174e018c0878c430076022408c8d6d01e61504a9987d51bf607cc67f81310142133470085c527da06b40d78e9b0cab0ebc6f640a18142027c16581af1f9237b22a0c11b022a043c62181191ada2e6c3a4875301aa2c0428a85111bfe38041fc91132a3a131c2a0918d089632d42c38db50caa42ec7934937823637c41838115174e018c0878c430076022408c8d6d01e62c0449b8dff0a2a381423893eb0e8e54cc3ea8dfb03ee07c40f98e071a6233fc5cd813101aa33841be90a71c8124de23e811b1be20c1c08a8ba7021e310c04481191ada2c047028181126e163467f89550a22380426c854292ab0fc406a919d1736047c7be956e926f04646b68e0511db17e470348598e664bb4782872c8f032b64390468d8dda1ccc7794585a46228f22b5c1eb052e49d22afcb75046112c6058843d09fd0ea638983c30bd60ea209dc2291812474463b813a87071834ac94223a6820e0a0c6d5b70d8905960b28e1b078216140958093016a063496190e12c0a403470e8f5924da3aa20c6c1651c360f042c2812b0962024c05a86ef031a58142148e1d044644641d8925f1cb906360b28e1b0782161409584b10126) (q (ReplayFast.packedGroup 6 0x13844768d6c952f028454b8e031c0a1f7c27283f3065a4764a1f4a9789ca38722dfc0a129c9151e2368e0487d31194050854729ca0fa22a3c46507e6028454b8eed0b7e2b642a38e0295b314b423280090386349c02a8442952f119405084d929ca070a225c089001232d413480a10242080472d919705fe1dd48e88753231a35b21f4cba707d2119422584d90385112e22583f301423bb48e78d090e6a110c220871b1c060184a1580051fbd0fa623280a11c0a11e470184d9267d07860048cb5036a048c3a387490efe1d4c0c88009196a06d405081fd03f6381c6fd852321e23eec0f04299a4b2546c0d6401999fe07cc0048cb5024201940db8043011e09a405091990eea3e5478a87531ede1e348c68149098e13342b68dfd00aa122c221933f07d2381c14c80188f07466467f4327801232d40d8812304d2381454b8e97174e2b646fe4233801232d409181f10f0606442d680a11f320c9c7058e051dca37f40048cb5024609a44cc8e970bf21da470387b70b1a08cc6ff432784d20c6c1938df1124e37ea56cc3f300aa122c8c94a97801232d42fe8e03133203f42fc8bfb1c0e37f42c68ee51bfe16b42388c50933307c40048cb5024633fc4cc8ba701fa3e7c5fd87831bfa06444e7c5ad1dc926660048cff196a048c1348f5d1bfa3a5c7ba8768924f040c8234863a7ea266474b47f1898e132c221805b188515e62418e088a8301049f545139c0a09a42a0450388ee3812253cf5d174d11462388e0483c337b474d8df08387380c5d384791c0904967ae8dfc81073bb42c7400984d2002423281c303c237f40928083035e129c26384df1886011c22884e39f8603d468b44a7838639540924083824a070c050808309be2d3a041c1c30012020c228c2bf174d08ce28a913c8107310c041812b1a62002423282691f861d1c3b981291d19020e0e181250a32002404191d708ca310c1348fc30e921d4c0508dab0a92131c7f59183058e557c6f890190ef904967028e09014204943eb8ba71c02070c004846504d2120c6ff84511c0200240e184831bfe14340f08dfd014204943eb8ba70082018c0478465012208cc0ea81cb1ada34c407e93eb0bf207c43a38e070faa147410a82ff01e108ce02b80830466049670081e11bfa070c004846504d2028467f8e090906123c7028dff174e0104253851727e2310c3de87c1169e3c543a784c721524fac8028d311ada16b41028124894f07846fe80410012119413481af1cce310c0ea81cb1ada34c484193ea88a3145c62141e18012070c2448e088387020c0e18dfd00be129c67f8e031c0a17f46b681e11c0e070c6fe800908ca09a42288dff09c612345d38e6f228616b478a90a91a62171470090050a2e131c6e644e39c0a11440048e030bfa56f46b644a782520552228c1c31bfa0cfc004422f8f6e1dcc22880151f69078604181e119fe04a40e191cb1bf907867018e05038637f400481e1045e2e9a0f0c15b0bc2070c6fe81e1001108be2328269045e37fc19fc47f1c1108be08082010002144c8ef41e1890216520e1ce051c061f7c49b8d6d0f4a02840048405126e35b40e18cff1c0609a45d394930e8e1dcc3e189cf10c5070e3eb94ac832b343446240098106002451e8e048013065470280091bfa09a40508ef71c062a5c5d394930e8e1edc3b98fcf1bfe17f42c68d6d19fe082c854822f038634c20cacef90e1e1c447038e05001202842fc8d6d0bee380c6c18dbd03aa47a2004c4a7032a37fc04182691c0a140c5d384710af20cfc78a87f11c06141c2fe81011ada00243e0874f1f8654046214009898e129c0ca8dff00be020c13493f108a238041f480091b3a138c627956300f6310c30c874903c21d4c698809f215206bc1198cfe8fe309a427784d9188615047004579832a37fc041826901424f041f98e010a82310c5a88d6d0bf2381c2fe933f1c05140e02f80a10101129e0ca8083160204bc0948eb921563f7219fc74d04d211c48a18fc31c0613bc621419580be020c580908507e2110c26385791a620cfca7f8031023e04b40948cff032a184c91f419583f20fc4134844b08c64dec8638bf31c0203bc2818e07215216bc3ba8f810f8a06542538399058a433219fc08300be0fc422190850bba534c041805f210a0fc42218165067e2f1c3f847f5a19a24623f8c0a1278e020c02f90850fe218cca7847f1960242ea19fc08300be42141f88443014200dc04081650fe22e6c4938dab1c0a028419f80ef1aa24c8412b935c8fe33ba4704457981063a4a0f0c12b038644ba041c0831bfe34d41f8857903c2380c56c8ba71c0a31dc3f88cff0fea09a40508b010bfa17dc6b68e0704164dec7568d3121523c543a68fc3212a310a756c05f0126070c09592f3239934d656c8ba703c2380c70287f119fe09a46fe8dbb29261d1c3b985fd1a692b6663b8a9781424f1a3fac0a108e611e46fe8ba700be02023f8ce0503c2380c0418dff0b1a1f7e2fb8e06810731dc70281e11c0615b413480a108da156c75681290bfa17dc6b68e071e32082c041908d174e310c3f8822b0fea00ec2a081af1bfa2b6470087df152d3ab62ad8f569cdf09a48a183371e2a34d66b690a916f634c263bce091c0a0784701826901422c046838c771bfe3ab40a6814b2622064c2118ba722863c542fe85f71ada) (ReplayFast.packedGroup 6 0x2f607e8009196a00f47038217014224dc28e8e951bda38149f587490ea602f462181b7013a3a6c1638df106322eaa05ec7470f32085c050851d1d2a37b400b8091211635e48ba8dc9058e433417f8df1054e38ec7de40bb88ca44d205cc009196a06dc00a40b78b5a131200bc00901f6310c05d804f017a005c6fe84e509022d3a00bc0b9035e02f41fc85210176005c69880b71c0e07f40048cb5024603ec6218e0504d23a5c3b487730efe05cc0c88cff0b5a12f426f8e030bfa04ea05cc0fb188602ec02780b71c0e381405080b909be110a05ec0fb188602ec0278e05001232d40508dff017a02e426384df09ca380c0d38dfc817b02dc7038e051bfe002465a80171a62048c07d8c4304d206bc43188ed1bf902ee05b8e07093a0b2a05bc009196a005c698812301f6310c70280a10176137c2728e031bfa02dc05a80bd174e04043b581b11dd635b205ec0bb01f6310c2728dfd09be380c2638e05001232d405e81a71bfd04ee0f28d6c817b02ec07d8c43016e02cc26f83f91c0638242438f9b238a280a05bc00901f6310c05d84e51bfa028465a80171a62048c26384df1c0602f405b81af04d2381474b876f0e9a524c5d387710f6a4fa46ff80c39c12121c51440bd801232d4702856f009611cc134804f00b22e9c6d594930e921cfc12d841e8177148c0048cb5002e34c409180fb1886381413480a1036a37f409d80bd01764ea40d78023174e3a5c5fd84bd0ed2030c2d68cc28277002465a81b51bfa012c29180171a62048c04580fb1886381413480a1058e04ec011804f00b212f42038ba71b5616b4341806308ee31446b686b705fe0ab46f68239054a1e743a5873b29260fac70184e31bfd04ee0da8dfd234e148c0048cb5002e34c409180fb1886381413480a1160202e40d78e970ed21dfc09d8d6d03ba078426089e7080216b40c881f903f633fc6fd8aeb20f904ee0048cb51c0a005c698812304d23a5c3b685fd1c0604ec10a899883c31a0c1e081af1a6200240508b010f2232ac35b82ad1bda39f43938dfa836b03ec4768c42834f2a0c9f4401781f6310c04b80a1036a381c29185c5042203c400b81af240a06a4018801f006604dc05c80b717ae336c27482ab077a35e418c90e92451005e0d38e031c0a03ec62181b51c0e148c2e291231bfa11cc0048cb50ade012c10880a1012e03c413481e119fe048474b87690ee21e643db87b527e637fc776951d098e106400b82330b6e071454f42338d060bfc1cc82b9055237b20f0c1b51c0e17142918097014204c40d68ce106a24f420dac1a714aa380a0d3c0a101f6310c0d38e0709be12740da82f7059506d605080fb1886069c7038e05038a17e46b641a789be025c2e28211065a1d6401980230c423d6405d959d188903ee7028009196a09a4050809901f635b40db852f002a381c28c81a71a6217141088ee51f3237f42b781b519fe048414e84c71f0506d62e2829928b1069e07d8d6d0a5e381c0048cb5036e00547028999042a04ec3b6832682771e3411940fb9c0a025c0048cb504d203ec5d380f5027637fc2388fc3034e34c40da8bfb03c200544e78dfc834f03ec5d382691c0a04ec6ff84711f861d343d787470f6e12741658e07001232d42e281a71dca37f42b78455235a16aa0d3c49d01f60b2c70385c50276082c00a81af0f364fb42c9413b893a03ec1658e07041602845d38e05012e00241f48d310b8a3f4c00a81af0f36069c09b813a87d30fe407a8009196a06d45fd8a9707d237f207dc5e901f6121451440fb8bd22b646fe85210132002465a80a11c06005426781af036a34c478491d119fe03ec70391132a3a17143d38d910b6d03ee07d850908952b6605095248bd337fc2f4898b9c0a002465a82690142020402a8dfd1ab253a22f4c2bf0bd11d6e0b98f1727e917a67028009196a380c00a81af036a34c47848eb10fbd14be2fc8e0489c715e4a5142cb9c0a380416584438bee380a165ce05174e028428c8549001232d401e82690142131c26f84d9188637f423b84e3035e06dc0da8d6d241e34c20e1c56f1221005656c8443262a110c6f88ad9174e00543ad806104d218f40e18f9d058e0b2c4c5444395b2070c56c85e9058e2e9c00a875b00c2002465a8443024634c4049812119fe002c08f8e0301f6010c13480a109c63f0c26384cb0e9638041f98c4f065a09047038ded0a1217ec6b68b7d0a5e382c6fd82031ca11d6e704875b002a02840c9475b96fe17a65d3826903863e72221c0151c06002465a804304d238142f483f30eb62b645d384e31f863e742638749058e3dbc0a4856d17a22dfc0309063088618f424c4bd1801232d402182691c06005470285e90eb62b645d38fc30e923dbc0a4856d1f3a0b1c27184c725222dfc03090630c6e2f446f882cb1fea37b25e8c6a701424eda5bfc2c7013202845cd8f772abd2d3e1f991911dd92b665e880148eb711b41f48dfe8bd3381400a8e03001232d4021826901423804265875b174e17a423294e48bd300541348009196a010c7018e051c02132c3ad8ba7014217a4a928dfe8eb711e427140159c0637f400a84731c0900567018dfd04d2002465a8e0517ca1d543b680fb0ade3a5c00a875a952f025c0048cb5008609a47e184e3098e3bb419685ad03c234c2476c0a11c0a13945bf8a9703ba)))) (q (q (ReplayFast.packedGroup 6 0x310c0008009196a09a490d801983ca2e9a009c00b1ada02847838001803200040048cb519fe048400b8e011bfe0fbc2868069001635b4047804b27e200943ba87c50ea62d7c25285ad0d06012470385af1a62004c0d781c51886010c04f80f9014a1ce46f882c7046a0a7c9998dec8027002c6b682050402002465a8121002e3804286808f04d206a4702875b08da37f47018e0903ae3ee40098df114a6310a024cdff002e380467f8001009600943ba87531f024fc40248065035e01dc0278d3080ef06bc0058d6d001232d404981c5275a310c6f8804301f2027a027c00b1ada082c05088891bda002465a81211cbe2552024cdff002e38041f7850d19fe00040258459004a1dd43e284a50c1a2d7c9f884650032002465a812100d2023c0508e0b0c9a416c6d580490e7208ec02785b11a61019600580651ad9013e03480171c02023c0048cb502420fbc0248739001635b402780658e82151c701404f801232d40248753001635b40d781c5188609540524025802e38046ff8cff0002012c9f8846507de143400c8009196a0484034808f04d20284a5791952152525c1b28e071a6237ec82d8dab0092009425287c70e7608e47168dec804b02840498d79002e0092025c009196a048400b8e0107de143413480a10f721ef43e28f15094a52bc8ca90a9292e0d947038d311bf6024c6bc80259c5a433200cccff1bfe005c7008009196a09a45d3803d003200949f84019974e11446ff4001801232d467f80171c0237fc2868269098e00046fe84cd188600645d390cf00962ef4012c7bd0f823c543a78025232d00660048cb50242005c700850d001635b4134804f05ee3ca40d78d311c0a07e42348e97045e1da2000ccff0002380c2638dff014200646218065174e122c99f859480cb005c2898e00803333fc0008e03002e38046ff850d001635b40048cb504d23ee40e28d3103f200646f88f5d174e00f407f8e0508e201ec1178746803337d47dc4001898e002465a8121002e38046ff83ef00d2002c6b6808f04d2028426584c9188637f402d8f4920163ca40d78d3103f200640838df105ba0b9c7028ded1b56000411c8776803307e40048cb5024237fc0058d6d002e380400c87751f2a3e04b01819105fe16bc703820b179e14ac7058307061a37c416e8dec803307e40048cb504d2465a009c09301420bfc078851f1c160c4c18686551bf5002e70285f9002e38040048cb51c0e3814005850d0a2237fc705801300322e9c01e93eb0e8e1dcc2c687828033381c00b8e01001614346ff85051c0612147ae8dfd0b1a002465a8e050ade005c700826919fe048489a81231885004e70280a108ca26045d38e092afe4712005ce050016382c0098981174e006405c80bb188500660058e0b1c0a004c4c08ba7024a002c7058e05002626045d38e07002e38042348dff0176310c2c680188027002c70580771bf607d47028e07002e38040478009196a02840328ba7007a03f49f580bd0e921d34182830b0ea61e3c6f888890026084462185fd1a620b7470181b117f6422c6fe40658016382c03b8dfb1c0e0284082806501f60c141858df1111230ec49b40659c0e01a46ff8065153503ee0058e0b00ee37ec70281f5002e38040478ff30ea61f543c48013188617f407d8e02802707d40048cb504d206dc05c8535124e0b1c6358df0801701dc6fd81f51c0a005c700808f001232d4189800b1bfa004c621804301ee02e409d84a7017b018c05e413b801232d40098c4301ee01dc6fd831303ea381470380171c02023c09d8ba700c611c47d28dff1f3e2a6a09dc465001616fc6fe4013801637f47028013027602ec5d3413b814211e42388e031bfe13bc39a401380ee37ec18981f51c0a005c700808f001232d40098ba700c600f407e80bd9ed64faa009c00b1bfa381470380a10bfa380c28e84ef09161512005c0771bf60c4c0fa8e05002e38040478009196a09a4202856f017a2e9c0098065001601a467f8dff0246310c05d813b098e132417b8e03231e121443c413b802e38041f68009196a012c13484190f5a1ecc3e1876f094605242d681af036249646984123899a0a72009c0171c02023c70280771bf607d418980bd174e002465a80130176310c07b84cd293e3fca009c0171c02023c70280771bf607d418980bd174e004c082c10501ee380c62180fba2163822009c0171c02023c0fa8313017a2e9c1f68009196a15bc02582691f4a3fcc5ed876d20023ebc3c48419098e1334621804f05ee4ea40d782c7124e3a5c6f880131f9a4e0c6f640bd80c611dc07e8f6b0a8101de7028e07002e38040048cb50142085c49b851d1d2a37b405e8dfd009615bc1f68077174e018c23b80fd0a821d1c3a4874b0f861cfc20c84cd188602446bc8e0b1ca23f640f881f30b5a34c467f81ad02620f446704077801232d470280bd1bfa15bc70380171c0209a405080771c160e746bc8c430126133414e81231a6101de0048cb5017a37f40258e07042e028449b851d1d2a37b410d80171c020c3403b8dc90126024469881e31912310c3f184cd1f5901de00b8e011bda1a146fe80a11be23824247875f1b5638ec3d187c9207601da05ec937094e381c10b80a1126e147474a8ded1c0a005c700808f001232d413480fd017a11c44c08dff1c161634186914d19fd) (ReplayFast.packedGroup 6 0x41ac48844a387822314873890489330f8c7de832b04a64ce417a4491840e12644828339092219bc6b5891689334564248c91b040e1c0498e925104a604f40028c7d1479122e69387110e1112163078004840b013c7de40d78e1e4a9406b4201840a080200bc01f002d11ce2ee84b088b3412440a445180ce31ea225c1371a05110e35595e8883f08249d5441d8c364db220cc3672b850c2e2ae830a881f187c33544078c2657e2117cc8f045d0fbe04a95d887d310cc9d843d1a76a57121d9c6ab2b8d0e7630a958c87031594aba433f8dde198a196c6df202d0c9e91b8db4861b04e4ac0430b806612d217fc4650b410b5e2ea84ae859b45cc9bc42cb9162012215fc14125cd0ae633788808553349c3888704854f4d6c9f342a3877e38a4a8f92dc853f28e419a89b0853b0efc1d9429984ae0d8a14ac60d211d09b6879840f0c0e42ba134d4bb087256946e042598e664ef212ac4252171090e2ad90ea847753241e4423992564694498423387a2432a117c5d92a7d08ae948917a84470e5caa8421591c6050c4e24201838a502a0fec539081e43920fdc25b152907e6ace93168247048c4c741f39a2a00120f2c3972505002e1c695df04ea002a0f0c733258a0f541a8927a83bb14e440c41d78d6615320e1d39120d906d6377861504e6489c13082b32ae649020d8c3750725069ead9893883234e3c321418d988231241468b5a82e70d4451941499f7a216a09dd5bf1455049630b86468137248404d88d0809f096c027412384b22802090c45d281254aa083d4790872323ca234105a26a57fa07ec6f91e9e001207dd0bf0009039699e841081bf015c09581cb029d030e13a8000817b17741e080b50ad64b0a05dc02d012a007404b826d0d561a8a041cbb1010502e61e2872d0d66029619c86ca81431f2caf2409fa1aa001203bc25713460a8c16940659ae62e2a025c25b06720a52024c043009618ac0244043abfa0ce402495fd0d9e010c1f3404b8096267c0248267067a0e5c6e185a7009f095c46e404b8e02012619e8267290a27341cb8dc2808717f4380402580920094009931500860054377804b004200d49d28f0d044640bc2c583191a9e046c24c404b808600949d787cf002a012c13195d30bc9012e0128013067a4c52024c02500264c5402193af06da179419e4043812a025ca6091590086576c69588030b4e3a1a021c0e301c2037c06a80250f9e0632012c0150026119411f80250c9611741a68365178a010c04980950122025c6328bcd1c6239fc73c8d4d01ea50e428687bd1f423c547d88d0f070239ac0fd954680871bbc0128613002a08fc1a692ab08ba435c8b94025802a47947ed80e1047e274c9988f63004a4cb43204025802a47940098fdb01c208fc80d901508ca574c02c805d04c635946328bcd199e42f46e281af1f3a05fc7434015802a1f3c40a841d0dde184c8ac8c0f000a010c12e832526f2109401286e91f2e09f4024871d0e364e6400986c10096013c08d818e809f03640c78d9f2776519c1c981ed208a32b4660829116d1012e2a4818e804b4ddc88e40158092004c00a86ef004a158c19e8ba519fa012a012c6b3297217ac38787310c860cf430c937d17490056024833d22b2303c002804f0d6601240098ba5004a1cb436a8377002900968ac8c0f000a010c387864923aa0e5c012404f8092456460780050086478c00986ef009e2e94025941d064a4cc43628021006200d430c91d504920374076852b0f765034375870f0e361c74a42872f252a13f41bb823128ce29748228cc0809f012419e404b9cca2fd41488dea8093456400986af274a0e84a36861328ba0e5ca784043812a024402186af2651010e0488095204a039441e40138012004a012c9d30509004e00980250086191432493790c321c3c998937d0e59010e0128f8d0026303c00291e322b2122c2f18113007a3b8ca428e471b8638941668c52807b0e846ea4025802600942f1914b067a5132012c11328990056a428e4a8027005416b87cf00a61bbc77f80d501b6037408a83a50bca004c70a86410d8a1c3c39582651efa1242009c433002a014c77f80d5084a472c86b8241048610bc24083a50bca037406c80db20ae3e3416b87cf22b21bbc1cb841129d61b1400991bb003301bc4668745199900563778015090218dcad44017805600c483040138026500c745401585ae00249d78e1500661f3c02991591f1a3bfc06e8115178e1abc60384bf001b3e34475806f0026304413a89ea801345641cb400180160004004833f1bf90026702800b08ca002465a8013174e00f400080171c0209a42b78c5b0af2380a005c013174e002c6fe8503001637f40048cb504d238146ac81c2801700547018e050fbe00547018013174e381423c800d00020fc40058d6d002e380400482690142082c2c3890f0456105c3f8400d80262e9c00a8e03002e000470480d31c160fc40058d6d04d2028470284790d8e37c42fb8e070416149c9bd877d001a1fd200ac0a10ef20002009c0c3000337fc0008013057e262a009cdff174e11440048cb50002004c00b8e011bfe09a428b93f118861f043a7921b01fe37d46f84001800237fc232898b1b650006009800b1ada06bc00a8c431c06000401281010031009600b8e011bfe4fc43e0874f0026002c6b681af002a)) (q (ReplayFast.packedGroup 6 0xda218c431291d10be37783238ac617ac575859084571bbc51f801504de00641ea813b25560f740d2842f0646158c2f5841129962bac115442f87ba0f6c51f86ef24b61ab429f842f0dd63e8c111805329dd10be1ee83db0a7e1ba41be94130be610bc0118059180d10be80983b388b6164a191c01907aa1bbc51f801504de0c8c09d92ab07ba06941e283b326ea404c201c6e906fa116c20189b30b2d0ece116825304c601641cb8c890bc63494380432384de28fc377813b25563aa2137c019147e00543778d652622156c02e8f0d00263b5c89c81690445006600a86ef00321b9437386130c2e18541378cbd1aca1c447938169293109be00c8a3f02771854129813b04de039c98e904506c509be10a8fbd19ea1c0210ac2151f7a4bf4481413b8c26186413183972ba5006600a8019147e098c02e8d5926a60cf402e8053290a04ea12ac7110e262fda10acfbd144904ee1cb8e491c8633045db856f02fe24aa00cc6ef147e04ec4d08f5f0d5e006412a8fdb06fe0dcc1914019947e04ec22d85650032163a067c22d208a32646648cc107c2524200cc7cf0dde4aac00a845b08063d7c2f286af074215943b389a106a228fc2f5850b237a0e5c6ac80cf0e221c8c8a9822d003208547c6848f2b6a13ec644818f1a4a19842894215892636bc644818f1a4a3d320c7d04529123332067c6af0e5a1fe48ee95b5092636bc067945e82771bbc9559341006e08fc9ca4015947e063c21b84250dde005430c93930275005621b842526821bbc00a8fa2827728fc2178433086e10949a0813b000a103c20286ef0c321bac2a785bf04de0ecc10a426f947e0e843578279272908563778437084a4d0430c86eb027609bc10a921129864f7a10ac42f000a10cc09d8a3f067a0b341cb82148b7f00c4207842f086e10949a0813b04de15d42df85e926061dec38995ba8bd328fc77193948b7f0e8435795ce8aeb4afc073440f886e10949a086ef08ba19c4309840f1f2d0ece09e85751f8a2892137c437084a4d042178a3f0dde18549c98fa329d6091c9ca413b886e10949a08a3f086610bc37783c50b7e4e4c7d183b3027653ac12082b1000a52141f1890d2372292a09dc3b307aa1bbc2df8437084a4d047d19393078a28fc217826f07421abc130803d05ea001404c829718d204ec63a8a2084df0f543778437084a16fc9c9842f25de0ecc9a08fa3078a28fc13785e9000a4ceca42837707c6569c72245e987aa0f1451f8253263a178ea4285e287671bbc2df92ab086e10949a08fa327260f1451f83b32c0a0cf22f1c3e32a6226921d9c32b085e1014002833d07420ecc1f195a70fb229022dfc63700290b3651e818f059a00563198014859b28f40c78437084a4d0451e86ef0026005431c8397272a084c39787310e261acc4d18279281d063e31e83970049004e377845d059a19c492d8017084a10dc20780131e1e435c0c780d50a9116c60739045212116ae03080530925168656b8720842b333471782148b3f3bc40624579847e31e22b6c04f043e46fa0ecc1d928aa4a042bf4547a85247b417a45419f7a07f2297c1531f1a1e94aff44cd82a63aa47708bc6846f036c801418b8a8214ba032c61b2a26156c6bd8b650bb25154a2490bb267a0d6a023c56d0df213342b58547043e01946128b9117162e0c5cb8b53172a011c033823722620fb40c58f3080cb0a342bc8d6f185e34846b88065227616346ba45798302311a2b5c25b123d13363fe828d007e15ac26681811b5a4faa266cd6f185e13346b8456b9c2631c4710454784b625c229cc6e90266532429c89f68a8b156c6ac859322ae16422a0c76502a6118c9bd855b2ac914e69aa816c8a5f12d40a9452b974605f42654521826648fa050d0c10e36028228fc2fd00a63d6a28bd1eb1d5113b627685428a273aac75d864f1c4114467dd90368a133de40374505872e2e6a281c339121513a61b5811916b9138e34b86c489971bec5b18291051e32a2264c31b2bc112fe19889b6896b156c6df44b196ea337a032c06519d9129e7599568894b129445e822111a91296112821f127909b61b390fd1ab108a629d8df307c508060cd8b551352306c35492690e4a1a7a0e2c201038a08a20fec19503fa2404136800b147e492c47e41fd832a45640ca81fd11fa19d4005826d8a7a206447941fd832a07f43398cf311fd07f625281950e66002c0fe88f71a02166447c83c30ca507f600584a5118207f446986ab04d91296253800b0a7a12944698ec511e5129e25288d3094e23fc0ca8a3f23de23f2252c4a711fe129448081950e661bb41d086ab1dc24554a3f88f711f623e4459800b147e26fc47e44af878232aa253c19528d633bc47e44a5894a129c47f44a5832a12bc47e84a5095e06543998f51001623dc77d88f90b32275a257d46b0329129e0ca84a7147e155c00544a791fa129c47b8a7711f254ec98844a7832a1296aca92b911a5128e9a784be832b240c0ca946f11f90656481819509234d4c00241958dfa1c0437988ff0602496c47c859f0017081c005891b26a6124448c86150016246c0f9816712221014422400b832a081ca35891706ca002a0cac905032a235c19a8491123201dc103419591ce241424889190e664cdc47a83390946065497b890e832b081c3fc81650baa3ad40ca88c51226) (q (ReplayFast.packedGroup 6 0x4d0200ac353005e04ec387835506a21b9c02383a10de208b40e2838703aa0054075816b041608247f08389058636a21c3c711045a04ec3878351008e0e842ad88df07f60ea420f8f29002b08c45cf80db002907163888353045a1c3c1a880470742156c37881c482770d541a983a1065a04ec01b41c5a476552c5a881c507f60ea2196d34317bd04ee1a9802f0e2208b4121835525aa109c96c83f681a7156c89c40bb812e23a2023c04701760d1c93740bb9b3204ec023835101760ba4373855b0f521aac1d08eed0d3a1acc6ac8061086a016c069909705fa0aa47ef832b0d9904ee05d813b00c2356209dc0bb0276016c6ac430ba9ce1a7a09dc55b01761ea4023835105d2425c6cc83a70d560e8422182fd1ab200741a8855b086a015409d858f0b2605ac1ba904f17950ba600e86ab074251fc0579293259206f42218e0e8177011c1aa83530dce1aac1d0855b017654f401b832d189e0fc435182ad0616176ca3f81bd05d20e1c1d4d1530b5243621c3c35506a2142c2d48f588617011c1a9835507421aac05d953d006e0cb41f883a70dce313c34e837d11be0d4484b830b045a04ec0b18386874f156c9b7848a870f1aac1c383852c250e1e70b950c870b44d472c8080865b011c1a983a10d5602eca9e8ec88177011c37380bb06590df62118d588177530405d432d808e0d4c764804706a60d5496c826a84df3f7c742415987ba37a2023c047240e188430a862316ca1aac1d0855b082e356486e8d270e2209bc0b492352a7a425c01b8435045a18542a190fb02c60f3c0ac426f808e156c20b822d1ab2481c35583a10de2164c20e8481001210d45ae916b28a654f412985408457188430a86230d560e84089805d00a2015c994867d04dd05667ef8da4822700dc9a1814e808f481c3118621022608ac13c861516ca1aac1d0855b058e1bc4547945d2a7a45ac02f805100ae51540a68dc108864ca438881590d2e1a6c19187091a32011c7fe91fe808f156c6e08323045a18543038593083a11940234323a12e08b41cb8163000235841468b8e84570e842ad86f129b645ac0a6822a827729c40058a1f194225ba089c169240e1074232855b0b2218840a580d51b763704a0a94090a4e04ac00f802b0c4618543038b65058e1bc409d822d1e5e0c64a5e8dc92a32044c0c7937d0f2a011e0a4804716ee30b45c48d632aba359a13cc6ab0742156c3788e29116a0acc09580df1e4e4ca2137c397203653c2115c6ab29b61d9479383d3029d04ee0b4835500620e842ad91eb0276002465e905d045a1c6ca2e82fd240e3e3430387d3029347c490b413b82d20d54019801f005600c42ad86f1029204ec65e871128124f945c690090e0904ee00f81491eca08b48f5816906aa1bc40c7839702760e1491e822b212e058c6c082068457085c8f58031074217cc06742239a22063a0f7d045193100260b4856720ba0024376818e801305a4a04847f0056007c2b3803302d241740188009263d063e0b483550062088ca7c40d581aa007c018818f1d9e054a0c7c18f01aa05a4a04847f02a610b484b915902c5063e06a8169281211fc23e815302d200c42b3905d06aa063c8ac8222831f1bc411692ab02d2159c82e803128120d541c58f2f279a35f20b1d579248d035601980d52ac60526a18816906aa1bc4a0485670bb24ba478880090277159c1aa9557275d0356377816906aa054c21c90ab2a51033e35882fd245202b474a409f851a377200cd38b2656069200acfe105f1004e51f801528a600641e294c1013e004c43b8861200e0e843578498813f496ca6985dd013e1bf437988731e8a206a04fd4d710ed006600a94c101c2006492d952129a5006651f8015203a514c07180d5012e025404983650a92027c00988a910c222441a584a10a760d7c71c8d5718ea3e1474840138026006204fd4c110ba027c45d4019800a094c37e86f30291005600a801926f2059c51f83970276063c067835101ce4b848f983850e3e0ea480d83a702d205ac8b340cf802a00640b39379147e0e5c09d818f0dde033c95586470e1e1c6c35695bb0e5e1b4465e80050bd6142c10980db068e08c4877904506bd033e00a801926f228fc1cb813b031e0cf437786e50c32185c1968163263e05a40b5944b2662036c396873104621c4438985eb0a162fe465e81532b82033a0c7c3a105e21abc13c81628277005400c937902ce28fc1e283d502761abcad89385031d04ee0f78d072b8204ea0f7c0050275063e1d0844e827752142f183e326fd006600c83d5027600c43778021048a00d49c9938b047e1f3c00a95b11e1a09bc51f83dd07b608ac7e0858b1d520c8c116818f19123e340f78492831f57040c743238646124c7c68f0103c50c8e29f89bd1b3e078a115c13b047e0d4c51f8397070d04ee00a8019027608ac377861506461a9c85c83db1fb650cc13783dd07aa28fc1cb83b30786478420187290e4e4f9c390943b0bbe1084b02422b8dde185419183dd07b60f541be8aeb1f46162c029915b0455100ea098222876704ec00c83dd07b60f541d98059045614fc42643b3803204eca199375006e1ba41be83b28457008c13182bd29d504ee51f826f00320f741ed83d5078a094c00a86ef02764aac115842f0862100c1318397004a19c4ae085e288071bbc95593750806) (ReplayFast.packedGroup 6 0x40b44ac402f845a00bc048813b1912208a090c6f10ab61baca0d8163045a00241ca800d024205aca1b95dd0bb21ac40068fcb074a10e4094928927664fe40568f0b0be6152c799416b82c608b41ca91c902d6361453a8f65229d04860068009072a08b40b1802b0bb21bc41ca822d02c6156c69395671b1500ae2a18fdf1b0d0036004855b0de2341c0068405086610d410595172a5653cca8a81211c6a00c40158d990e22148409984e126b23d4430388eb072a08b40b18d850c5256aa122cfff05f9082e68380090742156c3788245041624ec47585db082e315c121814b1956449c06a872327ee05b4a10420b848a082c00684050a110916105800d086600242ad8e75126a28041a4835f027a050420b897e84170034004855b1d6e1c446938dbf08fe1c2a09dc02d0056044a006cd59027601746dd93111a0e00242ad8765227204a478f820b001a08ce7768c82801b35649888ed7001a126c31a9206801b549c8f28d59197a1c4475b839526223b5c68395d50019082e988813b1ab23c7c2ad805d227204a43b28009197a1c4475b8395045a36ec6838bff041605ac19d81152189082e6ac931102763b5caea416b872a08b447581a702c6361209dccbd0e22002475b80092a4e32f438d8d071ab24c4410594f52652057c6dd876502d63bb4a0a84bd0276300a0b5d4f5212e05ac191811b0799082e1d08cbd0e364c4468387110012549c17a82fd02be0bdc5cd8eb7072905ae1c7806f1822030c4f5413b8b2a03743eb40d5806a011e3558623008d033e355826b048a011e158830a802b00dc99e94748013002400a806100ba356200ac55b0de200945f48009804a04ec02380cf1a0e002409e80d52622101400a887124a201bc7bc95ab0fb22a0200ac0cf01aa156c9fd80090296005437890751e6d035606780090ab603542be94550659035606780091a0e011c1d0855b0de21c6c2bd896b041500266838025002a011c1d0855b0de2349c1be8d59240e105c38d8435001254f473682c2819f0dfc09d80cf0bb2176c116909702c60e5c6c540cf8ab615fc0b580cf0d6200942ad80150de238f42a192d101aa04ec87e8681149d05ae06a80cf0d62009409d8677040e150c87e87da81ab1bc42ad8015004a033c358871b05d64b442be40cf804a04ec00a80470742156c378816b019e0084011805724764b4c312826f2aae0e5c1b640cf82d6009400a80470ab61bc49038233019e3d4c31295570b25033e119801502d60e841c280d5071609bc1c48015240e011c012862508c2156c3788f1107422f642a18dbd2052033a1c4c16b002a481c119861f214509be0b59168846700540b586f1070103561d0953d002a156c2c9859107e24dec2ad86f1240e553c78e80d482d70e84a9e8025002a156c378816902d6017c7268445006e3fa4961832c82d74c4402383a10ab61bc40b58dc10417082c7f2416ba6220dfc0b58169074204ec1c48765029e015c17e90330466176484b81631b1508ce09d8233212e150c13742338742015c17e816b02d254f400a80472a5e12ac83f8232871305a41bd8fc11b7605ca1c3c5d92a5d0dfe012813b0d010096012813b072d009600a92070c32156c688813b07421bc41bf8d071aca10cc9888d5d004a509431a91b706450dfe1d086f1002a156c68892070c32185c357813b2b9a415498f420985ca069c73d413b84121abc09d80150742156c9038d110c6e54f41f44209802a156c378813b04125154693832d1c9a4544a21907525523fa496192d106fe1c3c382847f0b263ff48688047240e4974a0f848906ce092c09e838705e62014931941f1f8a07f45d187d30bfa089462c8a11141212845064387802a156c378813b04125154693832d1c9a4544a21907525523fa496192d106fe1c3c382847f0b263ff4023814b2a9e409caa991fe86ff0e8410486f106a71ccc390432d81aa053a104c13b002a011c1d0855b0de21c6c38885d90bb6174c2bd87090e0a481c72682c31ece3d4410495f727c90b0e3128acd041700848bc42099e22195c5e180171f8205ca09dc015008e0e842ad8cbd262237046ac8dbb0e361c443848705240e512471991331fca082460a865702762f0a104c3a11a222294a2e90a302773ff40b940158dce0d5400a813b244a4c440a78d58838b26cc2608525041504ee09d855b002a44da09dc01506aa0d4c1a880470742156c378916f1ab215f4547871b1fc900560e2835306aa0054048803707e2156c09d859306ea01fa09dc1c506a60d5400a8091006e4b6421183f1226a109c1cb85430d02555410340158ab607141a98355002a00dc1f8859306ea0dfc2118209027626247b28b9a8277156c0e2835306aa005401b83f10b260dd41bf804706a2108c10483a1131216ec91d870f0e121a04a78401584120d4c1aa81c5002a0e846a9814f0276349a104c35507421abc82a92d8838b0d4c1a88047038900561a98351008e00540e2c1c503ab0e842ad86b101661ea402e923a838b0e842ad94550e36176cafb8d591dae3f9200ac737002a07148c580470ab61bc40ea820884170d4c1aa803708be1e1c9e5956c84130d541a986e70e561cbc3628aeb058507560ea86af06a60d440238fe1038a462c1058bcf1f2653520eac01528fe08b20e2c3a1065904ee38d826b2a7900561d08015065a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb40e4934f26a2579c15981d5075a3efa0eac7ab00523fec8829608839306ac04481d500060824047808d189a30941d782b3184a0f04376808f0112023439991ff0d660b5439081c9186a0b0c3fb87f31daa2002161c08f01123dea0eac1d5035630940e783c10dda0b541a941d5841206ac161852303aa1eac01484b700ba033a161c4c10f560354014879484130f040b6c6ed0e6605b20d5c3c10dda1ccc0b682090e6606ac05a83c10dda022c047808d04de176ca3f8cab05c64d4469f426f811602341378279196e215a13cc08b011e2f9a137c08b011a32dc42a422b970e34cc1468d2c84131ccc0d580a9015e02d41e086ed010e022c047808d041608ac9a88d3f05c2082420383a30706322c4464209810e1bb40d5873304560f0405780a90416022c047808d0412227c8fd88ac845702a405783c11ee2467c44582e30bde0edc1eb80f08413021c1e080af0152082c39980b50116023c04693511a7e0b8ca3f8208841722d41598359076e0f640fc42098116023c0468beb11322f9c45141ab8e6606aa0eacf8b098506ae0e983c10dda068616a87208307196c998416d85aa45520b5c16b28ee0e440b6901f130d05b6017815fa4e6057c1c889e902d73c6c657815f8df2189c475814b02be0034acc415f872251dc0af91f5130d057e37c862711d6052ca3b893b235a057c3ff89c082bf060c4c6414ba80a1aac02440df8d924d8c2ff40838df20122032c627009101567de890302862892023cfc503f900be006800907421bc401786ab010608ec02a85db00ca011c09380df2b360ba405a82dd073a520c87a830a81bf011c1d080550bb600bc3558c570de20024041823b0ab605340a580df02263c9c1589328808f0e8402a85db005e315c3788009010608ec2ad94192836057c0a581131e4e259c023415f8bb605aa032c3a100aa176c0178c570de20024041823b0ab601940af94192836035401b814b02d74f4c8a9942082bf00bc35580550de20024041823b0742156c0b5815f28ad05ae0a6814b01be0914089415f80ca0e8402a85db005e315c3788009010608ec00682e9073a47dc903813706b6581415890b480cb0154378855b00d605943458be880ab00bc0b58b6500aa002400680b30de2020c11d83a102be536c35c9127006e04dca0d816d0d5614c40328eec82db1aaca4186b928e25314340416b810600bc02a8009001a05aa0afc0550012020c017800d02be05ae378823b0ab6062c9f285450c2a14e4903415f80aa1bc4004802f010608ec05986ab001a0e8435c948322522d9430d9127052e0b6c16e80370a4204dc85d805b872a08b41c2915d191207f44618ec3117d015604180b3005e0034004855b0de2008400f835b0dd62d9402a822b0f51015600680b3005e00240418021003e0d6c378855b0dd6185410383cf0a86016c195805502d6425c030816c80ab156c029805500a20bdcafd858280b700340048083005e1bc42a180b30ab6008400f835b0dd60f3c35583a100b6014c94d405b801a00bc378855b0012020c010801f06b61bac30a82070166057c02d816d872a39c20afc02f0012020c010801f06b62d9405983a120ee057c1ca9314810700bc1598e690d56003400483a10ab61bc404185d90ca622ac3508b551e1a4b1c93495af207a4aa4393816d27f1020e01782b30d560e84041947f034222d41db86e717c10686017808301d203540068543016639a4014867700120e541d085db18ae0b1c0cb81a10dce112c164827b129a0fcc77680a918b90686041819b005e0e842ed8c570d5651fc2ad86f1079245ac13c80af258e035a0b6c2b324b222d41db835907b205b2041c6f10ab600bc1fa8f0d0106174ca0d906905c9020e01782b3001a0e842ad80830e2215fc2be94bf2b0e4b4437383f304f5020e15986ab11063b64abe83d90e5256b404195f0824335a417a40b380fe00241c6402f80121fbc015c00911d600242ad86f1005e00ac92280e90d16552c78682d6805700bc2ed800d0012156c1ca802b2316578c0598fdf2392082420b908d1e32342c5e481791d0102ce35880b521422de421384c4805702cc017802b034206aa015c02f00120e542ed800d0ab604847ef91c90056082473d82252b4d06ae006855b0de236f42a18e1b1b4e4384035814b1e4e3d6421383b12b950686006855b065606841b490290b1d0686017800d024205ae7ef86ce824300242ad86b1016a4dac85040b3805e176c1d08c56805f00340048395045a058c0158009072a08b40b1802f0166024c006855b0de217643589437024205ac0a78037035631f48c28f0d1fd22f74994416ba86e17640938163045a156c3788031025604dc63e91850dd618940b584ab03424f542f582e51e26197c84f93251d3235f20b5c5b70352083c84f4121a86e024c1168163267a04840958d7a82431bc42ad86eb1cda0e94aee40b3801a156c010801f004600ac2ec86b1087607540598501258e41fc6c1402f82c608b40048395283600bc090800d00561ac41c34121805e058c1168009072a00342ad87a9005500be0b1822d00120e5400683a10de200bc09086e7288a05ac99e9437005505ae1d08009072a00bc0908163045a003464c816b226a082c0a0958307ca2432105c39511a2253c4b2895922ba0f1c09990811afd05ae644894f12ca) (ReplayFast.packedGroup 6 0x3c0d681610e1a005c7918d050f2637ba007c0c111d60d9400780cb0116023c044808d183e34fc697815d1e461d6413b8d3b1a7a3504763879682f7030447586fd0de60e8c045808f011a03ac07783db0d8609fc27a817b1a7d05b606088eb242205b40c680eb07b613d20c6c1ad24220b147f0803127160e2a0b6d2110256030437e86f3074605b41608dcf031a3c8c930866c831b022c0478c251a5a34cc16e820882db030437e86f30746022c04780ef062a1b0c0bd8d2d1a8e0a2c699412b818223ac37e86f3074604ac0b6824124224e347bf9451270a0b8407580ef09ea30940bdcf2324ce19b20b6c0c111d61bf437983a3010e023c046816d0e1a05ec0d6801708be3c8c71f905f1786196402c830d26ed005e0d6801722fd05ee06086f9011602340bac3971a7105b606086fd0de60e8c045808f011202345e9816115c6307c69f82ef1ebe13120b0c0c10dfa1bcc1d18bd3011e02340d684fd026e502401985671e4611745888f131c7d04ae06088eb0dfa1bcc1d187010df21c4438b88111efe04ac0d684fd2292502495585db08ba184c8fe412b8e2e030447586fd0de60e8c043808b011e02240468c1f1a7e016427381c5284d04262d387fa819b054c3789444818f033406080c70e0200242cd8868818f030480f88408183030406387ed028203040458089037d031e6c680c1018e022c04487e7043a05040dc40c984ae0b42060c0c1101e031c6c68808818f031c05980c70e660324084812b18e621a2095c27910d658343fb410981920304045808f102e2f9c40940c999a6031c045808901921ccc0958853077a042466e8868825731cc064ccd3018e1bb4060880d0e660ef406482d5101633c498285bd2529042616a946081930d240638733196617aca5c8705078a42948ed815b0cb20e8c37b836e818f21d40608c731041030606080c7114e032441d808b011e2f9c017889c818f0304063885119a645b442f40c98182363443a40c781824bfc41d80c1011e023406388b917d622bc0b28c8b111d031e06080c710be0d240148611115e229c73483a30dee42b47bc835f0a9e1544202813d28ae2272063c0c110ea022c81c40c1835604ac06380c1106a4bfc42540c181821ccc063808b011e0b540d180c917ce2122064c0c10e6606ac16a81a304f24bfc41940c783560304073816102da0ebc063869923fd031e0b080c102da0ebc0cb80c9021206ac047808902ea000c633817b186a337c5cf8b5718aa434c063417b811e02240bd4175818205b416a83bf0dda074c1a9416d82c203041a8808b011e4f740b68c251a920ddc7fb8f8d045505b606480c106a204ac1df86ed02da07ac0f185dd2316579a0b6c1750dda03041a89119025606ac07381610576021c01b93dd019202c49a587111df20de40b64175819203040cd9238819306ac06080e702c20aec09580c90fba5004084808f011205d461283af16f6319c61a817b87c20cf462a41758116023c0e58ff11f1a351c5c382911a5903260d580c101ce058415d835102561bb4043808b0112446434d90bb006e015c0648c21075e2dec1098c3318c617e463040c98356030407381610576021c376835122321a6c85d803700ba17b434983bf011205d47e0837b076a03240e78c6c82eb03041a8812b0d1a05b63769119046505869ed80c0825703041df816c81932e94064818c821306ac066c829011a4d82064c3151fe1031e3f383350fd903060d580870116023439981a1269e04ac060927f25da33440648d45018e31fc0b08d231f7e022c0468daf0bf63502063c3dd018d032634c9584818f021c078808b011a3efc69c8109021a0ddc81040c1839247fc09581ab0342071c7df934f0e661bb4043808b011a32cc6f4912326220b540ed8d230182031c92794c91e15031eace823b015612f2060c08d01163efc9a78cb3224634ec8ff86ed1f1a2e14060869523f24aac69b8a59170205ec64340c1811a022c69c8fbf0182033406480cb249e031c7918f0b06ea34f46aa927102ea1d720e4c12b035606840e38fbf269e1bb40438217039217ac9a8924d1e1602ac9f094c8839306840d5812b0e52071c7df934f0e661bb4045808d0bd60b540ed957d1a46137c6a085fd1a85071e9a787330dda022c04487b12b0a1a6c34c91ff042e50ec74a91a70156307461585870cda4804611412b83421ccc0d586ed0256561434c92ed23fe1f44a1d412b834207449a7873303561bb40d780c10192022c044808d05aa07242e282110b8606b42858e5d2466579c3758c19025617743c586950006071c8ff8c31078a46640b78f950f1a089c77a8cb7104d07269a787330dda0224046927f25da334410783df1b8e312c8e1837118321bac34a923322aa07340e38003186205bc3f3937303f9068639981ab0dda07240d081d503561ccc045808f011a34fcac2831f049e0b549f7424f811e022c0468d3f0356075476d82411a5a093c3d88d330e6656140e487a123f208220eac1ab03921ccc045808f011a47fc0ea8d3f0f62561465387a11dce34cc12091f91a5a08261458d4683ab06ac0e481d18e661bb40d0c1d103a606820e4c7330dda023c044808d189a3094ac281c924fe47fc2e187a11dce3a7a0e4c089011e02346268c251db6083c0188018835708240d580b304dd06ae34682090356)) (q (ReplayFast.packedGroup 6 0x3260ae8109025603249ed415d94964bec4bc412ba6e62892084d2ff13e903a632d872c81cb1bbc87f400f801e3a2206fc00f1f21032e9168282818f47942a340478a76248c02386b304a60a9a060d2a3008d026e39986ed094d0226107821124fd01c619c921300cb019403880890922026c1de86af02ca030492d9055036a23ac1ea9303203605ca060c16510fe25a487b826914c5026e04d8165018e25a487b802f14c5026e04d8a311086296a04dc6fd0dea03043388de30135031e04d80fb04a61bf46cd80c124b619c46f1409b802623aa044c06500e251bc0179273150d01c60388a7100ca2944044809b19de2a541308263018e39dc4218a7c818f33bc54a809b04a62a2c7de8a2700524c1c4bd409b8136031caf78cef1529031e545814512f6445453e8047243e2a5204dccef1f8a2a541398a26811301c453880651532022454a904100e229c40fd808995322944044806f07060a5c04d8a27077a4c0c84389fa81372944044806f15320e0c14b86b50d5e0d2c7de835f04a6031c0b2809b14f9031e09e897b2786550c545409b87824b5c17a40898d5e22a433893e3102a42e49d28a8b04a60ce49838fbd07c625ec51383c52235019603880c700ca29c4528809b01be032c4e5833527ce0a5c072867127ce406c0f2808881cb3a8c8f140df9396075c52840cb9396039c97d897a813701c4024406581360192064c29726c10306379801313f101964d58065138e0304064925b01bd032697b89b480cb01c403240c780e2031c02480c90196001492d809b01bf46b44e440cb93964dcc51340c984a64d4c7de8a26818f26ac0388a710137095c98e4071813603240658071018e1ccc51f8f51125a33cc49740cb819228fc75040c99462026c5318913018f1cccb0640c186620ce44ce409b805e1ccc04d89ab1bb23d444e38cf31391026e04d82070602211c52d409b8e6637647a88d070662026c8f792f714f5026e6778a92811f093425e408d800a3e3c8c381f28117096c54e408993f64bfc4e54087a4560012038ca3f114101561a5929d008f14ec0b384050fb257443644025921a00946778934804b01c40128055008e01c4012816511a201541b182530d5e0ef445b405582ca04f41179044804b01c43578055127200944038921034e438c03783391f8e51a41e2891b102a4f3c85c825304c208541b1911b208901c602a893911c601c4b0381fc80e3238c19a825725160d8c16983c5052e3f8c16c835d036e23441a3829c80ab0154421892080ab01c4468805503fa0094498816320d63d2caa4892a80e301c4a4080550a8101c602a81fd00e252347de407180aa07f4012861500e23ef412981672456101451e823880e3185486a8d1480ab201c6778935036a238ca428076804b01c44558025126a01c42ea8087011224ac02a8195011e2344a6e86db0ae5021e02a819501d200bc04588e280e301540ca8025126a1bbc403808d010e026c208834706be04f490680708137550446885d3124210040c4802f259e238a043c08d00aa0654060809b2a820e5c04340c1811a01540ca8025126a1ba41a3835106be0d74478813d208a094c2d8887b19f206640de8230811b01540ca8025126a1854046809b06a20e5407480868137009449a86ef0821023602a8195004a24d435386150dde201c2e9855d243203942e993970ad21d9202ac025126a0154046813d1f89015602a8fc4811b174c0388405086610e4005892105ca14dc24e84d080ab009449a904500aa0594471808d22be24e2046c16511c6075c3f04089947a3b2c8ec8013024d0156a9c805511c652d476240558732009449a8807296a02241e28ff91f7a094c0b382cd01bd0096313808d1242026c4958415254204f4822802504b60152012c5d7004a45b41df819f0c220e54a46959f109e374204dc09b0c4e00bc074948d0a81026e46885d3011a189c0128d991432076409e8e9d038204b404d88b5008d02362ea808d0aba33dc01788e2811b02344558938811b189c341808d011e07f410a804704a6523409e80bc811f45b4073939b11e1023649588d102c6411404392f10376011c1ca949d11c5022e0b18fe2811302242eb8bb2811324ac1a594dd11a1021e0a9822d02c607ba012c921126a24e40128a771255009649a89390c1600bca4683630f3e18b2007c0c1018e1c04007802507ce17f47624025818e0cd4007c0c10e02003c01285a70fcd0096044800901821c042cd8cef1129003e045800f0d4e1bbc06080890dfa1bcc1d1861b010e56e46c482b1004a19c4815925b03221aec19f95e6804b0304044808d0e0200942cd887c811b3b34060408b81821bf437983a3001e1ae412e8ecd1055022606380c1235a0e8c045800f011202347348339203e0324412408b8182334c80f883e802f1aa425684f70d39003e007808b011e223406088eb28ee20e43ff8016811f3204007408b801e320406088eb001e51dc41c808b103a43dc00b408b8182003c063862b04a64c9c928401780122262007c0c111d61bf438086f30746005c00783510182022c009810881174cbca9b9284802f1be4918858513e64a12007c0c111d61bf437983a30df2022c046812b02da09440bd800f011e05d406088eb02c21c3400b408f811e023479191451c7d003e06088eb0dfa1bcc1b2808f011a) (q (ReplayFast.packedGroup 6 0x1de10380b3010212fc4cb807701fa268a040c0810166009c3258259140e002c1a58107145a565484d895a820f02cc503820700aa4d3407ec6b5146d02ce013833913c5020601380810166041c07e81070102009c103864b2bbe09d4843944f0002279441689af13223f1c30a83c50266081c01380e50dda48342ad854518de191a099d27f0e6630042c4920d0b01041e09980268103009c0408107026727544f28984820f0204013864b2bbe12fc19e82751bf237dc97f88da8103009c10387330102059467c8065020e00a4099814b145a565c51b414b804e1ccc19c90870452297a099c0270e6604ca083c207004e1ccc0408cf900ca0594083813393aa277c19c8228820f081c0839087289e28740608a14820f081c5169597018228da040c027020e0204035924312b5020601382070e66192c07286ed210e513c7e383c523fe49fc09980812486254a040ccf1077a582c04083211f6e05c41db413394d23f5450b4107928e439c4ea40e181c2530436840e58e3a1c6c38782070d4e1fe40728997146e041cb038a06820f039401382070d4e1c74387871b0ff2041c07e89d4820f1c7438786ed066503f697f899681cb009c4f2871d0e1e1c6c10387f9097e1ab497b89a6804f0394058802681cb081c0138615006e4d4c0f940d1805e00da013ca39004e210c530402781a225bc51c888501ca287c103816513620a7c77a8fe3078a086c013813d0531009e1df85dd03da079c43d8099033633a416c829704a6009cad140e581a225bc103816526e626c206ac67f020d03468738a38817703ec8d78924806f00dc0584081877a1b4cb054037800a020405d8037019f03ec8738974806f020405d86f9000a00dc095838f21ee252c4be8961069e4bfc061895712821b54142824919b502ee002812b1275020601b805ba6a603f201bc6f901761bbc30980b10d7244a435395b91162033c09594c507f200dc15d924102ea094c6cd89e10e0100de05d80b10d7256e409594c5019e00dc00286130d4e1bbc37c87b1067a0e3c02d8edb057a33ac604858d02da28f4472405b80424ff41208ceb18fe02042824037825602c435c91270176184c0b08fef019e0014adc82970df21a9c07288b122521bbc11d83a12ae200dc1a38133026e0d7412990970c8e139402d40cf8d72097205dc0bb1d9a081a05dc6f9016204ac0a540b1825623aa049c095012e387a047c5dd01560ad40f4408386ae488a003c5dd0d52066c04983bf04020aec1d8818d006d0016095800701060efc47586f900920cf437794c1011e304c194800513b63bcc05d819b032e02c410082bb075e3fd456140b18bba1a9c239843d1f1e02c491094e1095a0f4492940bb91d6276c37c8049011e0efc05d82551f1d02ee37c804911d6304ca6086150dde437c6dc80872b424902002c12b11d6001c04186f9009253041df80051ebe2f1c05d85d7033e3cb45fb8036817704ac00380830df20124475808f182602ea047c6a72982185437783bf1c2a478c0c88a4326be2f1c7fa8baf07724acc35e82012241020e1df88eb0d0606bc37c82c70d5600a430882b31cd2006c88082fb202a19e41c794f720aa26248f58e3118ca0004184823d1a362f3402980cf0402005200dc3bf012202a4057820b0336065c0fc40078256057c00385d70036020c37e88eb13fa20dc8ec40838bd6001a00dc0070df204ac47586150d4e006c04184b325c656247a74083800e04ac47586150d4e006c002958909721bbc0418bb11e19020e5e387dd04ca0d6c02c86eb0b82171c12a80d0803723ac30a816502c2001413085eb0035001e047812b11d6020c0b280d5000e0a0405dc3272b31023e09589ee81071be4024812b0e021bf447586f90dea27c44f08c050f9d001e09588eb01b603bc35f81990342020c377861527ce22c418f82b7011e1cb42ee92210e2602ec85d85670dd604dc0f580071fea059a041c12b11d61afc0cc8083034303bc3559127055a43a4abe8b79246a4b0a0ccc0db01de152c09588eb28b21aa4a029598802f1a9c30a86ef27b60aec1df930503360d4437f94530bba5364720801701e202ac15a93a0832b4b6c723418d9c9a56420b8cdcb02e105ae1ee94df0e5d03ee07d819500d71ccc0358a471ea2241c0d08a2e80d703ec03586b302d6266c8d68a4b23fe0f549b98a0a82d703ec0ca806b01f61ad4524933714160d2c0b58a450d664f9c14b91ff078a0e7a035c06b14961bcc03586fd149501ae32580fb1346266c12c8a0b1f7a1b2c364853b031a094c195806b147505ae07d816b032b04ac525416b81f6192c8f7819904b2266a07dc0fb148a068c52589d902d6065452340fb82d6291c4ec80fb145e069c51d8557018229220d3c1a713364bfc4ec41a782ca068c0c68a4a82d705ac52581a3a03e27620b5d46b20f103ee07d8a4b147e05aa07dc16b11d603ec1298d9b13b105ae0d18a4b02d629120d1c1a31da2291a0d1ccf31489068639985a51a0106664498a0a832b182437b8f43137219420c6d159120e0634517867520f106364ae8c170b4a087c0a9822d194905ee215812482eb563c0024173ab4a0984aeb416d8f964ee4323412b825605b49a9848482db04ac0048082825704ac380416184c6489c002415d881e42e2095d32f002633bca5241098de23c344e18f3f0b01) (ReplayFast.packedGroup 6 0xbf403b86ef0dda009a01bcf8d001f00e401b800f007e00ec37787190dda1c54022826705f202cc05a8ab915522abc5558abf0d02119432586ed07260d9488887970f821b1c5608659010102d638a803b0e321bbc133922900420be44c491eb0dda1bc4a58828f16122c3434080b50a2e2b4c0bf8b0a816b1194586864b016a2c0ca4987470f6e0c7422e8b04816b1bbc3788ee9293654145828b07016a408c0ab87c101ca2b4a059c0390e2a00ec38c86ef001e0114133922900420be44c491eb006e192c01f86ed0de22c745568b0f15fe2c4ca588b210d0211940628b17296e526ca828b1f163602d4059902302ae1f0456a80e58e9e486a062c64b00761bb422e8b19063a1efc3a1839306ca4442059c03b0dde1bc40bf851715a900e601f803b0dde02cc13382411fee0b1c299806100ba00e458e8aad158e2c5c56a84cf08ea3fac0bf8b1e807302cc120853300ba018401c86ef04ce0b1c7fb8037001e00fc37680e5051e2c245628b0315a62c3406284cf08ea119c7f58b0502fe1b1c32c8b4a81cb00fc0598ff7048214cc03080390dde099c16380370dda2ae45508ab30d8e03142678abf1582119c32c8ab48167003c0224081956a50e418e950a808b011404080e9154d020614887ea808b00ec556804515dd00de007803b0dde1bb433c8abf16420a3c586400f80761bbc376800f0cf2406c55f8b21026600ec37787190e2a08fc07e400f806e003c0af4037806e00fc32e8665168a1b1c5a6400f806e00fc0078abf0cb62b043638ab8801f00dc01f800f167e2d0432d86c71685003e01b803f001e196ca59800b092a0204099400f858e00dc325803f0dde1b7c37686670d021194059800f01ca2cf418e87b90ea603141488acf0af22bf2072c6c7006d003e01d94b10dda2d1c59c8307001e2cb41c9837706f62cd40ff8ae081670204059829115ed02ce363829115f900de325803f00761c6438a8b21163a2ab432e865b02022c64591846f01ca00dc56380f505ea50a45898b6706f62c5456e831303fe003c7f680b3162d03d601d803f1642197458c8b1d01ca052c577403780762c8458e80e515de1bbc38c86ed0de21c5404c82fd006d039601d86ef0dda0204a84857904ce2c5c01c8ac7058e167a059d49b16350206030950880c715bc7e2403f8dc200fc28d80e4807f018c01f80f915f100fe0598063007600fc040803b15de03a61478aec81030a44022c28d15fd00fe0318045007e02cc074810701ea1224040846502c2091c7c4817102ea1d1c3db8b2908aa2c9a0bac03b27d62b9c1488ae482e30464878416180761c6438a82f502bf1bbc376804882971bbc376804281eb00ec0a540e98166018c01d814b0c9652aa072c51d0b1d02ce01f86ed0dde2afc33c80450dc22a8c82e8ffd155d011603186ef0dda1a0455f8afb169202cc0ba403f82be192c0318107008a119401f8aa715f62bd457c848901022bcc072803b15de03fc376828f00f62bb40bc8af107260dec56d403f82be00ec386803f155a2afc14580e9155100fe083803b007e0a4458c403f808a00ec01f848905222c8201fc15f020e011407c803b092e00fc1488b16807f00fc232864b00760fac1488b15051a2c4c57f865b1646145422987c10e9e4fac573817101ea20140b041718626145401d800f079607fc0bf8add15aa04a483340f980762aec1488b1e808b041c03186ef0dda002c0b893c90016018c01d86ef0de205d45568ab1156a0c1403484691566110426c84ef098e2adc550850d008a03e41678fab03ea080c5528ec1157905d6005803b0dde1c6437686f10e2a11dc2388b371632110427782fd15960b3c17f4171954e2bd42388af8820f057c08386ef0dda529a083cabf16921174059c7170e321c3438a800b0166041c02f942d0f010586a168ad481eb00ec07f80f5158d057e031803b2956057a040c08115660134553415f957e052e590813385222bea07ed22904cd018e376839700c603f459341078dde1bc423e908481fb018401d86ef0e321bc438a8267131214cc22484ef0489018e01d86ef0dda2c4c5578b310d0219e4241864b16522cbc031828f000103963a387b708a9018e01d8b1301fe1c5c38c870d0e2a1d8c0318b330b4214540bf83ca816711dc59d4081808200fc579406380ba542201dc03b010203f438a87190dda02cc37786df0dc20c64836873d290e039439492ac8077020407e90270e2a1c6482a82c7201a1bb41c780b30e1a2c94397872d112e14449e2904f0d722ba4aa6906d165a07d4a7d873d1592018c00080e500760c3c22e904d16561e1424940fd8dda0e3c37786f104ce2bc401bc0371399020637186ed01020c6418b939481033bbc05986ef0dda012468c906d1d5e0b1c040864b0dda1bc4232845d072e52a4a818ae9165a2ca42838fa9066e115c5938adf0f7205a43a991cb0a6a53f2072c6ed01031bbc340808081671bbc37686790dda02061cb8b3080ef1bc401b4027939a2b42005c077016628d405982070016009c04080e50dda50ac33786132302219403093a714e5002e10380fd00ee041c5338a6f027e002a083d46b004d03f60408027040e1ccc07e87070ac632cc1b88d1081fb081c013873301fa33e4040807714ce09644b693c3143503f601382070e6601dc4178a3513ca26b2040c7ef004d)))) (q (q (ReplayFast.packedGroup 6 0x7941c7809701860852071c0e306a2499437f912481c70d0c1c7828101c61164338931481c7150c11c905b0329025eacb806e81231abc82a4015877e4d0c00a8405005200ac0b28091012e01bc0718217234a057416a40e389421f6204bc0290056565c014802b0d6a0c52048c6af005251fc21f842b0e4e15d49544015802a038c07780dd0be90056014802b012e12840b2830b002a026404880af0152045411c84d2822b0efc2fa940107ae1f9422d9268802b025c0148165061600ac1cb8014812f1abc0b2802900560c5410886b500de42e411c8818802b1284ad886af1822150ca2c8fd70a9242e41418e45022a41cc0004005805205941df819f05621fe400282b5056e1c9c81f83b7076a0aac37483470dce03c416480a9283e07ac178813d04a60d82002c2b1033e0efc189812b000a025c37283ff00290c560b280a50421005635780152c0a20c43234313833e0ac4166430fa69a0842186c0ed01ba038c437429d853a2452185c52305a10c1e12b8202860b050410542ff9d0616bc6a542f98866556217bc51900d90bbe0dd826900090bae232841a80f7119403d400b88da002a174c46b00150b96237800a85c711c400542e188ee002a03cc07900150b7629e800a85b311a400542d788f2002a16ac59900150b4e2d685de85a316b426041a98b5a06a2167c5ad1eb100162e58004859b173400242c98b9e0012161c5d100090b062598004857b170400242b98976001215bc5f100090ad62f78004833f067c00242b18bae0012107c5d3000906ee2b1800481cb03940dd4019841e00620c6c09503190ab619084e2854f1ab423942a393da1102049c09318710a7e3728ba8853b189c48e42218442226a0aec6af02ba102a01dc6710a8608e4118803a84f709ec108427fa122085213dc20b2746522a13cccef144509deafe8f45237d09d61f1896284df02cc1ad42698bd60012132c0c90405097684881ee84a3099c02183971ba5093e1f18210849b3d1404541d5a602085a01fc03f03a901c601f8070849300fc53640c9807e0322012c03f0049048e01f812282c700fc0b14243807e1d5a037c03f00dd08fe01f850e847700fc4a14239807e3f7a119c03f082508c601f9484845f00fc822422b807e1d82113c03f2a1d087601f8a12842f00fc53c4215807e27aa109c03f1375084601f8a40841700fc4b94209807e2772103c03f13e9080e01f89c4840300fc4d241fb807e28820fcc03f132907d601f8a2483df00fc4c741dd807e25920cec03f129d022e01f8978805700fc52b803f033a07741ea835103de44fc0c4808b130608840158e27152107be01f808b13064bec4e841dd807e022c4c18a050056490c548419d807e28ac045898300564f0c548402b807e00ac01f808b25f6260a045c03f14ae07d4515834b03de0d740ce81dd011507d601f80e703e6295c0ee8a05069200bc5489089004907ce01f8cef03a907760f9803f03ea059454281dd0026002a0fac03f14564dcc4e8402b805627420f9c03f01ce00245489301004907be01f8a2b1dea0f944e8821b0782126438d894883871ab4214812482970254954412b93fe0012068c55d000902c61a8808c80b7176c2ad8243006e03a46dc403f81a200fc05886f900b6012201fc03f0df203440244087811a378413d9381077a09ec159814a807f04ac043803e81ab341c06a40878c26021c1a6823f0f9d06d635582f503860bea062c0c5036907a6821907483cf172400241dba39e00120ecc40d0015075e0e3942283ab01240129301005e2a320e9c01b0f5505cea67835102e634420e8c3fd0926002a0e7c8cf1196232453b88c6831b03c474a90b2801f003c0c641cb801e4c22003c00f000d07260078f34838f003ca0341c5801e1332090c00f0241070600784ae837f003c49441bb801e57ca0dcc00f09b906de00790a6836b003c96f41ad801e32aa0d5c00f2a51069e00783808347003c88c41a1801e19a20ccc00f26e106460078fa2830b003c2f64175801e54420b8c00f2aad05b6007906482c3003ca76415f801e4dda0adc00f2369055e00792408297003c9594133801e5102083c00f1dc104160078fb28203003c85d40fd801e4bca07cc00f1dbd03d60078f8681d3003c7a940e5801e0baa062c00f1c7902d60078e4c8167003c78640a1801e1c82046c00f0dd501c61b19091024501ae01080230c49007600e861c80cb003c9b786ea807f1c042d1800a807317540024037801e4b1c8644005807e01c4032800b000a242403c85a5006e01ac0a1853d030a11ec2ff815b089a155201bc071007221b401b85db262200bc693899d027a45dc1f48a4c8073003c0028071011a01ac6778a4d00ca002c309866f006e242403c814300722dc485d8ea923960ae201cc16d1b1e1c6c01c408d80e200146778a4d00ca002c33780372a0e150c29e890900f24d945f7899d01030f04050406588ca019203bc42b087e4d02022c5a5001500fe3f7800480731c740824005807e00dc01c800526a6023201fc04901a200e201dc38f206900e6032917d14a100de038806512be4a1c48440278c2a511c30b8619087e0a8a007c00f0e2a1c6401386ef04ce014c29982412b69009e013942d00ee003c01d86ef0e321bb438a8af9139a3e3417e4027801e1c5c38c86f10a5e1c5401d8719006e) (q (ReplayFast.packedGroup 6 0x1fa013c017004600242ad870505521c3c388871314864e9c65e9455027634441f44023804e009401b8051029a08b40b18023072e01e45c74037804e005c21f8d58804f005c2ad8027006e515c849807704464b6201bc017004e31f4011822d02c600dc01285430472328c5cb830502fe181201bc0231ec9009e00b855b004e04b4688818f004d00ce6d18d970b5e34a2013c0170012009ca608d1f1ebe2a22013c14f0012039c09e8009004a3f140fc92f50439008e00980178012005c38f85db041e008c8c495fd009e09dc1e280270ada0f9a013d1bf066a207c15f8993031245c2011c0170bb608b4004855b0212485c19e899f0046357a00bc0091a4e005c09e899f06c6008eafe8553009d005e00b86d92689005e00b8cbc803708e42a18c5e801f003c05840158c2a021c2ac8272800f176c3888023000e03ec6f98fc6800f0ac400d8023002a1c6c0038f3903122ff4301821b004e00a6421821c804f3f14031813d2532135a011c53b00371c6c00385dd0e3e1c440fd8211003602e424c401b8bba1c6c00381fb047e3ef200ac7110bc2176c39783c50562009400a8f4701f5005609f8024800b076400240118b0e0742007c6a7000f00440588023000e009c00080e7093a1b9c35180950dd205841ab8347148619fc88d930a800f00041df80e700660a5c011849d003600ec0138015000e0ed400786b30e4a03e40388029134600da007c06f116200fc70c94110245001e00d83bf0002039c01982bb0dfe38a4011849d007606241a285b50bc21cc439786bd2b3a1c4402380ab000e428427f800f014e0a9c92982a2808f000400d803b0066039c15d8345031216d42f087310d66011c4d18200808f00042a6808e805300a40f7403380461274000801b0076009c00a80e70146029435140238046000400d803b004e0efc00a80e70d0616e40c48083076e0ee414483470dce01f434f86bd0e4a03e4036806f006600fc304809680670fcc98540238002006c01d83bf01ce16cc2f085b90312011c02d80330046188434e86b3016203047af81c30121030615d809521ae437c0b340b18002012202dc01b000200ec1df85b30bc216e40c48047012a039c02d83ab267a1cbc12a87111062059c128405b8036000401d83bf0b6617842dc8189008e009c00a80e7076a016c07c872511621a74052c607012f00fc0378e19256a048a02dc3bf0036000401d85b903120ed42d985e1008e039c02d87110e561acc047854d061d023e11586c880e301bc01f941103de048c75f820880b7028439282ca808f009c00083bf01ce0aeca00809523ba1a6c398872b07b20eac388808d0346016c03682f7061a011c5fb8fa71062059c33c8a4e80b712b4078808f0156519c0f540479e1e04049b3403b8aa20992013c0010092000407394830576500435c8d89002a5314013803b299a36d2013c3f901ce186c1868d13077e177492d8157087a48840b392532c21006e00a800101ce009c00d94830c36362435c8047298a0c341fc83ef271201b2023c00101ce186c1df93430bb601c409e92070ab6463c1ac83b110620fcc07e401b8002039c2ed801500de006c0f783490dee011c01f8f791dfa42b2023c0d5006f0304109401b8002039c00a801b007e035497f80298412011c10a401b8002039c1df93430c4e097c00d4027877e4d0c2ed819f01a20b24041941905724aa200dc5db0002156c02d8395006e19dc6eb401580020efc9ed94d1002a039c15d930503360d440e4814d077e53441a88001240e181c013918f007e005e2028628802b000400a80e70036499435980170052004c048c2390d9100a600083d5003649940738015002e33ac01f8001004a0754014841504c900a60378f79007d005e1df94d106a21bfcace93db0d32500400b80ab001e428427f853f27760a8a00dc3bf000200540509305033e4f6ca0082970312039c2f087230036005c01f8f39040603ec19a894480370f5414f8f390162080c30a91a1007d005600083bf260a067c0c487110bb64a542f08f3904c900460cf82b105dd001616a91a48003001401f924b000a0b1c1df81af00561aac73481d3266e0acc00d80c70cf244041c780011c623194184823d1a3641c45e64005877e1abc0b28029000a0054048809700220d4494a93db24ca1bfc14b80a500de445c892881502e602d49e081bc814b1accabb802a80230e3c04b83bf01221abc014802b00220374076902705ea0bf414b82af015e02941c1806e8187150c06140a582ca1abc88b9125102a53141f8814b21b5004604b83bf0d5e029400882fc814b1abc0028015012e0294014816505a20efc04880af01521524078819707b24d240928425018708e417f8e7a80230efc3578097000a005405293d700520594168802b06563f5c00880c301c60f1406b40e3849e128495b40d782ca1abc397873101ae554c3099117102a06aa061c011022e0efc002801507560ec4a17872e814b0efca0083d705ea0c6c3984097800a0efc0b280290056025c077940125960b44061409784c609841df8005012200a40158165012e037416880a50c26030c1a881908187094c1c78d9b042a082429d84a1067239ec7eb8e44814b0984014802b00de0a0c0f2838f0186082435a80a4812f09841df8005002a02443578165005200ac071806f0506) (ReplayFast.packedGroup 6 0x1d241bb82590ea649fc04e85c3184d01de000832b196201c402d805d0ce60a441458b6d1972406c7c682f280e3000402d805d0cea0cf46628267196201be19c95fc80db0f0408381ed014202bc176405da2b2000202dcce719c6017466b82e316da0d9c02d40638c7a426202ec00100b601740218ce70e06458202ec0090002339c32e8cb90cde016c02e8b6d07e24af46bb405d80020fc40c980dd1aa219bc004844680b7338c66a82e116da3d9402d8cc519ce338c66a82e116da0b6466b84a91972014c1458cb080b7335467182e10b762db202aca3f0001008e01188c8808f011c68e40519c460a341458bef1d1e398a024c18102fe328a023c16f19c5010e03f8000807f002484c402f88c60024938402b844a2e5a014ccef0175002e0058b9c804b0e840d64023a1ce03ea00dd3350a85005616e86c88027050c0c3400f8202472a006c0f90a85001e0278362800300240004005826e0232000c025260200940648203000208bc04580c904060e847e281f5057e06249828050800300040b2803f0002003c0fa8fc51f7a04f4129825f017a080a000c0090002001c108800519de46a401f80130429001e006800107323ef412980070a76032410183a1002a00ac75e84a1080a31d404c8c37249600fa00ac00100aa07ca006c00d00023ef4129834b06be001c29d8005002a00ac02a803f1dba010c387871b0e3a1aac6f984d5047500360008fbd04a6001c29d800501f6003401580159d7a1284202841521c6006c01f400d81f600047de8055007e010c12f86ab0401001e000800701f640c40124007800e0034873808a800f09a4003853b00020d2c006835f027a00540c482cd093a31d404c81e303d6086c3898df307c900560008fbd04a64f6465b83c51be60a5c39886b312461b34101832b2a4500369808024800b00340158005007e08cc87c4005800208e4006802b002a001451e834b06be04f407d8605261a086c04580070046080c1e086af0f2207b424c818901320f8465b95ed18e9008e7de82c7060d001600282d503b2181443385771c561f6426b857103ee03dc2f08147093a127c2f3854f0f9a0b0c3a981890542027200ac8190421003600681d50049003600080550472150c000844104663a943ec8677093a4a3c84e86a4800300040068028800300540148009000200ac024802f008e008c113853b04d2499435983390d99011e1de9303052e0f5434486b304d21cc2017c0010092011c0179291037609a42c7402f800200bc113824304d2366c12981bb03ce0b0c1de871b0e2208a4397832b075e0bd2017c001077a014401781dd04120d240dd826906c2079c16182530e221cbc38d8189075e4a7c66e402fa122067490a81bb04d200ba028d091040d0126000802b00921284011827b008d012600082d3077a012401f87f900ba011c02d805080bb0ef4989948a80b71acc39286871daa1b5c14b92bb1da5014600080510bc20ef439883c507ae016c5f38189000a017476a8295052e01bc1dc867103410176002805d080a3af42fb91a480bb1abc85c86b500dd016e12680fa80a3102407d82210115012631381f2808f008c13f4015805239a4037801519e600fa014c02903f5010e20a89bf0fb24434037400f801e0004073403b85c6364a01bcb99172e002c5c94033a6ea09aa017c1890585006e9bc806e801b010c00d8351001a0f54118939504e2095c149401b803600ca011c217028a082a00dc00904864bfc11d400d801208ec12e80090476080c024925500260b52004c023001200bc0244009804600241c98023004a003400d8c7d0472150c6658037179205fc7404037801a363c0068023004a006c63e82390a86332c6c3817d1d01006e0178037003632f431f86370c7a290c903401b801a008c477802300360034004854304720e5411681631b0d006e00d94c7004600940068009072a150c11c8d0b1d0205e40bb8bc91e32361a00dc023003600ec0178043801e039a01dc01b001204a409390b11ee603aca24814f087e059c9a386e70c8e0bc438e8f3c803704a401b80090ab641ec01d871d074205ec00d84392a6a059c0938f7319c23da4076958b09fd006e0118047008654dc0d8803b001204a400680230036073467084b503b64874061401b8076011c004907b02521c741d286470742423409e800d00460a6c05f82f90472006c1248d4b0366361a023c03b0e3a0034011927c8087008c004803b0e3a41ec094800d074a29aa01dc03b087210fc004907b025200dc1d28f730012423406c820d019a00bc876403b997a00de00680090ab6176c2bd80371d4e184c0c54037806e0174094857b01a500de2bd871b001a008c85586470c8200bc01b867f0012156ca9b810104dd00de00690ab0bb61c7c107871b0af6191c3ee802780620d5c7968241273a50f2006c023004e04f4006800900670d8c848825703dd009e0118d59080a359401f800d008618ba011c0090fdd005e614888705ae309a004c01700463764013866f251a002419e83010ab609b401b9311197a44cc6ac8543045a02fca24871b0e22083c09e814f03a21f74384921d22124dec5f984630dce42aca5080ef06f250f491783bb008e00cc01d84a4808f3f14706403b84ae30f201bc023004e005c6ec866f251a156c21f842b0c665034016912d00ca))) (q (ReplayFast.packedGroup 6 0x19c1bb86e5012e170c0f18f2b24e2061203dc0c51d5d01c60628d1880df043c02c8549015e072a033c04306ee06fc045406399de033a02dc29912ee0cbc0614053867a07f486a815309964dcc6e2405181120b3c05c943c809f33bc4994039844a03ea002c1390009009e9bd8050803701fc8a3400d801a00847b2401780e201ec0488bc0801b0174033867b00ba037401a806708c600c40168021074a014c0e8800d0c8e013c2a1400d802e019c02980dd006a118c0e88031004214b401683a50a860034a398092801b014c06e803500ce118c0e8805d0c76005c041800d0a86009c00d95b1004202dc05382bd0395009e38f80270071014e041806301b60364033801700a6017431e805b00de0ddc07a40638062036c033801700a6017431e805b004200b41d280bc80b70a1c1c68b9a80a7017400b80dd006a019c231811b021a074400494e30c7a18e419e83bd2599005e02e80dd006a019c231805301b2036c018802d0042016c004867b074a020c021815f02aa06ec167809903a2018c6ad9357010e0f0c05084f3023a005c195833d23a64ca43688297078a0de413a8b5d0706233a04cc0d9006200d4010802d00ce016c33d83a502be06ec167800900860554041805301b6046c087854303c6013c1e180a103720914275864704a6090480885410da20de4274409185d2395a043c16501560cf408e406780ba00b4018802111c2016c13e80870086019c33687292ac1021e02d827d004200d40169341006223841c5808d0b12025a03dc2d905c22eea038cbb91c9e0b8c7294037806e0b5c1728d9480a70464088804300ba014c03f806703a20024a71406781ba036c01a802d0042017c8e280b101324cf4072405380ba010c08581190222037406d8035006200b401084630cf607441d2863d0c72016c0af822d0a9e0024033400b80a6002c5d14067804200d4016934101064d5c0b290a1093a01c499d83770da2025c03382c080e31274afa91dd05820264033c5e10b6500ae004802a80a72fb45ce82e30fd100be04b8371011900ae0178083008600ac02990fd00e2024460681d1071a017e32c8099011611841b880e4805f00ac029805f21fa074401785270a52026201dcb970076368202fc02b010601c40298009001d01468958098801f3034319800e809f1ab433d404d97aa027c7084041890e01c2015c0090082013c029802b175a01540218517071a054c9388ba100a20a2c0438bbf067a041ca96825b0099015e112859d01f501365d08bd5009a06bc19e82c7018a41b45ac834301e602743aa90010ea2010c043902720a6144403d81d10782015caa986ab27ae47745f187fd07da0baa02bc10700ce010c5f8808b0e56505c064831106f204d45f18b7317b5013e02994230252020c0388487281100ae029802b079a036c00494231e5604bc096828302e204a42c9402b80a60104004805500ae031c03d831728c600aca1480710e1e1c4c837833c8057031c18b94631742054c01583c100860ddc1b9807b00be126a015c341009e00acafe40c98782041c0e080a125220b7c3fe8bb514fd031e18b8f2b050500060c68000818b132400040c393c60002044c0890001026e04d8000818312c400040bf8946000205ec1e1000102e63468000816b157c00040b190b20002057d5950001029e36e8000814b412c00040a39ea2000204cd2ed0001025e93f8000812320bc000408fa1f60002045d1ff0001021e381800081071ccc000407f8cde000203dc673000101de33a800080df3be4000405780020154a318ba1177e2fbc339806f00ee0004339901b05e6015c7959271019501dea31901b05e6040479d90b503be054a02fc31720da0cf4829827d00be519c05a8113018a34440b891eb14ca443c9ff923a80831b3c147804080e31c14000405b871a010a020c00900a63cac00080530082017c02d80ff0656010c1488de71b6219cc23f81831f12406c8f382851bca377c6ed8db7016a0d941bd80cb19f6047c0bc81ff01bd010602d8071000203fc02182911bce36c46ee867326fa01046f282851bb60d941bd8cfb02f207fc8a0807a80e33cac029405b80a6015428b4053800201fc03b807100b6017433986750086338c3819043131247ac0438cb901062db4243848d020a335c66a80530f724fd4672809119b2023c3a8879901150246a3d91a70d5600941d084e70a3d014e000807700b6017433a8673010e32e40418b6d00a609ac1208cbf046a26248f59043020a01fc662830300e20b1c7d78753054a1a0c0478cd9269e51ec36e408f800201fc662807700b6017433980871972020c5b6848d19aa01c416384f11f1a000a045c00100fe331402d805d0ce601dc0438cb9060619d40418b6d00a609ac11a8071058e090465f8fe707320a9434190571946040c2468cd5090e335c4c491eb2086041467187b727ea33942e1947b191a33640f8850d08a1021eab58000810701fc1478cc480ff000403b8071058e016c02e86730cea010c671870320a6403481382db05ce405465f8003197208f41848511099247ac6518eaf01ee2db4aad804900f61d1c3a487990ea63f9c04e8399035e069461340778002016c02e807120ea32c416386730086338c3818077198a409c28884c91d5e41b41a18b6d0006556c079828d009232e403d815b23da) (q (ReplayFast.packedGroup 6 0x403f80a3000a000c004800b001a2d7411680b5023215840578e60801b010c000805d06f20dd404580970b1205b2005c05d000201fc0108267067a00240018083014600c2004c0010106028c00780071f1a03040428f6501b2007c00481e300220b3c016400980f6020c00080a30006030400480450f963e34010800524d620440078085001a0b1461f82f3000e37142528ca480070084000800524d6020c0518811001e000c0058f8d00f602143e5800d201d002e00080050106028c02e807f1022002c5b58d19002a004c01b803a802b020c0008811001634648068b6b0006028c02e807f001e001c0108561015e0184036829d18161104158804d23d60b3a005c0430016000404180a300ba01fc010805f24d6005c281924b009d004e67792168017000c00080830146008400280130016150c27684ef2365004e02e800100fe020c051803e800b010c04180010146017c02e4003801e07f4000805d00fe0812000c00f000e0174001801303fa0d2c002800106ce3e341b580c1004646ac5c0931925ee2362002c00f002607f4001800700ba020c19e8b6b201a0314030806d03120ac416780052c02005414b8cb68003004c00781fd21aa004c00781fd0006020c00c80af000201547de825b0ad6140c114890a8003000c00c83c1015e0084041808f0a861abc033803d00160bd40548eb300010066009805d1702006403b928d0036000c00780070106023c00b816700ce3acc01380a7024a09a438d871d059e454a00dc0210006001c02e8083003201dc319802f00364584005401babc6150c845805103c500660078013040a07f2009c0090106004c0a180fb0c02050c07d804502fe015402580ba8027004c0608b6b000e008400c805500522dbc663828f1975006603c804516dd004e001801b003201cc0118009003a1674009401d81f657ac061401b8006001c02e801b06ce3e341b581e32356004400e4023800e01741b3918f012201ec7c683c11c6e020402a851e803b000c003805d06ce463c1b5800f003a089402b8a090a76011a00ed0310071006e003909300422d74008806103c614ac0218379012e0dd402c8169036e00ca00cc043003a001c0108b5d00320de4008809700c21f4c2c6802503a2006c01b401d8086001c010805d06d601c45ae87d306f20044052809703c6162403740199b4201245cb4011808602240078379026239cc04b40038086008c0088379045a001c00c8b5d00ba0dac7c6836700060072011c04300220de4116800700322d741b880830082026a001c1410056000c10f8ca5193a46c464f401d808600441bc801906e20f7402e822d000e2d747c6801d06ce003c04180090786069c01681a92472008c818960d12a1008e02d800f127e018cb028c368033003c0fe800900464f0c00c402d84d23c0c017401991860ce406140158e361c7c9eb4011808602940458011055a00b4004800f012e50d404183210da21a448ee80950d6608b4010805d04d20f0c0128219014204cc03282d31aa202b427c84830029004604586b300ba004403b801480230024008808b2c1e017433d80190086003c04b8035045a001c010805d07860094046806502420dd424386b116ba008c0fe93c3039d00962c4919a8023003c04b80190106002413483c3006a1aac01281b50d460b4c27084db04a656d4008931b011900d602d822d000e008419e82671b8a129464b8c9305163242016c02106aa06641c5401980421b9c1c58097014a003c02e8083001209a42c683c30032023c31986310c2a185c05086d1016e0b4c11b841903a1006601080090116001c0418055005a1b44035960f01b63bfc85b8019099500b602a800f07860084373838b012e16340b482690012020c0b5808b00ba1afc347869501420b4c20c802d00a607a49eb957b0a7e16aa016c05d01161a5404b82690012020c00783c30d1e0284169841900421b9c1c5829b0d0601f42c68607045a001c00c8149193e32146498c9519362d84034850d047a01d40a8401999de440a007c02100ba020c1a883d5252a02f40b580a501160e2c372816d055a4b049ed9256800f0084041800902a6003c051800700320f5405e93db11060ab40454019801e01540418009027a3f140fe827919de583450740078012003c02a85170106028c93881531e56008431281c7017a29649758007015e0f0417980bf05f6031401680190da1001e0078055027a001c00780550012020c05181d7067a008428b8ba300531674014400f801249c40a9802100ba020c00790fd004e07448b28543002e041c0e28b81006301145d140278086017402f8026805b2dac83694648043010c02e83770116196c04183250da2060c1258247006200b43b180970012019c13480f50bea3cac167800d00aa008411683c300b606d42528dc5190a32546488c9b0736264a010c04300ba0ddc0458183005a025c19285f504d2019c01880f5059e00247958175010e00d401081d0806b046408781e28043010c004837700ba022c0c1809704d200b419285f5001a0154074854f0cb6020c368824b048e00d401085e10892387c24e85b2805f010c13481bb005d019e041815880c32dac062906d03c5006e0218061010602cc033826b003618dc212808d02be0dc407040919f1a1c6c38e95fe810f010c0608f8d003a) (ReplayFast.packedGroup 0 0x43071a020c02e8007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37598 : (runProg 6 (evenMask 217) (s37598,get4 s37598 0) p37598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h46 h48 h52 h54 h56 h61 h64 h76 h84 h90 h96 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4035 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z5497,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7591 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R Z190 u84 84),Z4505,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),Z5741,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z7047,Z1848,Z1848⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7759 u28 28) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4822 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z6410 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,Z7221,Z1976,Z1976⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z564,Z5049,Z564,Z564⟩,⟨Z1384,(R Z6760 u108 108),Z1384,Z1384⟩,⟨(R Z2186 u108 108),(R Z7445 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z774 48),Z5540,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1739,(R Z6922 u28 28),Z1739,Z1739⟩,⟨(R u121 Z2550 121),(R Z7623 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z270,Z4631,Z270,Z270⟩,⟨Z1032,Z5954,Z1032,Z1032⟩,⟨Z1879,Z7076,Z1879,Z1879⟩,⟨(R Z2769 u125 125),(R Z7804 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4857 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z6526 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z7294,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z638,(R Z5242 u96 96),Z638,Z638⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6801,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2258,(R Z7479 u108 108),Z2258,Z2258⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5606 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,(R Z6957 u52 52),Z1759,Z1759⟩,⟨Z2607,Z7677,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z302 7),(R Z4737 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1073,Z6026,Z1073,Z1073⟩,⟨Z1921,(R Z7118 u28 28),Z1921,Z1921⟩,(R u127 Z2868 127)⟩,⟨⟨(R u26 Z452 26),Z4931,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6646 u52 52),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2069,Z7338,Z2069,Z2069⟩,Z3325⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5272,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1546 126),(R Z6835 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2332,(R Z7510 u52 52),Z2332,Z2332⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4416,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z5661,Z897,Z897⟩,⟨(R u107 Z1808 107),(R (R Z6997 u28 28) u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2652,(R Z7723 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z325 71),(R Z4780 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z6214,Z1108,Z1108⟩,⟨Z1955,Z7162,Z1955,Z1955⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z517 u43 43),(R Z4985 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6733,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),(R Z7401 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨Z696,Z5444,Z696,Z696⟩,⟨Z1614,(R Z6867 u52 52),Z1614,Z1614⟩,⟨Z2401,Z7551,Z2401,Z2401⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4055,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z5510 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,Z6893,Z1714,Z1714⟩,⟨(R u57 Z2509 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4531,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5763,Z969,Z969⟩,⟨Z1856,(R Z7058 u28 28),Z1856,Z1856⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7765 u28 28) u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4830 u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z6430,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z7251 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z599,Z5212,Z599,Z599⟩,⟨(R Z1392 u123 123),Z6779,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2228 107),(R (R Z7449 u28 28) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4203 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z805 u76 76) u96 96),Z5579,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1744,(R Z6928 u108 108),Z1744,Z1744⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7639 u108 108),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z287,Z4644,Z287,Z287⟩,⟨Z1049,Z5978,Z1049,Z1049⟩,⟨Z1897,Z7082,Z1897,Z1897⟩,⟨(R u126 Z2806 126),(R Z7819 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4864 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z6542 u28 28),Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z7302,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3257 127)⟩,⟨⟨Z649,Z5248,Z649,Z649⟩,⟨Z1476,Z6811,Z1476,Z1476⟩,⟨Z2262,(R Z7488 u52 52),Z2262,Z2262⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4331,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5613 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,(R Z6969 u52 52),Z1763,Z1763⟩,⟨Z2612,(R (R Z7693 u28 28) u108 108),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z308 7),(R Z4741 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R Z6062 u28 28),Z1077,Z1077⟩,⟨Z1925,(R Z7128 u28 28),Z1925,Z1925⟩,(R (R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z462,Z4956,Z462,Z462⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z6694 u52 52) u108 108),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7356 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3352⟩,⟨⟨Z682,Z5287,Z682,Z682⟩,⟨Z1574,(R Z6843 u28 28),Z1574,Z1574⟩,⟨(R Z2342 u125 125),Z7516,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4431 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),Z5668,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z7010,Z1820,Z1820⟩,⟨(R Z2661 u123 123),(R (R Z7737 u28 28) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4803 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1115,(R Z6310 u28 28),Z1115,Z1115⟩,⟨Z1960,Z7182,Z1960,Z1960⟩,(R u121 Z2963 121)⟩,⟨⟨(R u107 Z535 107),Z4994,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1358,(R Z6738 u28 28),Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R Z7407 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨Z702,Z5454,Z702,Z702⟩,⟨Z1659,(R Z6872 u52 52),Z1659,Z1659⟩,⟨(R u107 Z2438 107),Z7560,(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4082,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z5517 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1725,(R Z6897 u108 108),Z1725,Z1725⟩,⟨(R u57 Z2525 57),Z7607,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z982 20),Z5784,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1865 u108 108),Z7068,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2749,Z7782,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z365 71),(R Z4839 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z6470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z7259,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3202 126)⟩,⟨⟨Z621,Z5223,Z621,Z621⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6785,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7468,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4213,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5590 u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1751,Z6934,Z1751,Z1751⟩,⟨Z2587,(R (R Z7650 u28 28) u52 52),Z2587,Z2587⟩⟩,⟨⟨Z291,Z4695,Z291,Z291⟩,⟨Z1056,Z5994,Z1056,Z1056⟩,⟨Z1903,Z7090,Z1903,Z1903⟩,⟨(R u126 Z2818 126),(R Z7833 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4881 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z6562 u28 28) u52 52),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u48 Z2032 48),(R Z7322 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z653,Z5256,Z653,Z653⟩,⟨Z1490,(R Z6816 u52 52),Z1490,Z1490⟩,⟨Z2313,Z7496,Z2313,Z2313⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5630 u96 96),Z859,Z859⟩,⟨(R Z1787 u43 43),(R Z6980 u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7706,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4749 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1097 u30 30) u150 150),Z6114,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7139,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z488 u76 76),(R Z4966 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1274 121),Z6715,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z7371,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨Z686,Z5308,Z686,Z686⟩,⟨Z1590,Z6856,Z1590,Z1590⟩,⟨(R Z2347 u125 125),(R Z7523 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5685,Z917,Z917⟩,⟨Z1827,(R Z7023 u108 108),Z1827,Z1827⟩,⟨Z2695,(R (R Z7746 u28 28) u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z333 71),(R Z4811 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R Z6362 u28 28),Z1121,Z1121⟩,⟨Z1965,Z7196,Z1965,Z1965⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z548,Z5006,Z548,Z548⟩,⟨Z1368,(R Z6746 u52 52),Z1368,Z1368⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7417,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3420⟩,⟨⟨(R u7 Z707 7),Z5468,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z6877,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),(R Z7578 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4103,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,Z5526,Z754,Z754⟩,⟨Z1734,Z6905,Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z7619 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z4575,Z247,Z247⟩,⟨Z1024,Z5833,Z1024,Z1024⟩,⟨(R Z1869 u108 108),(R Z7072 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2761,Z7786,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),(R Z4845 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z6506,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z7279 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z629,(R Z5236 u96 96),Z629,Z629⟩,⟨Z1447,(R Z6789 u108 108),Z1447,Z1447⟩,⟨(R u48 Z2253 48),(R Z7475 u108 108),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z4239,Z35,Z35⟩,⟨(R u1 Z817 1),(R Z5596 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z6942 u108 108),Z1755,Z1755⟩,⟨Z2598,Z7673,Z2598,Z2598⟩⟩,⟨⟨Z295,Z4715,Z295,Z295⟩,⟨Z1064,Z6010,Z1064,Z1064⟩,⟨Z1911,Z7102,Z1911,Z1911⟩,⟨(R u127 Z2862 127),(R (R Z7844 u52 52) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4899 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6610,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2042 56),(R Z7333 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3319⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5264,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1498 u125 125),Z6831,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7503,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4403,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z877 20),Z5653,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1791 u43 43),(R Z6990 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2645,Z7718,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z320 71),(R Z4773 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6162 u52 52),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1951,Z7158,Z1951,Z1951⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4977,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),Z6726,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z7384 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3378⟩,⟨⟨Z691,(R Z5433 u96 96),Z691,Z691⟩,⟨(R u127 Z1595 127),(R Z6861 u52 52),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2391 126),Z7533,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4473,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z954,Z5715,Z954,Z954⟩,⟨Z1836,Z7037,Z1836,Z1836⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7752 u28 28) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4816 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,(R Z6386 u108 108),Z1126,Z1126⟩,⟨Z1972,Z7209,Z1972,Z1972⟩,Z3071⟩,⟨⟨Z555,Z5019,Z555,Z555⟩,⟨Z1373,Z6751,Z1373,Z1373⟩,⟨Z2171,Z7438,Z2171,Z2171⟩,Z3427⟩,⟨⟨(R u7 Z716 7),Z5483,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6885,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2461 48),(R Z7586 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4036 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z5501,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z6890,Z1706,Z1706⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7592 u28 28),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4507,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z966 u84 84),Z5745,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1850,(R Z7049 u108 108),Z1850,Z1850⟩,⟨Z2719,(R Z7760 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),(R Z4824 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z6418,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z7223 u108 108),Z1977,Z1977⟩,Z3115⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5052,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R Z1389 u123 123),Z6764,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2187,(R Z7446 u28 28),Z2187,Z2187⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,Z5545,Z775,Z775⟩,⟨Z1740,Z6925,Z1740,Z1740⟩,⟨(R u121 Z2551 121),(R Z7625 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z271,Z4635,Z271,Z271⟩,⟨Z1044,Z5958,Z1044,Z1044⟩,⟨Z1893,Z7077,Z1893,Z1893⟩,⟨(R Z2770 u125 125),(R Z7808 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4860 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z6530,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z7295,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3245 127)⟩,⟨⟨Z644,(R Z5243 u96 96),Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6802 u108 108),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2259 48),Z7480,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z5609 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,(R Z6961 u28 28),Z1760,Z1760⟩,⟨Z2608,(R Z7689 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4738 u76 76) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,Z6030,Z1074,Z1074⟩,⟨Z1922,Z7122,Z1922,Z1922⟩,(R u127 Z2869 127)⟩,⟨⟨(R u26 Z456 26),Z4935,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6650,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7339 u108 108),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3326⟩,⟨⟨Z679,Z5273,Z679,Z679⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6837 u52 52),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2334,(R Z7512 u28 28),Z2334,Z2334⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5664,Z909,Z909⟩,⟨Z1814,(R Z6998 u28 28),Z1814,Z1814⟩,⟨Z2655,(R Z7725 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z326 71),(R Z4782 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,Z6246,Z1112,Z1112⟩,⟨Z1956,(R Z7163 u108 108),Z1956,Z1956⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z518 u43 43),(R Z4986 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6734,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7403,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨Z699,Z5446,Z699,Z699⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6869,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2403 48),Z7552,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z740 71),(R Z5511 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,Z6894,Z1717,Z1717⟩,⟨(R u57 Z2512 57),(R Z7596 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),Z5766,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1857,Z7062,Z1857,Z1857⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7768 u28 28) u52 52),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4832 u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z6434 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z7252 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z606,Z5216,Z606,Z606⟩,⟨(R Z1393 u123 123),Z6780,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2230 107),(R (R Z7451 u28 28) u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4207,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z806 u76 76) u112 112),Z5582,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1746,Z6931,Z1746,Z1746⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7641 u52 52),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z288,Z4675,Z288,Z288⟩,⟨Z1051,Z5982,Z1051,Z1051⟩,⟨Z1899,Z7084,Z1899,Z1899⟩,⟨(R u126 Z2807 126),(R Z7823 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4866 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z6546 u28 28),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z7303 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z650,Z5250,Z650,Z650⟩,⟨Z1484,Z6812,Z1484,Z1484⟩,⟨(R Z2266 u43 43),(R Z7491 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z5615 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,(R Z6972 u28 28),Z1764,Z1764⟩,⟨Z2613,(R (R Z7695 u28 28) u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),(R Z4745 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z6074,Z1079,Z1079⟩,⟨Z1928,(R Z7132 u28 28),Z1928,Z1928⟩,(R (R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z473,Z4960,Z473,Z473⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6698 u108 108),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7357 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3353⟩,⟨⟨Z683,Z5290,Z683,Z683⟩,⟨(R Z1577 u63 63),(R (R Z6844 u28 28) u108 108),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2344 u125 125),Z7517,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4439 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z5670,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z7016,Z1822,Z1822⟩,⟨(R Z2663 u123 123),(R (R Z7739 u28 28) u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4807 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z6326,Z1116,Z1116⟩,⟨Z1961,Z7188,Z1961,Z1961⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u107 Z538 107),Z4996,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1359,Z6742,Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z7412,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨Z703,Z5462,Z703,Z703⟩,⟨(R u1 Z1663 1),Z6873,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7566 u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z5519 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z6898,Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z7608 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4566,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),Z5823,(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148)⟩,⟨(R Z1866 u108 108),Z7069,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2755,(R Z7783 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z366 71),(R Z4841 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z6494 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z7266,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z623,Z5229,Z623,Z623⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6786,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7469,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5592 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1752,(R Z6936 u28 28),Z1752,Z1752⟩,⟨Z2589,Z7654,Z2589,Z2589⟩⟩,⟨⟨Z292,Z4701,Z292,Z292⟩,⟨Z1058,Z5998,Z1058,Z1058⟩,⟨Z1905,Z7096,Z1905,Z1905⟩,⟨Z2825,(R Z7837 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4890 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,(R Z6566 u28 28),Z1196,Z1196⟩,⟨(R u48 Z2035 48),Z7326,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨(R Z1495 u125 125),Z6823,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7497 u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4371 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z5641 u96 96),Z864,Z864⟩,⟨Z1788,(R Z6982 u28 28),Z1788,Z1788⟩,⟨Z2640,(R Z7708 u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z317 7),(R Z4770 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6118,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7146,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4967,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),Z6716,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),Z7377,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3373⟩,⟨⟨Z687,Z5421,Z687,Z687⟩,⟨Z1591,Z6857,Z1591,Z1591⟩,⟨(R u126 Z2380 126),(R Z7525 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4452 u96 96),Z141,Z141⟩,⟨(R u20 Z924 20),Z5696,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1829,Z7024,Z1829,Z1829⟩,⟨Z2700,(R Z7748 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z334,(R (R Z4813 u76 76) u96 96),Z334,Z334⟩,⟨Z1123,Z6370,Z1123,Z1123⟩,⟨Z1968,Z7197,Z1968,Z1968⟩,(R u57 Z3020 57)⟩,⟨⟨Z550,Z5010,Z550,Z550⟩,⟨Z1369,Z6748,Z1369,Z1369⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7419 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u7 Z710 7),Z5469,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z6879 u52 52) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7581,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z5527,Z758,Z758⟩,⟨Z1735,Z6911,Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z7620,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z267,Z4581,Z267,Z267⟩,⟨Z1025,Z5855,Z1025,Z1025⟩,⟨(R Z1870 u108 108),Z7073,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2764,Z7798,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),(R Z4847 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z6510,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z7281 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z631,(R Z5237 u96 96),Z631,Z631⟩,⟨Z1461,(R Z6796 u28 28),Z1461,Z1461⟩,⟨(R u48 Z2254 48),Z7476,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z819 1),(R Z5598 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1756,Z6953,Z1756,Z1756⟩,⟨Z2599,(R Z7674 u108 108),Z2599,Z2599⟩⟩,⟨⟨Z296,Z4716,Z296,Z296⟩,⟨Z1067,(R Z6014 u108 108),Z1067,Z1067⟩,⟨Z1914,(R Z7103 u108 108),Z1914,Z1914⟩,⟨Z2863,(R Z7845 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z436,Z4922,Z436,Z436⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6622 u52 52),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u56 (R u48 Z2044 48) 56),Z7335,(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,Z3321⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5266,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),Z6832,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2323,Z7506,Z2323,Z2323⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4404,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5655,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u107 Z1793 107),(R Z6993 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2646,(R Z7719 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z321 71),(R Z4774 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z6178,Z1103,Z1103⟩,⟨Z1952,(R Z7159 u108 108),Z1952,Z1952⟩,(R u57 Z2947 57)⟩,⟨⟨Z493,(R Z4979 u96 96),Z493,Z493⟩,⟨(R Z1282 u90 90),(R Z6729 u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7386 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380⟩,⟨⟨Z692,(R Z5437 u96 96),Z692,Z692⟩,⟨(R u127 Z1597 127),Z6863,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2393 126),Z7534,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3825⟩⟩,⟨⟨⟨Z163,Z4474,Z163,Z163⟩,⟨Z956,Z5726,Z956,Z956⟩,⟨(R (R Z1843 u52 52) u164 164),Z7038,(R (R Z1843 u52 52) u164 164),(R (R Z1843 u52 52) u164 164)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7754 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4818 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,(R Z6394 u52 52),Z1127,Z1127⟩,⟨Z1973,Z7210,Z1973,Z1973⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z557,Z5034,Z557,Z557⟩,⟨Z1375,Z6753,Z1375,Z1375⟩,⟨Z2180,(R Z7440 u108 108),Z2180,Z2180⟩,Z3428⟩,⟨⟨(R u7 Z719 7),Z5486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z6886,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2463 48),(R Z7588 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z5504,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z6891 u28 28),Z1712,Z1712⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z7593 u28 28) u108 108),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4508,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z967 u84 84),Z5748,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,Z7053,Z1851,Z1851⟩,⟨Z2735,(R (R Z7761 u28 28) u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4826 u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z6422,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z7232,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z5210,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R Z1390 u123 123),Z6767,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2188 u108 108),(R Z7447 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z777 48),Z5549,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1741,Z6926,Z1741,Z1741⟩,⟨Z2556,(R Z7633 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z272,Z4641,Z272,Z272⟩,⟨Z1046,Z5970,Z1046,Z1046⟩,⟨Z1894,(R Z7078 u108 108),Z1894,Z1894⟩,⟨(R Z2771 u125 125),(R Z7810 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4862 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z6534 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z7297 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3246 127)⟩,⟨⟨Z646,(R Z5245 u96 96),Z646,Z646⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6804 u52 52),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2260 48),(R Z7481 u52 52),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4323,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5611 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,Z6965,Z1761,Z1761⟩,⟨Z2610,(R Z7691 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z305 7),(R Z4739 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,Z6050,Z1075,Z1075⟩,⟨Z1923,Z7123,Z1923,Z1923⟩,(R Z2874 u120 120)⟩,⟨⟨(R u26 Z459 26),Z4952,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z6682 u52 52),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2078 u112 112),Z7340,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3328⟩,⟨⟨Z680,Z5275,Z680,Z680⟩,⟨Z1553,(R Z6841 u28 28),Z1553,Z1553⟩,⟨Z2336,Z7513,Z2336,Z2336⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4424 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5666,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R (R Z6999 u28 28) u52 52),Z1818,Z1818⟩,⟨Z2658,(R Z7732 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4800 u76 76) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1113,Z6294,Z1113,Z1113⟩,⟨Z1957,Z7164,Z1957,Z1957⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z519 u43 43),(R Z4989 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,Z6735,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7405,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨Z700,Z5450,Z700,Z700⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6870 u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2405 48),(R Z7557 u108 108),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4067,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R Z5513 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z6895,Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z7599,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4539,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z973 20),Z5777,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1860,Z7063,Z1860,Z1860⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7770,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4836 u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z6442 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R (R Z7253 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z609,Z5217,Z609,Z609⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z6782,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2233 107),Z7455,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5587 u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1749,Z6932,Z1749,Z1749⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7646 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,Z4679,Z289,Z289⟩,⟨Z1053,Z5986,Z1053,Z1053⟩,⟨Z1900,(R Z7085 u28 28),Z1900,Z1900⟩,⟨(R u126 Z2815 126),(R Z7825 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4877 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,(R Z6550 u28 28),Z1184,Z1184⟩,⟨Z2030,Z7314,Z2030,Z2030⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z651,Z5253,Z651,Z651⟩,⟨Z1485,Z6813,Z1485,Z1485⟩,⟨Z2295,Z7494,Z2295,Z2295⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z5626 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,⟨Z2630,Z7699,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z310 7),(R Z4746 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z6078,Z1082,Z1082⟩,⟨Z1931,(R (R Z7133 u28 28) u108 108),Z1931,Z1931⟩,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6710 u52 52),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7360 u28 28) u52 52),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3355⟩,⟨⟨Z684,Z5301,Z684,Z684⟩,⟨(R Z1578 u63 63),(R (R Z6846 u28 28) u52 52),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2345 u125 125),(R Z7518 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4440 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),Z5681,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,Z7017,Z1823,Z1823⟩,⟨(R Z2665 u123 123),(R Z7742 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4808 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z6350,Z1118,Z1118⟩,⟨Z1962,Z7189,Z1962,Z1962⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z540 u76 76),Z4997,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6743,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2136,(R Z7413 u28 28),Z2136,Z2136⟩,Z3415⟩,⟨⟨Z704,Z5465,Z704,Z704⟩,⟨(R u1 Z1666 1),(R Z6874 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),(R Z7568 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z5521,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R Z6899 u52 52),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z7612,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4567,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),Z5826,(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148)⟩,⟨Z1867,Z7070,Z1867,Z1867⟩,⟨Z2757,Z7784,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z367 71),(R Z4843 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z6498,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z7272,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z625,Z5233,Z625,Z625⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6787,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7470 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z5593 u96 96),Z811,Z811⟩,⟨Z1753,Z6940,Z1753,Z1753⟩,⟨Z2590,Z7661,Z2590,Z2590⟩⟩,⟨⟨Z293,Z4703,Z293,Z293⟩,⟨Z1060,Z6002,Z1060,Z1060⟩,⟨Z1908,(R Z7097 u28 28),Z1908,Z1908⟩,⟨(R u56 Z2826 56),(R (R Z7838 u52 52) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4892 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1197 56),Z6582,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 (R u48 Z2038 48) 56),(R Z7328 u108 108),(R u56 (R u48 Z2038 48) 56),(R u56 (R u48 Z2038 48) 56)⟩,Z3317⟩,⟨⟨Z657,Z5260,Z657,Z657⟩,⟨(R Z1496 u125 125),Z6824,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7499 u52 52),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4383,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z869 26),(R Z5645 u96 96),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1789 u43 43),Z6986,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2642,Z7712,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4771 u76 76) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6126,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7147,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4969,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),Z6723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2093 57),Z7378,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3375⟩,⟨⟨Z689,(R Z5431 u96 96),Z689,Z689⟩,⟨(R u127 Z1592 127),Z6858,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2382 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3757⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4463 u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z926 20),Z5703,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1831,(R Z7025 u52 52),Z1831,Z1831⟩,⟨Z2706,(R Z7749 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z335 7),(R Z4814 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z6374,Z1124,Z1124⟩,⟨Z1969,(R Z7198 u108 108),Z1969,Z1969⟩,(R u57 Z3022 57)⟩,⟨⟨Z551,Z5015,Z551,Z551⟩,⟨Z1370,Z6749,Z1370,Z1370⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7420,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨(R u7 Z713 7),Z5471,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z6883 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7582,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4107,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z770,Z5528,Z770,Z770⟩,⟨Z1736,Z6919,Z1736,Z1736⟩,⟨(R u121 Z2547 121),(R Z7621 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z268,Z4583,Z268,Z268⟩,⟨Z1028,Z5858,Z1028,Z1028⟩,⟨Z1871,Z7074,Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R Z7799 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z386,(R Z4849 u76 76),Z386,Z386⟩,⟨(R u71 Z1167 71),Z6514,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z7283 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z632,(R Z5239 u96 96),Z632,Z632⟩,⟨Z1464,Z6799,Z1464,Z1464⟩,⟨(R u48 Z2255 48),(R Z7477 u52 52),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5603 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z6954,Z1757,Z1757⟩,⟨Z2602,Z7675,Z2602,Z2602⟩⟩,⟨⟨Z297,(R Z4734 u76 76),Z297,Z297⟩,⟨Z1070,Z6018,Z1070,Z1070⟩,⟨Z1919,Z7112,Z1919,Z1919⟩,(R u127 Z2865 127)⟩,⟨⟨Z440,(R Z4924 u96 96),Z440,Z440⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6626,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u56 (R u48 Z2047 48) 56),Z7336,(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,Z3322⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5269,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1535 126),Z6833,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,Z7507,Z2325,Z2325⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4408,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z881 26),Z5658,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u107 Z1799 107),(R Z6995 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2649,Z7720,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),(R Z4778 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z6190,Z1105,Z1105⟩,⟨Z1953,Z7160,Z1953,Z1953⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z514,(R Z4981 u96 96),Z514,Z514⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6731,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),Z7398,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨Z693,(R Z5441 u96 96),Z693,Z693⟩,⟨(R u127 Z1598 127),Z6864,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2394 126),Z7541,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4475,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z958,Z5730,Z958,Z958⟩,⟨Z1845,Z7040,Z1845,Z1845⟩,⟨(R Z2716 u84 84),(R (R Z7755 u28 28) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4820 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,Z6398,Z1128,Z1128⟩,⟨Z1974,(R Z7211 u108 108),Z1974,Z1974⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z559,Z5042,Z559,Z559⟩,⟨Z1379,(R Z6754 u28 28),Z1379,Z1379⟩,⟨(R Z2183 u108 108),(R Z7442 u52 52),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3430⟩,⟨⟨(R u7 Z720 7),Z5494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z6887,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2472 48),(R Z7589 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R Z5509 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,Z6892,Z1713,Z1713⟩,⟨Z2507,(R Z7594 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z194,Z4530,Z194,Z194⟩,⟨(R Z968 u84 84),Z5762,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,Z7056,Z1854,Z1854⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4828 u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z6426,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z7242,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3119 u123 123)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5211,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z1391 u123 123),Z6773,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2226 107),(R Z7448 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4199,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,Z5564,Z779,Z779⟩,⟨Z1743,Z6927,Z1743,Z1743⟩,⟨Z2560,Z7637,Z2560,Z2560⟩⟩,⟨⟨Z286,Z4643,Z286,Z286⟩,⟨Z1047,Z5974,Z1047,Z1047⟩,⟨Z1895,(R Z7080 u52 52),Z1895,Z1895⟩,⟨(R u126 Z2803 126),(R (R Z7813 u52 52) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4863 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R Z6538 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z7301,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3247 127)⟩,⟨⟨Z647,Z5247,Z647,Z647⟩,⟨Z1475,(R Z6808 u28 28),Z1475,Z1475⟩,⟨(R u48 Z2261 48),(R (R Z7484 u52 52) u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4329,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z5612 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z6967 u108 108),Z1762,Z1762⟩,⟨Z2611,(R Z7692 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z306 7),(R Z4740 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z6058,Z1076,Z1076⟩,⟨Z1924,(R Z7124 u108 108),Z1924,Z1924⟩,(R u56 Z2888 56)⟩,⟨⟨(R u26 Z460 26),Z4954,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1235,Z6686,Z1235,Z1235⟩,⟨(R Z2079 u120 120),Z7347,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3351⟩,⟨⟨Z681,Z5286,Z681,Z681⟩,⟨Z1554,(R Z6842 u28 28),Z1554,Z1554⟩,⟨Z2339,Z7515,Z2339,Z2339⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4427 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z5667,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z7003,Z1819,Z1819⟩,⟨(R Z2660 u123 123),(R Z7735 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4801 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z6306,Z1114,Z1114⟩,⟨Z1959,(R Z7165 u52 52),Z1959,Z1959⟩,(R u121 Z2962 121)⟩,⟨⟨Z531,Z4992,Z531,Z531⟩,⟨Z1352,Z6737,Z1352,Z1352⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7406,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨Z701,Z5452,Z701,Z701⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6871,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7559 u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4071 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R Z5515 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z6896,Z1724,Z1724⟩,⟨(R u57 Z2524 57),Z7606,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4547,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z976 20),Z5781,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1863,(R Z7064 u108 108),Z1863,Z1863⟩,⟨Z2746,Z7776,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z364 71),(R Z4838 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z6450,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R (R Z7255 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z620,Z5220,Z620,Z620⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6783 u28 28),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7462,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4211,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5588 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1750,Z6933,Z1750,Z1750⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7648 u28 28) u108 108),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,Z4687,Z290,Z290⟩,⟨Z1054,(R Z5990 u28 28),Z1054,Z1054⟩,⟨Z1902,Z7089,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R (R Z7828 u52 52) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4878 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1193 20),(R (R Z6554 u28 28) u108 108),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2031,Z7320,Z2031,Z2031⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z652,Z5254,Z652,Z652⟩,⟨Z1487,(R Z6814 u108 108),Z1487,Z1487⟩,⟨Z2310,Z7495,Z2310,Z2310⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4361,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5627 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,(R Z6978 u108 108),Z1766,Z1766⟩,⟨Z2632,Z7705,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),(R Z4747 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z6098,Z1088,Z1088⟩,⟨Z1937,(R (R Z7135 u28 28) u52 52),Z1937,Z1937⟩,(R (R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4964,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1248 57),Z6713,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z7364,Z2083,Z2083⟩,Z3359⟩,⟨⟨Z685,Z5305,Z685,Z685⟩,⟨(R Z1579 u63 63),Z6850,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2346 u125 125),(R Z7520 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4447 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z5682,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,Z7022,Z1825,Z1825⟩,⟨Z2694,(R Z7743 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),(R Z4809 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,Z6358,Z1119,Z1119⟩,⟨Z1963,(R Z7192 u28 28),Z1963,Z1963⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z547,Z5000,Z547,Z547⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6744 u108 108),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2151,Z7415,Z2151,Z2151⟩,Z3417⟩,⟨⟨Z705,Z5467,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z6876 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),Z7572,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z5522,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,Z6900,Z1730,Z1730⟩,⟨(R u121 Z2541 121),Z7618,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4571,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z5830,Z1023,Z1023⟩,⟨(R Z1868 u108 108),Z7071,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2758,(R Z7785 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),(R Z4844 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z6502,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z7278,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126)⟩,⟨⟨Z628,(R Z5235 u96 96),Z628,Z628⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z6788,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7474,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z5594 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z6941,Z1754,Z1754⟩,⟨Z2596,Z7667,Z2596,Z2596⟩⟩,⟨⟨Z294,Z4704,Z294,Z294⟩,⟨Z1062,Z6006,Z1062,Z1062⟩,⟨Z1909,Z7101,Z1909,Z1909⟩,⟨(R Z2851 u63 63),(R Z7839 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4896 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1199 20),Z6602,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u48 Z2041 48),Z7332,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3318⟩,⟨⟨Z663,Z5263,Z663,Z663⟩,⟨(R Z1497 u125 125),(R Z6829 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7501,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4391,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z5648 u96 96),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1790 u43 43),(R Z6988 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2643,(R Z7714 u108 108),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),(R Z4772 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6130 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7153,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z491 u90 90),Z4973,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),Z6725,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z7383,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3376⟩,⟨⟨Z690,(R Z5432 u96 96),Z690,Z690⟩,⟨(R u127 Z1594 127),(R Z6859 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2384 126),(R (R Z7529 u28 28) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4464 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z943,Z5713,Z943,Z943⟩,⟨Z1833,Z7026,Z1833,Z1833⟩,⟨(R Z2713 u120 120),(R (R Z7750 u28 28) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4815 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,Z6382,Z1125,Z1125⟩,⟨Z1971,(R Z7200 u52 52),Z1971,Z1971⟩,(R u57 Z3033 57)⟩,⟨⟨Z553,Z5016,Z553,Z553⟩,⟨Z1372,Z6750,Z1372,Z1372⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7428,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u7 Z714 7),Z5482,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z6884,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2459 48),(R Z7584 u108 108),(R u48 Z2459 48),(R u48 Z2459 48)⟩,(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z771 48),Z5530,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1738,Z6920,Z1738,Z1738⟩,⟨(R u121 Z2548 121),Z7622,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z269,Z4627,Z269,Z269⟩,⟨Z1030,Z5864,Z1030,Z1030⟩,⟨Z1874,Z7075,Z1874,Z1874⟩,⟨(R Z2767 u125 125),(R Z7801 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z387,(R Z4853 u76 76),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z6518 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R (R Z7288 u52 52) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z635,(R Z5241 u96 96),Z635,Z635⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6800,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z7478,Z2256,Z2256⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4315,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z5604 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z6955 u108 108),Z1758,Z1758⟩,⟨Z2605,(R Z7676 u52 52),Z2605,Z2605⟩⟩,⟨⟨Z298,(R Z4736 u76 76),Z298,Z298⟩,⟨Z1072,(R Z6022 u52 52),Z1072,Z1072⟩,⟨Z1920,Z7113,Z1920,Z1920⟩,(R u127 Z2866 127)⟩,⟨⟨(R u26 Z450 26),Z4927,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6634,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,Z7337,Z2057,Z2057⟩,Z3323⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5271,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1536 126),Z6834,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2330,(R Z7508 u108 108),Z2330,Z2330⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4415,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z882 26),Z5659,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z1805 107),(R Z6996 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2651,(R Z7721 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),(R Z4779 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1106,(R Z6194 u28 28),Z1106,Z1106⟩,⟨Z1954,(R Z7161 u52 52),Z1954,Z1954⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z515 u43 43),(R Z4983 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6732,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z7400,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨Z695,Z5443,Z695,Z695⟩,⟨(R Z1600 u96 96),(R Z6865 u108 108),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2396 u112 112),Z7547,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4484,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z961,Z5739,Z961,Z961⟩,⟨Z1847,(R Z7043 u28 28),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7757 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4821 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z6406,Z1129,Z1129⟩,⟨Z1975,(R Z7217 u28 28),Z1975,Z1975⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z561,Z5045,Z561,Z561⟩,⟨Z1381,Z6758,Z1381,Z1381⟩,⟨(R Z2185 u108 108),(R Z7444 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3441⟩,⟨⟨(R u7 Z722 7),Z5495,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z6888,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7590 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,(R Z4031 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37598 ok37598)
