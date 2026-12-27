import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30295 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 13960151120) (lf 90117)) (node (lf 12013854883) (lf 85767947206684) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 116555346772022) (lf 1679437) (lf 1679437)) (node (lf 7584178279) (lf 1130496975696117792) (lf 7584178279) (lf 7584178279))) (node (node (lf 221195) (lf 868363) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 11543167020) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 954868681233039424) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477928) (lf 138003608223814) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1204243) (lf 1008923970718318603) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 125358016593996) (lf 4094124061) (lf 4094124061)) (node (lf 6510338139) (lf 9150548947436481200212) (lf 6510338139) (lf 6510338139)) (node (lf 3162395) (lf 93467883945996) (lf 3162395) (lf 3162395))) (node (node (lf 10805813403) (lf 900825483422728216) (lf 10805813403) (lf 10805813403)) (node (lf 125907571876035) (lf 900814490990870572) (lf 125907571876035) (lf 125907571876035)) (node (lf 1044961022799544484) (lf 138000118751274) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178833) (lf 8560289137286418513952) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 123154362794008) (lf 936856480001867844) (lf 1204359)) (node (lf 1368103) (lf 7527136358968959959068) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1117018059967332406) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 1130514568150859812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 13422362678) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916741) (lf 918844282663174216) (lf 14295916741) (lf 14295916741)) (node (lf 974943) (lf 76974940848136) (lf 974943) (lf 974943))) (node (node (lf 1286277) (lf 125353386180708) (lf 1286277) (lf 1286277)) (node (lf 12886466734) (lf 126458199326806) (lf 12886466734) (lf 12886466734)) (node (lf 53332690051105) (lf 117654858448982) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309861) (lf 114358605185036) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 1035944469373550616) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 8412724198492798189612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127558852821158) (lf 1130514566271811592) (lf 127558852821158) (lf 127558852821158)) (node (lf 3440987) (lf 12349390886) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 122059750096976) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1116998268757737530) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1130511270018580522) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 9329000506) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 737338) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 9150611991234194735176) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 104462731952136) (lf 3318163) (lf 3318163))) (node (node (lf 963857191810515078) (lf 85769423388696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197744817) (lf 136354743648356) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564941984) (lf 123152416637018) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309873) (lf 10066903062) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 126450951569432) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 6040272950) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 1130517865075179532) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457381) (lf 7453340383171314171946) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 14228217940) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 85769021243420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 1117010363385823290) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974935) (lf 138002669437008) (lf 974935) (lf 974935))) (node (node (lf 2214731785) (lf 954875280517398604) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 12885819456) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 112157702963276) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 8559964867118130970636) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 918828887084204056) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570617411) (lf 1008900880973905964) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264549) (lf 1117015860944126048) (lf 57731139264549) (lf 57731139264549)) (node (lf 3473729) (lf 8191093047033168429088) (lf 3473729) (lf 3473729))) (node (node (lf 1008911880453079196) (lf 136349911810076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1663051) (lf 918844280247222326) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 1130525562327777302) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 111062486171696) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 105562176487435) (lf 1044957171689521246) (lf 548871)) (node (lf 8338730055520019054755) (lf 85769423601692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1035945568885194806) (lf 42336231399437) (lf 42336231399437)) (node (lf 925799) (lf 1130511269347491872) (lf 925799) (lf 925799))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 385067) (lf 112161729380396) (lf 385067) (lf 385067)) (node (lf 14295916739) (lf 105560633196608) (lf 14295916739) (lf 14295916739)) (node (lf 140754200363192) (lf 1130525565817438282) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5570256915) (lf 125353654517850) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 1117009263874228308) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 96766418878476) (lf 3375389) (lf 3375389))) (node (node (lf 14832378013) (lf 105560632983576) (lf 14832378013) (lf 14832378013)) (node (lf 117111747322053) (lf 918828889500385324) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 138003608412254) (lf 7047274567) (lf 7047274567)) (node (lf 3342675) (lf 7010555471708161441828) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335435) (lf 136348502523928) (lf 114362363281476) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8412580074508629049372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 7517061174) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 138001058676774) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 105557411676171) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 737334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 954873079682203720) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640521278) (lf 8191075019440519381000) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1237015) (lf 9329049706) (lf 1237015) (lf 1237015)) (node (lf 12819218590) (lf 15033172058) (lf 12819218590) (lf 12819218590)) (node (lf 12986944728738600452128) (lf 1008923971389489238) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260711) (lf 87970996813846) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 117653784674328) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 1026915280154820652) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 1130531058946473992) (lf 1908841) (lf 1908841)) (node (lf 3211615) (lf 8560145025396877279270) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 475147) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 954848888949997596) (lf 94569476931722) (lf 94569476931722)) (node (lf 647239) (lf 109958679560250) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 16845717546) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 963875882433953856) (lf 1302663) (lf 1302663)) (node (lf 12416606373) (lf 868410) (lf 12416606373) (lf 12416606373)) (node (lf 52232909840411) (lf 109958679838792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 12885426200) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197695649) (lf 917610) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 125351842578522) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 127553416003606) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 10469425180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 7114014774) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 1130493676490096662) (lf 136355080093924) (lf 136355080093924)) (node (lf 3285391) (lf 11409080362) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 737291) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 8486511165991677591580) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 7516930106) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 138001460543550) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 112157300195339) (lf 5436088337) (lf 5436088337)) (node (lf 33539064422427) (lf 117661166649416) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820701) (lf 8486529206778466173004) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 7010456379322219577356) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 94565516541976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161584323) (lf 94565516656684) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 125351842627684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 96767761055776) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 7527046286976412385308) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1117002666804314166) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 1130496975293464602) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 104465953243198) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 136348502523915) (lf 12751257662) (lf 548899)) (node (lf 1315106069256880132) (lf 954848888547131420) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939109294114897932) (lf 7114276918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 876647) (lf 16845635616) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 94561892663307) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 1026926275271098432) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1711431637323710524) (lf 16846143582) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1728659) (lf 7516930059) (lf 1728659) (lf 1728659)) (node (lf 35738356211759) (lf 125358553464916) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025162959) (lf 1026937270387376212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522845) (lf 936849886958714892) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 109958276907032) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 954857686519414828) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 1130491476527284232) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 104464611000356) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 13556596806) (lf 1597603)) (node (lf 126455515504774) (lf 7527172387765978988572) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707854109071898132620) (lf 954868679756480570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 1130514568285077542) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 105557411708939) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 868406) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 9150548940839411433544) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 91268592222216) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 85765799510040) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738221944865) (lf 16643981402) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025212065) (lf 9150611998930776129622) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 7010555464011580047382) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 136347495645208) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 1035922479812231212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1130493675819008012) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408225) (lf 8560199068592405823526) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1351813) (lf 12886040640) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 954848890426392604) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 112157702848570) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 1130511270421233712) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 105560230330379) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 112163071557696) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955624935450) (lf 8265096220299510841420) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3383707) (lf 111059801817096) (lf 3383707) (lf 3383707))) (node (node (lf 153933775577096) (lf 14362001432) (lf 153933775577096) (lf 153933775577096)) (node (lf 1153027620231119008) (lf 864785690750533676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 7517061210) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 6494019610548032061466) (lf 3473723) (lf 3473723))) (node (node (lf 123705863954589) (lf 112160655638556) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595131529) (lf 954868679756480566) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080077512) (lf 138001058545686) (lf 136355080077512) (lf 136355080077512)) (node (lf 3482023) (lf 127554758180906) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 15033524320) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322191048) (lf 1117015860944044090) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136356019618006) (lf 1130525565012131902) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 11879456909) (lf 116557561413716) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 126457259802696) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1035940071595622476) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7010501415318493364236) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 109955995058200) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 864785692495446060) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 1117019159479009382) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 104464342564896) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 774704904928591900) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 1026932871938015286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194605) (lf 1130511268944838682) (lf 7584194605) (lf 7584194605)) (node (lf 3416479) (lf 936856486981271620) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 94560952975371) (lf 114361960628286) (lf 1204357)) (node (lf 11611185285) (lf 1035913683047759900) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 1117015860944044086) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194609) (lf 1130500274499485732) (lf 7584194609) (lf 7584194609))) (node (node (lf 81000834017453136398098442) (lf 963864887317676076) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 11543642156) (lf 12819226795) (lf 12819226795)) (node (lf 1531287651155091538) (lf 7822338331533634011208) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2105581) (lf 6051162634893771505672) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 123154631311456) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 136353669906516) (lf 4228341815) (lf 4228341815)) (node (lf 123160269275294) (lf 1035944470044786772) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277089) (lf 107761535320076) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 112157702848536) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 1008900880974168108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427854647335) (lf 1130500272620437512) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424599) (lf 114360215797796) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 85771235967004) (lf 14898937926) (lf 2483101701)) (node (lf 58827831877675) (lf 7822338307344378200092) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1026926274868150330) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 1130531060959739942) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187979) (lf 9328869434) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 13422362682) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254360342678) (lf 9150593976835685220424) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227907) (lf 101164197134344) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 1008892084880637976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691389105) (lf 15033303136) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 1117010363385987158) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178801) (lf 12349259798) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627843104918) (lf 1035953265466703896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 109955995090998) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 1130507969470382092) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539297) (lf 7010555475006696325162) (lf 3539297) (lf 3539297)))) (node (node (node (lf 73735) (lf 13690830859) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 963856089278496796) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 116555346772026) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 16845766704) (lf 991351) (lf 991351))) (node (node (lf 1140957193) (lf 105562445316160) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161687) (lf 123158187999296) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321755) (lf 963882477960216652) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 127552476479496) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 868376) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 900814488306401324) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 9150612004428334268512) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 8560145018799807512602) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249731208) (lf 1026926274868150326) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7181459531) (lf 909809595953266710) (lf 7181459531) (lf 7181459531)) (node (lf 3252619) (lf 104465416306736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960357789828) (lf 15435874315) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693858444) (lf 1035913683316555804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322158224) (lf 126450951569466) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161204) (lf 1130525565414785092) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940553) (lf 116557293158484) (lf 14026940553) (lf 14026940553)) (node (lf 11584825526706189451290) (lf 116561923440716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832738461) (lf 8265105231896812109908) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020239958042) (lf 125351036928024) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55531042086981) (lf 864785693971841068) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 137998105485324) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 10737991712) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 864776894657511452) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1117004865827602486) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 16845586458) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 1507398) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 1044949475108126800) (lf 155653)) (node (lf 15235080355) (lf 1026906483658768412) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 116555749425206) (lf 44535388921925) (lf 44535388921925)) (node (lf 925803) (lf 1130500274231050272) (lf 925803) (lf 925803))) (node (node (lf 352267) (lf 1138794) (lf 352267) (lf 352267)) (node (lf 401455) (lf 11543199788) (lf 401455) (lf 401455)) (node (lf 6107619411) (lf 954868681635692608) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186360) (lf 138004279394374) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812127763) (lf 117657073172566) (lf 1812127763) (lf 1812127763)) (node (lf 4362575917) (lf 126457528238156) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034719) (lf 1008922871206723668) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 8191120057635816423436) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 963875879145439256) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289283) (lf 918828888023990316) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062975421309026468) (lf 138000521404464) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211601) (lf 7010528450110397169700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 125353654517784) (lf 13153910852) (lf 1335431)) (node (lf 10846928735012479320070) (lf 7822284264148849655836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301325) (lf 126450951569462) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 1130525563267301412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552966797) (lf 94567329038380) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 13690830902) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804037) (lf 9150503904843137646664) (lf 14832804037) (lf 14832804037)) (node (lf 974911) (lf 82472499068936) (lf 974911) (lf 974911))) (node (node (lf 1745053) (lf 125351842578443) (lf 1745053) (lf 1745053)) (node (lf 12886466718) (lf 14362165334) (lf 12886466718) (lf 12886466718)) (node (lf 53332689952801) (lf 117655261102166) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 122055186694156) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 116555346771992) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 1008900882047959084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108013067185963174) (lf 1130517864806744072) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490139) (lf 999900283486847014) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 1105974) (lf 127557308317776) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 918820093407363100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 918844280247222330) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 138000118366250) (lf 2056419) (lf 2056419))) (node (node (lf 1302667) (lf 7516667915) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 15033172026) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 1035937872572366920) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326211) (lf 882780298453483528) (lf 3326211) (lf 3326211))) (node (node (lf 117657878806662) (lf 11543085080) (lf 117657878806662) (lf 117657878806662)) (node (lf 141300197744801) (lf 15435907174) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005126304) (lf 123152819290202) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 126451354222616) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259986953) (lf 123151745237046) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1130525561656688652) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506533) (lf 104465013653546) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 85769423896604) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 123151745499194) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974903) (lf 2056376) (lf 974903) (lf 974903))) (node (node (lf 3288473609) (lf 112159514902604) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 136352327729216) (lf 16644571321) (lf 16644571321)) (node (lf 6510321741) (lf 1117004865827717196) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 6051225687487578062860) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 954857684640038936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 1026915279751823404) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 1117015860944175200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 6494001599448057430048) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079184) (lf 774704901707366428) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 50032947060803) (lf 109957203165238) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 1130491477735243802) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 114361021104176) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 117656804573195) (lf 107764890763326) (lf 286731)) (node (lf 1351717) (lf 1116978477548355612) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1117010363385823286) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584145487) (lf 137999447277600) (lf 7584145487) (lf 7584145487))) (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 116559775957036) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 8412724209487914467392) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 13959602256) (lf 893021) (lf 893021))) (node (node (lf 1237139) (lf 126453166162010) (lf 1237139) (lf 1237139)) (node (lf 35738356244535) (lf 117661971955796) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376054863) (lf 8412724220483030745172) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 8560081960708442816524) (lf 3391773) (lf 3391773))) (node (node (lf 14832345229) (lf 954873077803057176) (lf 14832345229) (lf 14832345229)) (node (lf 125907840344261) (lf 9150503889449974857772) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1130480481410842632) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 96768029491236) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 8560226106682844512324) (lf 1597579)) (node (lf 95668720124038) (lf 8486367050803601473564) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898132676) (lf 136347495825462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 1130507971215212582) (lf 958547) (lf 958547))) (node (node (lf 7527046286980775231620) (lf 112159514787894) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 15033172022) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 9150539933640156676168) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 6272631650169745866760) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238247673875) (lf 136348770959466) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581121) (lf 15435874394) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 1008923971792142422) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 8191075027137100775446) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 1008923970718318616) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 1026915280557473836) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243941) (lf 1130485979237498892) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277151) (lf 107763280150566) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155205) (lf 1138746) (lf 1155205) (lf 1155205)) (node (lf 95668988559498) (lf 8265096193911231774748) (lf 95668988559498) (lf 95668988559498)) (node (lf 778319) (lf 112156226453562) (lf 778319) (lf 778319)) (node (lf 1859763) (lf 1130525563669954602) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 105559156588555) (lf 1433735) (lf 1433735)) (node (lf 1515699) (lf 917562) (lf 1515699) (lf 1515699)) (node (lf 50033349713947) (lf 1117002666804592712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 936823494653034504) (lf 3482023) (lf 3482023))) (node (node (lf 153933775577110) (lf 13422362648) (lf 153933775577110) (lf 153933775577110)) (node (lf 141300197630113) (lf 16643981418) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 1117018059967332442) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7010483408616565243930) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 10469457948) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 136347495383094) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 1130494776001740822) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342703) (lf 111062083518506) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9739988966106397196292) (lf 1138778) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 1008892085552283676) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 1026943867054456890) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 112159515033676) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115755) (lf 13422510152) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 1026932872340865100) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 7453178237092054122508) (lf 3244303) (lf 3244303))) (node (node (lf 86871888846986) (lf 1116987273641295896) (lf 86871888846986) (lf 86871888846986)) (node (lf 15235326147) (lf 1116987273641410604) (lf 15235326147) (lf 15235326147)) (node (lf 107598678058756990325784612) (lf 1117018059967381604) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 8191147090228696973344) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 774704903854850076) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 954875276826345526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 1130500273828397082) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 12752191550) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105944) (lf 999903577189695550) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 963856087936090140) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 136347495645238) (lf 114912724082885) (lf 114912724082885)) (node (lf 876623) (lf 1130525562998865952) (lf 876623) (lf 876623))) (node (node (lf 80999653353768227677749252) (lf 864785690750451723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 125355869110316) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1035933474525855808) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 16846225512) (lf 2105595) (lf 2105595))) (node (node (lf 10403111059) (lf 9329049690) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211743) (lf 126458065109076) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162911) (lf 1026937270790029396) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178785) (lf 12349177868) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 1117002666804314136) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 9150539918246993887276) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 1130493675550572552) (lf 7986798663) (lf 7986798663)) (node (lf 3490133) (lf 8191210142822503530532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657298439) (lf 1044946171204288582) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 900805693421453340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 963875879145439290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 1130517866820010022) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 109960491499578) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 917558) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830145746) (lf 1008916274136957000) (lf 135254830145746) (lf 135254830145746)) (node (lf 3187075) (lf 96766150443016) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 864776894657298456) (lf 47832446984211) (lf 47832446984211)) (node (lf 1441187619047702576) (lf 125359358771296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490641) (lf 1035945569153761366) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 96767089967126) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 1026943867054456856) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 94565517049900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1130494775330652172) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440993) (lf 114360350015526) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1613957) (lf 13422878792) (lf 1613957) (lf 1613957)) (node (lf 59926672416811) (lf 9150539909450900865052) (lf 59926672416811) (lf 59926672416811)) (node (lf 122059751022794) (lf 963886874261880890) (lf 122059751022794) (lf 122059751022794)) (node (lf 958565) (lf 138000521019440) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 105562445267008) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 116561118134336) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765561280206010400794) (lf 954875278302806092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178761) (lf 114358336749576) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 15033171992) (lf 1269787) (lf 1269787)) (node (lf 1153027620231053472) (lf 1026915279751790636) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504023779) (lf 136347495825498) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 93468823470106) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454623) (lf 116558702215196) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 963875879145439286) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742795) (lf 1130507970141470742) (lf 7315742795) (lf 7315742795)) (node (lf 3359091) (lf 855785096081817648) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79174032212100) (lf 15301927012) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 1026906484061798428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8265082710607389065360) (lf 125351439925306) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 1130531062570352702) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 1008922874092453972) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051498) (lf 13422641224) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101304989) (lf 1035940071998275660) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 90169349013516) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 126450682740760) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 8412580083304722071596) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425509) (lf 1117019159479058534) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 8191210140623480274976) (lf 3293511) (lf 3293511))) (node (node (lf 3422904355) (lf 774704905331245084) (lf 3422904355) (lf 3422904355)) (node (lf 113813212455107) (lf 1035940071326974006) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 137999044624410) (lf 7315693645) (lf 7315693645)) (node (lf 3441021) (lf 13154844740) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 3892510731) (lf 122058542137406) (lf 1335429)) (node (lf 15369347237) (lf 85769020981276) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 1035953265466703926) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161873) (lf 1130507971080994852) (lf 7584161873) (lf 7584161873))) (node (node (lf 95118293082253) (lf 94564040146951) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 136350985551916) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650685304900) (lf 7896125307828606435400) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105565) (lf 6272523563778688778248) (lf 2105565) (lf 2105565))) (node (node (lf 1286291) (lf 123152819290123) (lf 1286291) (lf 1286291)) (node (lf 4228341791) (lf 14362034262) (lf 4228341791) (lf 4228341791)) (node (lf 1008928926440472734) (lf 116555749605460) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178789) (lf 909804095509413900) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 1117004865827602456) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 1035922479141044268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608643239) (lf 138001058430984) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 122056797306916) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 85771236016156) (lf 15570108486) (lf 4630585349)) (node (lf 58827831861283) (lf 7896125283639350624284) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 1035933474257109050) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 1130500274902138922) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 126452897726522) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 13690830906) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830145686) (lf 8486529204579442917448) (lf 135254830145686) (lf 135254830145686)) (node (lf 3252619) (lf 936849886690279432) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 1026906483658555416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691389089) (lf 126459138850916) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345375905) (lf 1117010363386036310) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 999900282413105174) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 125351439925272) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 112155286782006) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 1130511268005314572) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 96768432144426) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 13691347020) (lf 188423) (lf 188423)) (node (lf 59926672416805) (lf 963856089681149980) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418185) (lf 116555749425210) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 1130525564072607792) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 918844284475113544) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 125357211287616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 9150548943038434689100) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 917528) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 954857684640153644) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1035951066711900256) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 122056126218266) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (node (lf 127556839309448) (lf 1035933474257109046) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181459499) (lf 1130514567211335702) (lf 7181459499) (lf 7181459499)) (node (lf 3375481) (lf 8191210149419573297200) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109960827576454) (lf 15436177510) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 1035913683719208988) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 126451354222650) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956299961) (lf 138002265882694) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879587985) (lf 116557561593940) (lf 11879587985) (lf 11879587985)) (node (lf 11584834533905444192282) (lf 117661435084876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7453232280287582666764) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 7114014744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497435301) (lf 137998776573974) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 114359947362336) (lf 3260747) (lf 3260747))) (node (node (lf 12013838499) (lf 900805692213346332) (lf 12013838499) (lf 12013838499)) (node (lf 113263389532298) (lf 1008922871206674486) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676909) (lf 1130525562596212762) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 127555697705030) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 14899675230) (lf 286725)) (node (lf 12013887651) (lf 1035913683047727132) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162635) (lf 1117009263874179126) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584178255) (lf 138001058627616) (lf 7584178255) (lf 7584178255))) (node (node (lf 614411) (lf 1106032) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 105564659515436) (lf 3154468903) (lf 3154468903)) (node (lf 102157552558725185994768402) (lf 1008911876090445888) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140754200477880) (lf 1130517869235929162) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422740499) (lf 117656804786262) (lf 3422740499) (lf 3422740499)) (node (lf 4362575901) (lf 13691076684) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 116555346821204) (lf 6510338135) (lf 6510338135)) (node (lf 3244315) (lf 8560054939110678544396) (lf 3244315) (lf 3244315))) (node (node (lf 10537361549) (lf 1026926274868150296) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311491) (lf 8412634126500250615852) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070777794724) (lf 138001460928574) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244369) (lf 93469494558756) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 126452897726488) (lf 1044942872669372484) (lf 1597575)) (node (lf 10847144907794593103878) (lf 7896071240443822080028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 126451354222646) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 1130496976098770982) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672337) (lf 14227767350) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960574963908) (lf 8265096218100487585864) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986733119) (lf 84671522357256) (lf 7986733119) (lf 7986733119))) (node (node (lf 1745029) (lf 9060614250) (lf 1745029) (lf 1745029)) (node (lf 105565935485086) (lf 14362214486) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348688) (lf 1117010363385856086) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 127552744914956) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 116555749425176) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 9150593961442522431532) (lf 56629748359235) (lf 56629748359235)) (node (lf 135255501365414) (lf 16845438984) (lf 135255501365414) (lf 135255501365414)) (node (lf 3539291) (lf 855775193363628070) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122437) (lf 442379) (lf 127558247841886) (lf 1122437)) (node (lf 783720904639398026) (lf 9150503880653881835548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 647243) (lf 1035937872303685690) (lf 647243) (lf 647243)) (node (lf 2056403) (lf 1130514568553513002) (lf 2056403) (lf 2056403))) (node (node (lf 1433739) (lf 136348770959418) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 15301640250) (lf 1466531) (lf 1466531)) (node (lf 51133398212635) (lf 1035937872975020104) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935))) (node (node (lf 117658348609670) (lf 442392) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115288670369) (lf 15435956326) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564843680) (lf 1117015860944044122) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408183) (lf 114359276273686) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293657) (lf 7517061144) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 125351036928054) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1130488178931875862) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391851) (lf 8191210146121038413866) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 14362435670) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1116978477548650524) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 126450683035706) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 138003608961118) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 1008918476045942860) (lf 5435957257) (lf 5435957257)) (node (lf 34638710399019) (lf 112163608428616) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 1008918473831350348) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 6272586616372495335436) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 1026915279751708696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 1035922479140782124) (lf 6644392003) (lf 6644392003)) (node (lf 59930162274341) (lf 1035953266137808996) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 8191120068630932701216) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453062800) (lf 7084324429206577840156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 1026930672914726966) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 1130493676758532122) (lf 7584194667) (lf 7584194667)) (node (lf 3506553) (lf 122057602613296) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 123154362793995) (lf 8191237178713918963774) (lf 286739)) (node (lf 1315075282931302404) (lf 864776894657544220) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 51132727140365) (lf 125351037190198) (lf 51132727140365) (lf 51132727140365)) (node (lf 925775) (lf 1130514567882424352) (lf 925775) (lf 925775))) (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 385063) (lf 117659287601196) (lf 385063) (lf 385063)) (node (lf 14430134467) (lf 8486511185782886891584) (lf 14430134467) (lf 14430134467)) (node (lf 892989) (lf 16846028880) (lf 892989) (lf 892989))) (node (node (lf 1269907) (lf 7114276875) (lf 1269907) (lf 1269907)) (node (lf 35738356244527) (lf 14227816532) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376054815) (lf 1008922871877861460) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 882806691430170636) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 963880277192015896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 7896161321232462676012) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 1130485978969063432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 8560081973902582349860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 122058944790596) (lf 1335443)) (node (lf 1035923583015338118) (lf 864776897476165660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 900825483422728250) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 1130511269750145062) (lf 958515) (lf 958515))) (node (node (lf 253969) (lf 9329000502) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 15301640246) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248672278) (lf 963880277460566088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018049) (lf 90169080578056) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 136348502524016) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356260913) (lf 868442) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401323032608) (lf 9150593984532266614870) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 90170020102166) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 123151745499160) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 9150611975841031946284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1130488178260787212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 909818389160575014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1035940071326974010) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 855780694075883568) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 105562445135936) (lf 1695879) (lf 1695879)) (node (lf 1466533) (lf 16643981370) (lf 1466533) (lf 1466533)) (node (lf 12765570287955625001034) (lf 1117002666804641864) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 9127378952) (lf 3514795) (lf 3514795))) (node (node (lf 153933305790472) (lf 13690830872) (lf 153933305790472) (lf 153933305790472)) (node (lf 869299194036617376) (lf 16643981424) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181475939) (lf 126450951569498) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 6272631660065350516762) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919787536) (lf 105563585773596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035269) (lf 900825483422728246) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1130496975025029142) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441009) (lf 114360618450986) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760533807327459983364) (lf 15033171975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 1008892085954936860) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 123152416636986) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 1130517868430622782) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 112159246647372) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115739) (lf 123158724870216) (lf 34638576115739) (lf 34638576115739)) (node (lf 105180088500219139439820828) (lf 1026932872743518284) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260687) (lf 84671790792716) (lf 3260687) (lf 3260687))) (node (node (lf 85772310036618) (lf 3892756504) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161633475) (lf 7822284272944942678060) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304034852) (lf 1117018059967430756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 8560081971703559094304) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 112156226453558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194661) (lf 138001058578458) (lf 7584194661) (lf 7584194661)) (node (lf 3375485) (lf 999903583229689918) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 196619) (lf 1044939574134489150) (lf 1106053)) (node (lf 125905692565667) (lf 85767947239452) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 1026943867054456886) (lf 130306155323595) (lf 130306155323595)) (node (lf 876591) (lf 1130494776941264932) (lf 876591) (lf 876591))) (node (node (lf 81000833945388945089052676) (lf 864785695783780396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 1035933474928508992) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056429) (lf 5534653800828964536328) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 136348770959450) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 14227947604) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340878) (lf 9150611997831264501844) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211553) (lf 7453340366678639755276) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 1008918473160097816) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 963864885371519020) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 1130494775062216712) (lf 7986798631) (lf 7986798631)) (node (lf 3539285) (lf 107763145932836) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 900805696709787676) (lf 13959299142) (lf 1089541)) (node (lf 1400875) (lf 900805694495195164) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 105559156588602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 16845684774) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 112159514787898) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 16643981366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060220809366) (lf 109958277054536) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195139) (lf 855785093397463048) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 900805692213133336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702560) (lf 126458870415456) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123710025113761) (lf 9150621006130030886998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 8560081966206000955414) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 1035951066443415576) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 1116987273641803820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 1130496974353940492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 122056931524646) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 13422911560) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 963856088204754972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 116554273030202) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 1130514568956166192) (lf 958549) (lf 958549))) (node (node (lf 7600842271574581133446) (lf 105562176880704) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307680279) (lf 117660629778496) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287405265141786) (lf 954875278705459276) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 8560226073697495678984) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 15301640216) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027619828400288) (lf 1116987273641377836) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789635) (lf 1026943867457142880) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 12349292570) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893777) (lf 10469720092) (lf 106113677893777) (lf 106113677893777)) (node (lf 127557309112516) (lf 105559156588598) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742763) (lf 1130511268676403222) (lf 7315742763) (lf 7315742763)) (node (lf 3391859) (lf 12349472816) (lf 3391859) (lf 3391859)))) (node (node (node (lf 900799099506311300) (lf 15301959780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 1026906484464451612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 941365585509941392) (lf 125351842578490) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 138001863196740) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715081) (lf 1026937272601968724) (lf 10805715081) (lf 10805715081)) (node (lf 11584834534455804051482) (lf 13422690376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 112157703094348) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 8560027917512914272268) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477275) (lf 105557411708952) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505183301) (lf 8486367059599694495788) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 136347495825514) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 107762877497376) (lf 3342663) (lf 3342663))) (node (node (lf 6644129827) (lf 9150359765465805717532) (lf 6644129827) (lf 6644129827)) (node (lf 113263389532354) (lf 112157300195382) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693613) (lf 1130514567479771162) (lf 7315693613) (lf 7315693613)) (node (lf 3473789) (lf 1044942878038360132) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 105562176487448) (lf 127556100358206) (lf 1597573)) (node (lf 15369281669) (lf 85769423634460) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301381) (lf 125351439925302) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161841) (lf 1130511269615927332) (lf 7584161841) (lf 7584161841))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780697969082534) (lf 475190) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1531287651155091524) (lf 918844281186779208) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1941725) (lf 630578719320277000) (lf 1941725) (lf 1941725))) (node (node (lf 14295474323) (lf 123154631360608) (lf 14295474323) (lf 14295474323)) (node (lf 96111964126363120197550110) (lf 123159664394326) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122609909481630) (lf 1117009263874359380) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195173) (lf 9395814412) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 1008922871206674456) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 94565114265644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 1130507969201946632) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 127554355527716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 122059347443786) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 918820091930968092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 105560230330426) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 138001058709546) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 7114014727) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 14227767354) (lf 105564995960976) (lf 105564995960976)) (node (lf 1108007568553951382) (lf 1026930673317609544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 12349145096) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 1035913683047514136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197744825) (lf 15301689444) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 1026943867054456922) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244337) (lf 104463671476246) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 125351842578456) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 116553870164022) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 137998105100300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391845) (lf 8560081977201117233194) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 9150548916650155622428) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 1117009263874179130) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 16845832262) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 109960491647048) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 126456722931776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 1008918473160212556) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 828744804203675660) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 16643981336) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570601027) (lf 963864884029112364) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 1035951067114553440) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 127553684439066) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745649808) (lf 10469851164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127557309112456) (lf 105560230330422) (lf 127557309112456) (lf 127557309112456)) (node (lf 7181262891) (lf 1130517865746268182) (lf 7181262891) (lf 7181262891)) (node (lf 3408249) (lf 107763951239216) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960827576452) (lf 868359) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 85769424027676) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7517061178) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 138002668585030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027071633) (lf 117656804606038) (lf 14027071633) (lf 14027071633)) (node (lf 4362575931) (lf 13690945612) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034775) (lf 963886875604074580) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 7010528436916257636364) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020038606860) (lf 7516667928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342723) (lf 900814489514475564) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062977070778040516) (lf 137999447662624) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375437) (lf 122056528871456) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 918820090991263772) (lf 15235063971) (lf 15235063971)) (node (lf 112163810721930) (lf 1026937269984591926) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 1130493677161185312) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 936859785516154954) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 94567060045835) (lf 15570763880) (lf 548869)) (node (lf 15235113123) (lf 85769020948508) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1026938369496236086) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584178223) (lf 1130507970812559392) (lf 7584178223) (lf 7584178223))) (node (node (lf 1155211) (lf 1138800) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 109962706092076) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 105560230543424) (lf 14430150867) (lf 14430150867)) (node (lf 136905708339384) (lf 16845979722) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5570224147) (lf 1117010364392734806) (lf 5570224147) (lf 5570224147)) (node (lf 4094009373) (lf 13691125836) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 116555749474388) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 7010555458514021908492) (lf 3277083) (lf 3277083))) (node (node (lf 10805813389) (lf 1035933474257109016) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182403) (lf 918828889097732140) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 138002668888144) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8560054952304818077732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 9060614168) (lf 111063828348996) (lf 1204363)) (node (lf 10847144912193109417990) (lf 864776896402423836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121509793800333) (lf 1117019159478976566) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 1130500274633703462) (lf 974965) (lf 974965))) (node (node (lf 7526974222789667537028) (lf 3892756491) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446929) (lf 14362001462) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 954873079279550536) (lf 1761367) (lf 1761367)) (node (lf 778303) (lf 87970057289736) (lf 778303) (lf 778303))) (node (node (lf 116558702723204) (lf 7517061131) (lf 116558702723204) (lf 116558702723204)) (node (lf 105565935485086) (lf 136353804124246) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348640) (lf 8412724221582542372950) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 6493974572352735019030) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 1117009263874179096) (lf 10805829783) (lf 10805829783)) (node (lf 56630151028807) (lf 8486529189186280128556) (lf 56630151028807) (lf 56630151028807)) (node (lf 135255434215590) (lf 1130525561388253192) (lf 135255434215590) (lf 135255434215590)) (node (lf 3178845) (lf 104464745218086) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074084997) (lf 1138742) (lf 11074084997) (lf 11074084997)) (node (lf 95669055742090) (lf 7896161312436369653788) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 109958276907066) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1130517867088445482) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 954868683447631936) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 15435874362) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 9150620998433449492552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3416479) (lf 107761266884616) (lf 3416479) (lf 3416479))) (node (node (lf 963857191810515078) (lf 475160) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197695665) (lf 136354877866086) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430625952) (lf 125351439925338) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3424567) (lf 122055857782806) (lf 3424567) (lf 3424567))) (node (node (lf 87045020344130017658339344) (lf 94568469331996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120437257) (lf 126450682773558) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1130491477466808342) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 107763548586026) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 1106010) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 8412724189696705167388) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 7114276922) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 1130511271360757822) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1026932874287022156) (lf 3288604689) (lf 3288604689)) (node (lf 34638710399003) (lf 116561655005256) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 9150593979034708475980) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 6493947545257412608012) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 94565113888792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 94565114003500) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 792721500045443104) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 7379472334386467536924) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 109958679560246) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 1130494776270176282) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 127555160834096) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 9060614155) (lf 936853181466984510) (lf 548883)) (node (lf 10773348923200854310916) (lf 918820090991296540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947084) (lf 126450683035702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925743) (lf 1130517866417356832) (lf 925743) (lf 925743))) (node (node (lf 1155085) (lf 94561624227851) (lf 1155085) (lf 1155085)) (node (lf 516143) (lf 11543461932) (lf 516143) (lf 516143)) (node (lf 14430134419) (lf 1008911877164236864) (lf 14430134419) (lf 14430134419)) (node (lf 761917) (lf 1130525566220091472) (lf 761917) (lf 761917))) (node (node (lf 1466515) (lf 9329000538) (lf 1466515) (lf 1466515)) (node (lf 4362592315) (lf 123159530176596) (lf 4362592315) (lf 4362592315)) (node (lf 105784551419033653416149022) (lf 1008922872280514644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 909828289194442764) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 1008916274136809496) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 954857686116761644) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024039) (lf 1130488177992351752) (lf 6913024039) (lf 6913024039)) (node (lf 3424597) (lf 12349374500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 127556503011396) (lf 1597587)) (node (lf 126455045701766) (lf 864776897878818844) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707800064226900869260) (lf 918839882200645690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 137999849930790) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 7516635147) (lf 385041) (lf 385041)) (node (lf 11216124835161333678096) (lf 15435874358) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104419007622332438) (lf 8265105225299742343240) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248821441) (lf 6272640657369000624136) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830836387863) (lf 10469212184) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356162593) (lf 917594) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 1026938370301657174) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 91269531746326) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 7114276888) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1035922479409578028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130491476795719692) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 11140644902) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 112157300195386) (lf 14966989007) (lf 14966989007)) (node (lf 1126035161941164210) (lf 1130507971886301232) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433759) (lf 1008911876090232843) (lf 1433759) (lf 1433759)) (node (lf 1515685) (lf 109964048269376) (lf 1515685) (lf 1515685)) (node (lf 12765570287955625000986) (lf 954875277229064268) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3547567) (lf 1044909887320539144) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685128) (lf 14227767320) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1153027620231119024) (lf 94561892745260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806307) (lf 126451354222682) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 6493992588950267789338) (lf 3440955) (lf 3440955))) (node (node (lf 106113677910173) (lf 109961632350236) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455598217) (lf 918839882200645686) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080093896) (lf 1130500273559961622) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457393) (lf 122057199960106) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 15033491552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 9150593952646429409308) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 123152819290170) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 16845881406) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 1117004867103031372) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 9150611993433217990732) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 8191048000041778364428) (lf 3293455) (lf 3293455))) (node (node (lf 86871821664394) (lf 105557411676184) (lf 86871821664394) (lf 86871821664394)) (node (lf 1017928978064244931) (lf 7896071249239915102252) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307766132963) (lf 126451354255462) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227975) (lf 12349341728) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 8486276978811053899804) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385855918090) (lf 1008918473160097846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194637) (lf 1130507970409906202) (lf 7584194637) (lf 7584194637)) (node (lf 3391869) (lf 909834889216999492) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 94567060045848) (lf 8560199081786545356862) (lf 1138821)) (node (lf 15369281699) (lf 1026906483658801180) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 123152819290166) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521123394619293742) (lf 1130496975964553252) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 81000834017446539126980612) (lf 900814492802809900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 11543593004) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 105560633327680) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056413) (lf 5903588682303826657288) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 123152416636939) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 14227996756) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269340830) (lf 1035944469642133588) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244321) (lf 104463000387596) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 1035940071326973976) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 9150548925446248644652) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 1130496974085505032) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 11006427172) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 918820095219302428) (lf 1044949469739221062) (lf 872488965)) (node (lf 58827026571307) (lf 900805694897848348) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 1008911876090232890) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 116557561364538) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 12885426234) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 109958679707720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 882806691161735176) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 963856087935844376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187618913386528) (lf 15033253984) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 141302345490593) (lf 117655261233238) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457325) (lf 855785094336987158) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 123152819290136) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 105557411708982) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 1130500272888872972) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 13691314252) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 8265105201110486532124) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 1008922871206674490) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 1130517867491098672) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 105560632983563) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 12885639232) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 9150539935839179931724) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 122054918258696) (lf 3227913) (lf 3227913))) (node (node (lf 50029859676187) (lf 15435874328) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 864785690750566444) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1026943867859796064) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7453340374375221149722) (lf 3244351) (lf 3244351))) (node (node (lf 123705863938193) (lf 123155772080156) (lf 123705863938193) (lf 123705863938193)) (node (lf 114362699776136) (lf 1008911876090232886) (lf 114362699776136) (lf 114362699776136)) (node (lf 59930564976683) (lf 137998776188950) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506547) (lf 7453340386469849055280) (lf 3506547) (lf 3506547)))) (node (node (node (lf 900799099506311300) (lf 15436144742) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 9150611967044938924060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322190992) (lf 1117018059967332410) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583272) (lf 16845930564) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456905) (lf 1035944471856726100) (lf 11879456905) (lf 11879456905)) (node (lf 11584834534455803985946) (lf 136352864600136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832803997) (lf 1117004865827848268) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 6272640659568023879692) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521691) (lf 123151745237016) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042054213) (lf 864785693569187884) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 137997837049864) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 8191237162221244547104) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 85765799723036) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 112157702848566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1130517866014703642) (lf 7315497005) (lf 7315497005)) (node (lf 3506557) (lf 114361557975110) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 117656804573208) (lf 8560289153779092930622) (lf 1138823)) (node (lf 1026915284114751620) (lf 1116978477548388380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 125351842578486) (lf 130306155323589) (lf 130306155323589)) (node (lf 7583965233) (lf 137999715713060) (lf 7583965233) (lf 7583965233))) (node (node (lf 95118293049477) (lf 1035922481624170540) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 12885426230) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 918844282260521032) (lf 14832804051) (lf 14832804051)) (node (lf 140754267504860) (lf 7453115184498247565320) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1745043) (lf 125351842578439) (lf 1745043) (lf 1745043)) (node (lf 105565935485086) (lf 125358687682646) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 1026938369496268886) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 111060070252556) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 1026937269984591896) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 94565516918828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135255501365474) (lf 137997836664840) (lf 135255501365474) (lf 135255501365474)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 127556905664586) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8265060165114212745244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 663631) (lf 105560632983610) (lf 663631) (lf 663631)) (node (lf 2023635) (lf 1130507971483648042) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 7114014731) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 14362001466) (lf 105564995944592) (lf 105564995944592)) (node (lf 52233044189259) (lf 1026930673720262728) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293443) (lf 1044936277747367944) (lf 3293443) (lf 3293443))) (node (node (lf 86871553228934) (lf 85769020735512) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 15301738596) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 1035951066443415642) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260721) (lf 107762206408726) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777241) (lf 1117018059967332376) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 117653516009526) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 1130514566540247052) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424613) (lf 12349423658) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 14227767307) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1008892084881145884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 1026938369496236090) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 138002266783818) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 109960491778120) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 12885770304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 1035940071327088716) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 82472767504396) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 94561892663320) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 94564040261676) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 123152819372128) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 90170691190816) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837821505680) (lf 10469900316) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044949476249731208) (lf 1116998268757737526) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 58830516477995) (lf 16845553686) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424633) (lf 11811733552) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 1106026) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1116978477548830748) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 918839884616663104) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 2056262) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 1008923973335646294) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 123158993305676) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 963886876006727764) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 7453250294686092181516) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020239958028) (lf 136347495383064) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111478853827) (lf 900814490588217388) (lf 117111478853827) (lf 117111478853827)) (node (lf 1062977070778040484) (lf 137999716098084) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391821) (lf 127554087092256) (lf 3391821) (lf 3391821))) (node (node (lf 11476983971) (lf 954848888547098652) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 1035944469373550646) (lf 113263322349706) (lf 113263322349706)) (node (lf 130307430383788) (lf 1130494776672829472) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408255) (lf 13557497930) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p30295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x353c63d823905561ce435986e70e4602dc8b8815f1bcd45d67198e7d22e2112439586c10ee60ebc1d9835f094e3a14228851ca2e7079c12551059c264414732517183da08928b7ce5322db165c1af83b4a223021c888516b86be12ac1da51698b2e0eba8b3d12f1c0545962248e52a2b717741af84c907e11ade37a81368013002435b915aa2c706a41945161969208e4565515f80d6000c09b42ad855a02da8a6d14d087e368a8aec093227b0aa489dc6df0fd61cea88cc04500e51ade89491070536019434b911906420ca4115832b018603440c781b7035e00c40f381f7031a0ffc89d86b71c0637ac6db8e191c76396c72a8173099209544f546b780b6457489e86b7049e09446d8513d80b644f28aec697031a36d470b8de91c023914725825902e613244f5513b8366030c883913b1b99002614d80650f9e00228adc693229e06a41aa8320a2b3454405b51578fb21bd264acc970c2232528aacadf0c062b828a9c60312b5454637a87d90dd5453e14d8328a29b0a0c8a28da3016e187c156c6ef055a1b043a0514b800e0eba8a4c5dd1659451e04080831bd1451607580e31b45450e043818721f500260049140a1fb016c01c80e1029201ac05b90fd0da5450614d913f80ca08aa35bc289010611142ee8b9d047e1cbc35b86e9016e039c6f184c91c2544ee0169117006203440db81b307fe373c6e48dc51bb6378412785dd09922e7270ece1d1b260ef470f489b8472184456346c7952e184454a4009805a445c018801b0d2a0a6c043913b04e60884184832121ea0ca419580a9014a03440c781b7036606a4200817107fe00246e78dcd1b8e37846e48dc51bb60a0c04180e708961324127889b2201002634a827300b6002489e85dd0d8e2ac289ec289010639547108e0d1d12093c073844b22011b1e2ee8a9715922cb417f82c30cc60b6c3a286c70e9a0bd42648e23049e396a004ce011c7637a47258e4501ce0a0c040810308961324004513b83fe092a89cc587076944de19581c6a26b0ce4190513384fe0174880913186560c82897c183223544b63f48722a2571fac38151298d2a09d413c808b05324492893c279224b07e412551238fd21daa3bdc43b00be067405b86e70dd61acc35d87810ede118427e83ac8d7b1fac374400982ca1c0c38386b70d7a1ba43bd80b700120faa890c1a9052a0cfc192511f8e26072288ec0b721fa1c4a88dc08902d544660d4833b0649445e0d78322a22b042c09f5113826e01ac37987e90da5441e0459106a223105c1fd50a3811a428a887c6c10e55443617e8690a217010c03947c58fe21f12884c72b016e1b0437751078532091a882c33b0641044e0448112a20707b41114113822605ba880c2a921ff02dc39c90fd8fd21b9a87dc04b014943e606480cb065143de54c85b1152943d605e90f3817e0ca2878c06505361f3e0fb822a80f3018403c46cb8d961f3a877c6950c86011c0248582864702240b743218646033c19050ed88be16f4862474987121b3e27a84a484071b3c3a442018402080c327409d89f20272875c5c30d0119e624c87930cf21b3636687e4a1d313940df85268eb71d6c19a417982ba05e2368c7db0da21fec32c86a88e8f1d1c3a550d78d2214a486b87eea1cf18c435450e58f6a1b343b18334a1c71d6c36887fb21c3198c35450df866a0b7486ec75b0e871ff43a150db8a4a43663c690d78fe21ec286ac6510cf1434e09882dca1a31c343c7c7e10f1d1bf636686fca19f1e8c3db87528f3b1ff43ce47478ffa1f6a364c6c90e8e0b72866c78b0f2f1ff43cb41d5805a00bc2ae409d83aa02740c650cb8cd2432609884aca18f1aac34050c58cea430e292847b8fbe1f843d9447188e2030423d50c18afa1a7425250bf8cc60c5416d50bd8caa11fc24b50bb803200bc1cd50b99e3209647ee50b78532091285ac06101ee01ca859c69b09de07840ef81a9069d42c676983bf1d9942be3558688a15b02f40608518a157030406881dea153031c0668032a14f194c2b690a58d221efc3f087f283f707ec0fe864ea14711441ff50a18cda1452248c1110921427e2788430a13b1ab434446878cd61a1a84dc0f52133018403950978216049a0f2c4f1086907860f280bd03c142562fe869ea12714d42278478a12317442e5866b0d0a1a4c327508f81f60d1415e508d8ed6422e3f48780897712ec31f84b4a1131a4c34b85468a7314ec29c869ea10f14cc297869ea10b113c23c80bd0a3114c66d084c91b4d145e0d581dd03be1abc298869e87ef02341b383f68a2b145c0688514a10706ac29a9081889e14621e7c06101f20f3c03a43f7882611341fb507f891a123c326907b05a141f634883330fde1fc43ae507b843a085c01950798bfa191483bc4f90d3d41d626686910f3a41ce3fe87eca0e3194433b856920df1f743dec7f10f79097e26e85f704be1a4439b87d10fe941b6322906b8bfa41a6278869ea0cf1364267506588d211bc06a50638fb641863fe87faa0bf194432e8678a0bb192482dc63f0b3d416632890578cbe19e282ad05505fa0c1450e5055945e0c0461f5053860a0c1c5bc5051945e0c0c4f9448b8912122c01946078c0e413e2f58b488c0f086c54c46058c0a181c05b504d8be20a8c312504b85860c2c17e82f2a093136427e90478906133233ac6510ce9) (ReplayFast.packedGroup 6 0xd5c1b384ab1c3a0eb2912d225245144e606880cf0192030c73583ff1cd200c41ab84ab227208ca914d20d0f3e06940d7818f01a2033c06480c300b208ac016803102da0ffc0b88e0d1cd63914070814901060a1c05b86e70fd21c4c18a81c6a44b48343cf8153013206940d7818f010a177471f8e01051e1f3c87e8e168f9f033c06487cea4430ef41d7519d8b0e08b28b9c52308cd440e06780c32206088c8b98dcc816302c43cf515f81c246747015113819e030c881822322e6380237cc0590df21eb43958223001a001488940b1816206940d8818f019e030c02c9221051648a49128e1302921be43d6872b2206088c8b98e4a8df3016436d86f922bd48a60d280e101b2489e8ea8daea44b1a9c910c0b1035e06940d8818f018601648eb8e071ce203840a4806b0da61b5c3f487d90de61c5c09b813b020214149104bc1861e2f02911c7190dee063c0618059029204dc09d810109fa48860b681710391486e0c780c300b2052409b81c70202486a058c0b10f3d487e05e80cf0579487618c88b08f3f044c0d7879f1ba548661328daa8dab111c6eb40b1834a06bc06780c300b20b5c8eb8e0701c2052403586d30daa1fa43f586e70dbe4864058827f050a393c71f91d904ca092c1268db9005a024c90dc17102d948660d781a51c0e03840d88e71031e0344061805923aa04346dc816d00fe05c405b8443087a111c8df8e6aa42f393c16b8dcea26f063c05e80cf0d2a09dc6fe91370569476e14a91daa24b2f7461e46bd802602dc35e86b49c33386471d808b2249098e0fc82628eeb1d643ba4265810e09941235189a31202da90ac7eb24271ba405b521181c203646ff912f1b65483e71d82ef1c9d48360458296a41703c415a42638116098c1245209a366071a903c2ef02c5481602c80d9012601b48d886e0a407040c09b520189b2120c27e84cea3ff01943ad4e119c2202da3a5c6510e9547f614982b5017a47ee0868322a3f30bf41878332a3ef0a4412551f588423a3a8f9c7ff0e9b1fc43a6515780b203840c981c7026e455c38b47338f921cca8dbc061236d0cc60308330a3e31eb4372426b81e209ac15a5191810e03c41359190a3df44846f547358fbe1d7a14bc1ff052e092a35fc73500261eb435f479f82261e7a88ec293045519de33b910d8d221f743f887eea1cf44740e54e118f921bb26efcddf1c2205246d24ded817a032488c479f83621e6e3538de08cf3194424084db0cf11b3636687928eb70a4c3e7474b8cb219da0b5c7f10f3d02665648099037605ac56f830f05fa2ac48e9874b0ffa1d6a0b5c0990f3605ac6f7833b1bd905ae3cd809903762cb444181a502d6076459b850109b2149c28087b10f6a1fc43db879f1006439c833479b8f362b223efc7e10fbd21f637780b68f4b44848944099959202643cdc31915611e363cd87b71005026604c91cb1bf113563f8878c813337bc70381131ba6026443f895902923674198c0f7223102667038def0d260d4c7278adf013209348ec8e3f04a247546dc40999c9e0cc40738def0226374c0c98695152e02648ea827481332b2411a82f70eaa1d9c40287a50e961ff43f68b2d0132112c22286a90c62135204cc283152e36145648b2d110221f405b90ff0dce18643f4910d0dba137c26e89dd160a02640518db8a3db0ffc73551e3849638fa5eec32b17ba478a8f5c61f18f947a65b3830f16ed479e5ee8c3ca3cb1a9c6fd4bdd86320c3c5ee51e3862a2f228f0c1d906a5477e33085050d5147768d08e6aa3b302248ec51db835e0ca28ecc249048e00b40678322a25f069489741ada2860d52089c1ad0225475604491d4a3af022401b8db923ab04340c2816ca3a70b0c18c82f4a28703bc8a151d19bd217746fa45318a62363a284c15f0a1237ea8e7c27d04fe38928e6c4471c5d471e8e3829f2351472e0869116a1f702f406190faa393063c7008191032637a40898dcca38f0884321863b0b4e1b1a8dcc0b70d7a1cba8ccd1b9233236d28e2c4b90a39470e224843f086e47068d0914a8d7746846eb8037029201aa359c05d050602dc37586bb0e4e1b9c3598739238144ce0458299048e093489951c1a2e21824190832b055d46fe1fd91a1080200dc04a51bd83da165c11451bb8fb21c9a8dcc25904a2385a8dbc0f5223146d60d99114a3671c5c8d8c7d90dad44560319114a35f177471851ad81da01ca8d5c4491c5d46a60048e34827b016c05b91510279469e07580b6a34b1ff43a54e838b16165c74151a381a20ca28d0c08d07f636f420b8e7ca33f16246b7519d81ce038c6c84c939926182464a519b8c120aaa8ccc24f1b61465e71885971cf544ee89d8096a1ff43fc15551959bce464e2cb8df2a0e718e434890730fa51fee354869120e61fea8c8c04d0149463e041805d03da45c411f8725231b1fac397518b83b20d528c4c6e70fd21b728c3c60318f146166a78c7b02ba29ea8c1c04500e9460601b86c100de089436980110d661dac1d75111889a44428a5c445089239ea362c775016e1b1437846c18e461cac35986c10da61dcc8a5517f8d761bac05b5145a28a0a0c8a38de91c86391c6cb84490c3e353c63d815f22fb02dc37386eb0d661aec369876f2297452c037517b8fb21dba8bcc72b0f5a1dca8bbc05d00be38ba8bac083050645d421f861f1ade)) (q (ReplayFast.packedGroup 6 0x480a38bc1ed05de1bce126823c8daf1bdc3e4872922251ac66fd81ab1bc5182e18a8bbe88af0c545e0426797aa0c6461a4101868a38a2038c0011bfe06ac71b80cf22c600d63538e2a800304041338001006a44d4714403584ce04048d48001836e052407080590d6200d438b87190fb21f2436b86f50e4e1bb439f806b0292063c02c80030272000472d84ab1ca50006002800101c2016430540358d6206dc0a480e1031e01640e681c702e201c437986f70fd21f2436987390dda1ca403580350002001401b803b0c16396c29184568c17063c13f82af016e182c1124457817a030c6db8e510f3e395a038c18f01c205240e38171039a4734349832103761ac41aa81b7016202f40618059239e0204081817322be04e439e87410a0a1f643d68e5b1b86388c36b86ef04fe0134053806b00e202dc01d845723ea39e28e7c2cf1bc94736358814901c202c40c780cf0186016418b86d30dae1fa43ec86f30e2e1cf40e681c722be37ac13f82a9049a093c1238de8a2bf05c40db818f020605cc09c85051cb6370c13f82a9226f093487d46b1a26a398a18bc0590d61099e7378267031e052418b80e105161be238ac6031849099e18b81bb025202c40dc8101029203840c780cf00b2379c71581032406457c8ab86f51b6605c43ec875721f6099c712828705de0c7218bc1bb025202c40dc81010292038406780590e2a379c715915f1b660c5c0b890fb04ce44dc7148695059e09ca133c24d00b209941338e271c2a0a0401c82a900d645ae8d8873c862f457c6d980b11bce04040a480e1031e033c0618059038e08cc38c831705de1f24712873f048e099412682a91c4d457e0588de7010204040a480e1031e033c061805902e6071c119871905de1f2471286e3048e093401b8092a26f02040c780cf04ca46447128e15050e0bbc0f590fb049a08f439787eb2356484a119c10301021c140b141018656040419087150465240606780c303ce07b48f1479f8842029a38ac2d71cdd1c1638287030fb21fac37a871502721ade0e483b1894e147c28a42338656040419083151c5504060a480e10162063c02c81010466379c04092030de61bdc3f487c90da61bb48d580b707623854358c03900d50ec607080bd018601640358035006e36cc8c880a51c4e099c8e74237806e08da186c14901c209fc37c423782e6024a080c10104670524070818f051a1be2080c697037602c40c68171029203840c780d1018601646f380810206480c37986f70dea1fa43e487d90da61bb4382816302ca040471883fb2222106c7178e331c5a0f0401d806c820302040c784c91c6e06dc7158bdd061a0f9c05b40b1831e034406780c3035e06c40d280b10f3e08cc08092111c5638dc6ff922b245238948ec824b049a00b4018816d07fe05c47188085046e0cbc5e08e27244609943e48db30dc6024a11bc149245648440e387190f921b8c8ea80931b6504063cf81a50362044c90683b1026e112c08041378d2e18ec3498645010601fc0428e011b6a39147219111095612f42a18e470a462402080d20d04661e7c0d281af031e016411b8e3f1c0203840a4828f016e1bac08087d900061ada080c79f034a4834700814901c206bc71f83b10466063c05e80cf0186016437386eb0fd21f6436e87130dea04dc90d810106560cbc0b68e3b02e20ad48fe824d012508de3cf81a5035e063c06180590d6208dc0a48e051c0e489c1438037021a02dc0b686e702e21fa436e809304aa0b3c6fe42378d6208cc3cf81af031e016411b800323ae04dc1439158846f1ac41d882330f3e06bc0c780d1019e03240618059046e05b4016802f02020ffc09b86f70f921bb43b880b7050e08b4735858722d639a2358c0d9226d08de0d28067046e457c0d78237245a05c41d882330f3e06940c78059016e1b9c37591fd0fd21f6435887130dea094409d91cd1c0548b6143827d1c9d08de0b883b1031e016411b913723fa489614480b6a3fb08cc3cf81a5031e016437386eb0fd21f6438986f50276489c8e6c505039144de0a98099034a03840728e0f1b5e44442ee8e0c846f05c49068153013206940d7818f00b21a4c04780d90d62093411b8255016e1b9c3f4871323fa44dc16783508d6303641d882330f3e06bc0c7805901261b8436f87d90fd61bd4374813b016e12ac1438e6887634834119879f034a06c40d7818f017a033c06180591ce2384c72580e10292020c14383b1016e1b9c37587e90fb21b7438986f5243604dc195832f0202000c72d816d056a05c48ea824d0126370a1d8c1b10623112474042338f3e02c40d281b1035e063c06880cf0192030c02c83111c6e39c4709920d01c205247258083050e1f3c711803903d643f403586d30fd21dac35891cd1d120ffc740803106ae0d9c11980131cf2161c09983bd076147362208e8086231e7c05881a5035e063c06880cf0186016491292111c5637fc0a491cd245648a471291d904960934016803102da0ffc0b88e31010a0c443f586df012636cc1328e27065e0a0488043118dd21c5405b8311038d48a605891cd035e38ac90881530132063c02c8083050e02dc37587d90ede48a48d7522b806e47546d95229816247343cf80d1018601641ff8e2f06ae0d9c25583ad077a38b2912c44b2449387606880c300b2019c71083ff1c3e) (ReplayFast.packedGroup 6 0xb548395139813244e48afce0122af06ac8aac6a71c9544e61778ac8a20711240d58e8080e348348a3818f17aa381c6f78d851c7e39c40d380711ba602dc08186e90fd61c0c39787771af6177426483f106c605941f7801102ce0d9418284eb0d4208fc178825384a641ca6bdc18f00e202dc37587d90ede44e2649c001241a38fc058914701a2030c02c803903d6004c11f83570bba47b25e0c001241a034406186930d2a06ec00483531782324c6bd832f1c7e394401881f707fe09cc73585dd152d35ee00080090d2606ec1a98bc11926483436a8d7a9ca3000406780c9045535ee0588001241a451c0c780590c1a4402649c2a322a92f0634981bb000200241a9920d01622f046498c89187e325c11c8de91c7e1a9c0b0815d0632392c0da8dcd0292455a649d20d065e458471f4bc18002483400486d50d2606ec1a980b1031e016434b869519260cbc5e08def011e05cc0c6827513e5324e8a382ad0c26325a5e0c0d1065e2f0421f8445089247725e0c0b1000248348a3818f00b243fa480ce71036a374a3b4c6e7016d1d5e8888e6a8e830cbc1778b568dab48b41408e3e86f7451c6f481ed0dc901c62238e68800300040d9807106230a341478e2a846f00e4106407186f600040d98071016208dc71b8e711bf61b5472582ef06221b5472581ed016237ec040818f01a2030c02c80b70dd21bac3f587d90e5e1dbc12185dd1d120ffc740835706ce165c391d2211cf11b560588dfb0102063c06880cf01860164125803103ce0ffc74484450dca165c740423786f600040d982370daa1c8c01a874103661a9c48047418896063c02c8081016e1b9c3f4873903661b9435380cf018638fc7278247049a466a391c001036602c43538dee8dab1a4c00081b3034e08dc1a9844b0162063c04186d51bce37bc6f18deb03da0cbc649423788960dec058818f01a2030c02c82370132379c391914723a202dc1ff86eb232a37cc1ab83670fb237c43b792208e4702c40c780cf01860164125826503ce36b403f91930dc908de00081a7036608dc3538e06846f112c1bd818f00b2020405b86d50dce1fa436e800103661a9c04080cf018638fc1238265049a08dc6dc46d78d4e38fa36ac44b06f6063c02c8081016e1bac3ec87270ede1ba43f587770e5e1c0c37387e90dba00040d381b301a2030c36a83fb07fe10041ab86d706ce115488887230eae1d046de8173237d1d5e0408e2d1b6600ec0b980948e83016439fc59722e11c8e02c8dff1c163824377c59724411b5e06180d1000206cc0d3844b031e016404080b70dd21fac381872f0eee1b541ff83570dd61f643b786d71bfe383c70583c122d11b5e00081a7018603440d9844b031e016404080b70dd21fac381872f0eee1b541fd84010dce1fa43c086a71cda39a429183c108c11b56040844b031e0c743538e2b1202361473584c90bba319c11f83ef07e20ba417886a10dad0c7618e8e068c0b1774633437b8002069c0d980710162033c07080e301b203946f18e071c26380c6d78e0f04ca4444700831d9c1a0bbc2ee84c918cd000603880010162063c06780591b8a372c6f08081063a1b541bd8dcd051a181437280e301b248646e746e5a21208921bdc0011b960a140388de10daa0c740588dc5010235ec0c780cf00b20dec6ed84c90bba319c35086a705d20bc46e991631b8e038405b86e90fd61c0c3978777047e0fbc1f886d78bee003c1b1836520e605dc0b2437b81623714040818f01a2030c02c83fb07fe375c200802f003a0d5c1b385971baa00ec1de83af0ed61dbc3f487d90ed21bac1bd80b70926038406c8dc71b56061c09346bb8c8618ec2d38c7880e300040da8dcb036e374c0d58dc700e22f7422b831d01623714040828b01c2063c06880590dae1cac3d686ef0db602dc1f3843f08921aec6ed46d785160c541114071800206d46e5831d036e374c145805900e20894302c5971bad0c7606780c303ce07b41258dcc80e3016400081b5036e374c0588dc51b9606ac6e380e100e20204145818f0d261cac39187ad0fd21bbc39c831d242e0d4c157860523cd0c760da80010356371c07080b11b8a02046e581b71ba60a2c0c780590e561eb437780b70e4e1f6439886e5063a37340f682ef0c26090a18ec0b1036a371404081ab1b8e038406780c3048e099412682371b5501c6040828b031e034406780c322061cac39387ad0fb21bbc3ab80b7063a0bbc6e6824b00620ffc2228dda800300040388741178239448af86d705ae04a4353873ea39b1124705473f861202c40dc8e651cb60d14133873f176d457e00080710e822f0416b8e5100b2038c353915f0daf1b5c728515f81020a2c8af8e4b05de2a728afc18f01a2033c061824b048e00c412683ff220211147445113849a091a728c0b10d631a9c3584bc1978239ba6efc5dd1c7d324e146805901c602dc37386eb0fd21f6439c8727055e0894300858719252f06067800117aa2f040389163064202c46f18081031e381419c8e0301c6380c22591330d6638025eac1ab036e381a3a0c74106560c8473747d58fe21f5431c4bc19ce2458c709474180e20b5c394473f81020a2c06780c300b20bbc0ae8e4b0496091c13281e7049a370c11180d9006e024c8f8872a8e530c3c54e46d785ae0a2c094818f00b2019c0d58ddf0dae))) (q (q (ReplayFast.packedGroup 6 0x39aa3cdc0b1000248348a38449031e01640ba8e3f051202dc06880cf0192030c391c3ff22060d9c733415982ea02c4000920d228e016431d864502ba056439181bb034e06a40d58bc11ba612f471f84ab051234842ee8d7a8e4708ac0db822b03660004906863b0c8a12f425486f38512373472584ab0c2a3482254c22b036601c40009135089202c49069147031e016405b86eb0fb21bd47028dd123da12ac732422b82e205d42248071016200049069147031e016471f8e07051205cc05b8db90dd2464487d87eb1c36093435a872f192505d62248071016200049069147031e032402c828f016e1ba43f587030e5e08cc0ba81a703560ad411584a902c645540068103047a09343ad91431b9209546d544a9800248341779156856b451c15a816702061e6a15ac2ef22a908ae0b880b1000248348a38449031e016414780b70466057406480cf031e0004058920d228e01c4224828f00b202dc1198175034e06ac8aa91cf04561bac3ec876f0dd21fac39780d101861a5c34a875b056a44e48f891dd0952093487d8dbb0f9e10c2254c0b1000248348a3823d048207ac71185dd1c390ad606480cf000201c4058920d228e11240c78059051e02dc11981750eb602f434a808f04ee12a40e982b4895308ac25483c11d1912a60588001241a451c224818f00b20a3c05b86eb0fb21dbc06780c90462161c1d985070e4508ce22480010162034406780c90186464c1ff910306ce37c20bac0b1000248348a38449031e016414780b70dd61f6437a86e70fd21c4c0ba84a904663802254c1750162000490691470892063c02c828f016e1ba43f5872f0e0601c405e80cf05de058c006823d049a0ae216ac40107f505d60ba8171045602c4000920d228e11240c78059051e02dc37487eb0e5e1c0c05e80c305aa0bbc3cf816723c6003c0069139047a093405291bf0782370216ac171045602c4000920d228e11240c78059051e02dc37387e90f021b4c03880bd0186391c70083c102e636d48c8804b014e385c200803908c206fc036417582e202c4000920d228e11240c78059051e02dc37487eb0e5e05743cf91e302ea001401c8e171b6244dc11e417584561a4c34b8e510a8606d428f8001241a02c48a3828f0892063c02c80b70dd21fac397815d0dd61f643cf91e309be056c0b886f50dce1fa43c080bd018644e48f886f3095205d47078daf0782029c200846082eb08ac0588001241a451c224818f00b20a3c05b86eb0fb21bd437387e90e261b4c0ba8149240601b40e683c117ba391c6c385d50bb60b52728c001241a02c48a3828f0892063c02c80b70dd21fac397815d0dd61f643cf91e302b605c437a8e51036a145425386f3816200049069147031e47c48f68daf1c021bcc6fe51f19b9a36ac6e486f3a1f607ac37951ed80b2052409c51e382e638046fe81eb04aa08f2728c449016200049069147031e016414780b7045605740ad81710dd21fac39786b50612034406480c30d2e1a5432281b91ca205cc085913923ba425c252838307fe00cc21881e721f6004c126835f047a39128eec0d1017a030c1fd80a71b7e13246e151398002483414784490162451c0c780cf0192014c02591cf1b753946000920d051e0c2422480b1228e063c06880cf0192030c7008e13239e0c7470487cf86ce0ffa3cfc7cf000108ae0588001241a451c224818f00b20a3c05b86eb0fb21bd437387e90e2608ac8ab8e0122721e7c119c23322a91e7e37387e90da601c4000920d00b205c48c88e17009600e43cf8e41077a01ba115ce51232602c4000920d228e11240c78059051e02dc37487eb0e5e0bbc115823d049a4772115c001019e03240f3822aa3bb01c405e91d7819e0ae28dfc0b1000248348a38449031e016414780b70dd61f643b780cf019246fa8e7c059016e1bac3ec876f077a0d648dfc3af233b161c118519b83ea07cc2fb9072a327000490680b122fb474404c51698bba0fc23cfc0bd01861e7a8b1c2ed22bf0b9c8394233816200049068de9031e016411951398002483470080b11bd2063c02c8db502e61a9c7258233836a37340a4920304660c2c0e34e5181a2030c1ff80311ca1440e37587d90ede0d5c0188059077a46741d74dcf829208ca391c05907660ebc253835f0a2a1c8a5e0cbd51ce206a470946a1a26a39921b2d1351ba101c6000807106ca002472743e9850e0bbc007801102ce0fa41214365816201c46f58001241a38ec177818f00b21a541b28e030d4e396c0da8dcf029208cc0b881731b6e1f3c13990fa86cb06ac1b1c6a71cb5094e02c917c80e32f040588001241a451c0c7805900121b540388bd51c0e37bc6c28e3f1ce2069c16c8dd3016e040c3748d7b0fd6177426487030e5e1ddc0b3816507de0fc417882e909d61a84008836506c6094c11f407180e2000490680090daa2f040589147031e016434982d9016e44e43758de31c020d4c3ec82ef187a1dbc2ee9102a27306ac0008009241a1b5403880b1228e063c02c80b70dce1fa439c86a71c961f3c711824f055101c602c80b100022f04004920d0daa01c48a3818f2272457c2ee82d9016e1bac3ec876f22070b6406880c300b21a9c3088723035638341ff8e0b06ae0d9c1d783bd1c111c8e06880c300b23a241ff8e8106ae0d9c39142d9a39a112c88142d585b2) (ReplayFast.packedGroup 6 0x1a9c37780e301b203943ab82951bf91bbe3bd807108da1a9c04680d307fe0d9c1ab827b089606740408059016e1bac3ec876f0dde0a5470e8bd50b2e46a2377c0591cd238ac3778e6688db1dec00086a708da038407180d901ca1d5c6fe8901863a4484707446d80e21a9c144877b089606740408059016e1b9c37587e90fb21e0470d8e1d0ede0a2404680010a0211946e783f7089a0fec1ff802506ae0354480846d0c2218246af4e1d9cd238bc3598e529c37112c040819d00e21a9c1448059016e1bac3ec876f0dce1fa43c0877b0002385e18e8dcf00021194704ce69064a0ce472e4c93800238ac6498324863b023418e4dcf80020ca4736479f86ce03c421a431d889a03fc18e83fe88cb01641e0808d0a0e14041d6846106ae10041fe407180021a9c038920d229e38fa038c6a70ef60234225819d010201c423280d304f60a6414883ff1cd238ac72783670b2e038c3cf8e6688cb01c43bd800106b611941888283051a0c947138c93867238a2232c08d049600c41fe840107fe1134123824d0c76190c2d3844b033a020402c80b70dce1fa436e87811ba2373c051850102b246142328e330b2e39f20acc6030c12461c0ae8a7880e31a9c71f8c931c4a0a34721877b011a034c1fd83ff08020d5c1b3815900e137f65e091111cad0d6e046800101ae038c06c80e506b6092c01180d5089a395c1328dc09ba300dc04b4dcf9b8236cc6de83c11b93165c129477b8992112c0ce80811ba2372472286a71cd60a6c14a877b1b9d375625381449b9337442648dc88ef70384071877b1c19374626480010d4e1e6a6e7ce310d6639526e4c2990d4e39aa6c3c43900b20d7c6c34dbb80b2361e1e083ae9af70ce47324c9380020ca2058c059052e092c71b81f9051602c47114bd580b2111c8bf89009783038c06c8db6920301643b78727075e0ef48b88e2c80e30674040805906b6390c72080d9006e111c1de8071016d1f3e3c084628f3f0ef4129479b865239aa3bdd1211ca90586045824b004605823adc2510e81058634a808b048e092c06a81f902c11c161d684a702811afe8c48092863b009406a426b849e471a0b0c0f304f1056604080e507821dea058c0b7007201c637591b100dd0006058807101b203940008dad1bee44448c9400180e2039406c80d1063a06a40d58159234209ac00081611ce23a24177860482c30004135807101b20394068815923420c740d486bf18ce1a9c0b046bf80020c740d487048003000418e81ab0352483437a426b80e2036407280d102b2468418e81ab035239a435c831d035613247484159863a06ac0d481a700e2039406c8001241a056437a86bf05de319c2ee826b0d711afe322863b097a39c46e98e6d1b7212ac88881611a41056618e81ab035201c407280d901c61d5c13586b90992056472d426b8d4e073e6e191111d1d0566000920d00e20364072831d03560d6c0d4875705de069c35f8103015e02c48a380cf06be13246e185dd02b2388c8c881cf04d51d5e7388e6d1b7213243ab46bf85b236ac8888ddc86b7392c6da8e4709924444722431d80e2038c0708e03063a44d4702431d80e2038406c8daf01ca383c8888e0d0002483470085dd1c0e0c74177835b18ce38241f18421189d0c7603880e101b236bc0728e0f22223834000920d1c0217740718e03015e02c48a380c91c0e0c741778e13036a371c08181590eb637f20acc059007207ac35f824280e302c40ac80711be51dc61778166895312a4705470585de39ba37bd1351c791bd68aa8e3e8de71bc405b407182b201c40d481ab04551ae63538e888d6f137c17785dd0992132c1f4824104860fb46c486a3060e466a16ccde10992376a0d9c6a71d0101c60d98071036a06dc0ac80b1000248348a3818f00b2382c6eb82d90206052438242d99bae390c7348103240d01c603882d902b20344254c173087e47021b2c7d90d7108ce14786f680e306cc0db81b502e2056403880b1000248348a3818f1c16375c7218e6902e60a1c6de919121fa387a0d9c1b300e202c40dc913502b239720d9c159036608ae74081758d4e39a20acc0b1000248348a3818f00b211240ac8de9046648920b0c5dd1cd505660b0815902ea071e633860318d105d60b081590f3e05d40c780590456071c0db8bd51b9e374a0e3c1610f3e11240588001241a451c0c78059038e02dc14486f5020637320e3c22b02c2071a115c1610f3e11240ad822b036e1bd425441618f3e05d4000920d0c7619140dd81a903562f0471f879b1ba612f42558e6b0bba1324690415982b21e7c0ba8449016200049069147031e01640b08365016e1dc431d8645097a1bca1b2c79f02ea01c40588001241a451c0c786e90fd61c0c0b2810306ca374a0b0c1590f3e05d422480b1000248348a3818f00b2058435b80b70dea1dc60db86f7851238fa37ac001241a063c06880c300b20a247008dcd1c9612ac26491ed1c8a1bdc1ff87c906ae0d9c3b883ad077a390235bc175031e1b9c37587e90fb21c4c37a81c709f606dc5ea890102921adc8f641c78dce1fa4389879f00e202c40c781b9226a38143e781492262071a3e7c79f0892000406880cf0192030c6f084c91bb60ffc88183671ba91e7e0ba8449016200049069147031e016409481b3120238fc14480b70dd21fac3bb879b22b6)) (q (ReplayFast.packedGroup 6 0x25437086df0fb21fac3b78783052d0566038815901c203941f68236988b0b5c5e4c5dd179122ee2278e7c87db01c40ac80e101b203943ab808701c61adc25482ef01ae000403386430c760fb43bd87310b4e44441fd8e330836165c35983d718891dee032829301a90fb6038845107d91d5e6e090831b5d1cc6321863b0b4e1c6c8418e0d1bfe1774196471b9d0a17740fa46b79c06420c72b44a988da420c70082651b5d11b66e082651c8d0fb60ac80e501b2038c038844f1d0a395c6e082651c8e07e617785dd15910136381872f0eee01320fac6430c7611b4719415980e200040fc82ef03ea114428c86b70e36056437c843f0c260fb20acc07108a2054c34b86430c76169c21f91a11cfa023c84184a9031a056450e471b88921ada37cc08d07fe0d9c01283fb0d2a0a4c18e80d501e2079235bc1f5011a01c422883ff06ce00041ab851d094e07e414380810336016405b86eb0fb21dbc73f8059075a1ace1de8e7683eb452c0fa43ed86121a4c73e8e532106382c1a983e9865e30f20fac1f9050e066c0408059016e1ba43f587030e5e1ddc0fa40af8336020405741f5809a3a1a0f9c0c101a60ae20b1c51f08cd013617782870336020426584c507d217741f682431182090420085f7001a07ac0fa81f3049a1a8c0b18171060e02448398d791afe013405543b1a32e0aae8c38c7a852f01641e083ad076211820fcc19b00e202040fc808d08a20fec1ff840100620d9c14b86b304960924148824d0892394c73a843f0076468489d82aa8d67112472142978002114428e84a7011a0ffc1b38357004a00c418480591c920a5c1258311052202dc37587d90ede1adc3598e2e8d6f01641d683b5077a165c71641f9a29607e41fbd20d1c91089e6c383ad094e145428f860908cd07e6147819b00e20fdc0ad822700e2066c0408e35051e016405b81f901961ace04586eb0fb21c9c37387e90e720a3c00080591ca60aac1268249005a079c11182d7027e375a155c28f05520aac197861f046f382c8418e7c83f3022c123824b049a079c0fc86e70fd21c6c11b8e1e844f022c14780810336016405b86eb0fb21c9c3b780010d4238c48cb8225044e079c00882d704960ed46ed80cb1ba91a8604083e31c69163e04586e70fd21c6c123824b049a079c0fc82371c290f8e1af808b00b202dc37587d90ede00042cb83b5094e1474069824b03ce1b920adc08b0102016405b829104c60994123824b049a079c0ad83e31cf5119607d854687c71ba43f586b50dce1fa436e808100b2387c6de803907c5056e0408059016e1ba43f586b50dce1fa436e8465007208a47188db306be056a114c0590451119637487eb0d6a1b9c3f486dd010201647108db106be00dc0adc15b01250fde14780810336016405b86eb0fb21dbc7228e251c860b4e000805906be165c1da8d87094e391c129c44f0a39073e16b86f8827b0a041458e26815f040c16b813c80e301c40578e8105a6073c0f78e7104a60644882425388ca0a24224808100b207b4114c5970dc907be0e7808103360bbc0f741cf81b203940e741ef851207bc7408449011a016405b86e70fd21b741148e5b04a60d6c7479111089a2f546e1435b8c3e184463e422983de3a04224828900b202dc37387e90dd61f643b787270452019437487eb0e5e1e040008293063a3a3c1ad8dbb0b0e08b40f3861104850d6e144808d06ae00441fe82430802180c231422985123a04224800100b2190c31d8e370b4e07b42cb822911760ecc16b84a7028a3782169c071015e3a04224808d0102392c14b8e37051a165c1ad82d31ce2066c1fb435b80e2392c05780e306b60a4472d43f783de094c74041ef9d020ef41e08e7907ee3a3a057c07101023a240f780e101c603647098e5b1b86448473882651c961774177858f015d18662c48c788b1f0a4c8478e64815f038c72d80d91b86099472580af1c6e07b412187310fb21c9c2c785958c1231f22c7c0af00b245c2284ce370c8618ec740846d8b4e0cb62cb8c7884cb0a4413241ef80e23a2422281ef1ce20b4c72585dd065a119671b86a100110cb603882d31c9602040a9832d1cb61acc2848ac8865b000414a8d7b06490b4e000825b85320ca20f7c071088a020402c819b051e02dc37487eb0e061cbc3bb81ef241a392c2ee82ef0d6e090c006816283df01c422280810336016414780b70dd21fac3978e3703de392c2ee82ef03da090a0f7c0711c6e1114040819b00b20a3c05b84c5099636242328e5b04b618640f78e8083e3176483941ef888a02040cd828f016e1bac3ec87270ede190c31d835f0b2e169c37283b5044e461c0f781f10cd2457a12dc08b051e02dc37587d90e4e1b9c3f487391b120abc87f832d049a09240f381f90dca088c71185950b1e0b4c12d907288cb022c37487eb0d6a1b9c3f486dd00e2020402c829104ca091c1258dc3049a079c01b83e39ba2024c1f1815b82b6004a038c0010ef611b4353807101c20364072875705362404004407180e21dec23686a705120234225819d0102016405b86e70dd61fa43ec86dd0f021dbc6fe80091c9e39a42328e6d1b9e1d5a5eac25117a937f62258081033a01c43bd846d0d4e0a2402c80b70dd61f643b786e70fd21e0400082931c2d373e128844d17ab0b546e846ef81820af2236c77b08da) (ReplayFast.packedGroup 6 0x101c1328db887eb01b40d943f18d4e38da15ace4304ca091c6de824d012d056614580c1018e02042008403080e39d46de8265009e390c38b80a8812b01641fa406d80e2020402c86430c7610ec1e080950622169c0368e711c5606742cb80b71a9a1b9c37586030fd21f643c0876f08ce141406b406d812a0c441e0843b00e202040a9800100b2066c05b86e90dd61fac3ec87030ede035c253806d01f6056404683ff004a00bc06a829102820ad20acc6eb0fb21dbc37487eb0eee10ec038808102b236ec8cb859707d60eae8b48407051338941328db282b30d7c35c406d80b210ec1e086eb0fb21dbc06b86e90fd61ddc38186e70fd21e04369819b0c76190c2d3806d011a0fec1ff840106ae118c3048dba80db115434986970a860f0421d8071010201b46dd91970b2e0fc471b8dff0c0245ca036c07101020164003800f06be0eac03681651c1a06fc69f40d7875a0ecc1ab835f1af2465a04ac3c1087601c404080590c8618ec04a8e711c56067418885a70b2e02dc6a686e70dd6180c3f487d90f021dbc2338505076502c66dc82651c7d02561e0843b08aa0204000805903360c4422980b701ae129c04a80810336016405b86e90fd61c0c06980c700e2054c15a80b1049612ac0f382291b95035e37587d90ede1ba43f587030dce1fa43c086d30336030406383c1087601c4040800100b20eb41d98357000e003c1fe806d02ca10040b884610a3e06fc2cb81df1bfd0256066814480e300040388159012a035c07080e301b203941ad86b70eae0a5489080871c1e113c6494095812a39fa0adc6430c76164c7294139816e454409c409582b202540ad80091cdd056e144809502b601c404080590c8618ec2d384490eda0fb43b787d90dd602dc0c8815f0b2a420c2328dfe8b2b18ec32185a71c6611962cb82aa87eb001c037435b9cda420c7034289812a01c4000815b0a32147c28e84a702b2020402c843b07820fd490680091c7e393c144861f08ce1e143c387d90eb21dbc37883b3016e057c1ad43f5878210ec04a80710002056c28c851f0a3a129c040805907da11940af80b702c60fd2232c63b0c86169c37b8c7a812b01c4000815b0a3214740ac808100b2025437c829308ca055c8a5859505121e0c05b87310f351e0e0c883291c0d1cc61af829300ca129c00080590d2e1a4c37587d90ede0ed42c3822d00521dec07f85468b2b48341948e3e88cb0254149800100e2056c28c86f902b21e6c02c815b00e2000428e84a70a32147c04a83c10876115404086970d260d7c1d6876b0ede1fa43ec87810dd6119c23083e50c1e02dc0af88c108ca1dea13dc5870f0502560ad815900e2020400080590892165413d876d0ede1f6437580b7032202540ab8e0d1c0e07d614a890082af420c8908e6c812b056c22480810002165413d805900e21db43b787d90dd602dc0ab815f03221dac3f486dd02a61a5c1f087310952023c01b809507ca07d450d908303191db63b6835706be3a1c6bcc08d07fd09ee13d8289051a0c447128e33011603fc649d0f901a91db622480010a3a129c02c83b50b2e38d22cac15902b6112403880010a32147c28e84a7010201641e0876d07ea16542cb8c931c560a2489080b7032237fa2cac05902b601c4000851d094e146428f815907821db41fa84490c76190c2d380810b2a31ea649d1970b2e02341ff8e25006247da63dc449230e1e0e1d9908d08cd0fd622486e70dd61fa43ec87810ede11841d683b308020d5c1fa91968edb0f040ac815b089218ec32185a700e2000428c851f0a3a129c040805906be0eb43b5876f0fd21f643c086eb08ce089c2cac15f016e09ec1468c92844f1824155415b82b201c4321863b02b639a445d82271ca600242c9c61f0b4e09065a286111691089e00080d302b238240adc15900e2113c321863b02b639b411380091c66169c2cb8b430c062d12113c00101a60564038844f02b639b419283391cc1056e0ac807108a210dc27d808100b20f040ad8289044e09040048e6b1b0a393c26285dd0c3e31f40af82e9016e1b9c37587e90fb21e043b784631b0e10142c987fa848301c4227822702b60a241e08451086e02040a980590c8618ec2d382410bba058c05b815f0b29090600080591caa465c8ba41638dd61f643b786e70fd21e041e0805906be361c1d68597094e389c28a861f02c5089e0ac807108a2089c73591351cbd089e113815b0512030406980810bba09042cac59518f109062c38d870eda0ae43f5824d0e5e0902113c07108a2034c0ac80010f3610dc040807102b60a2402c815f016e1bac3ec876f0dce1fa43c083c106be089a0adc15902b61e0c90680091c7d1e0e038844f02b60f04228843701a6031c0a986430c76169c1698247049a1a840af82ab0def165c1ad8e268d430fb404080590d42395430f90fe87db0a0c1468e2685a701640338e3b1c4a165c8a2415b82b2056c90686f71c7d056e0ac807108a2113c21b808100b2190c31d85a707da0ec436f815b04ca38fc7129121051a0b4c8e486c482b705646dc815b224206446d746df8d2e1a5404784070862313c3088c4c87db0564038843701a60204000815f02ba0fb411b815b04ca38fc19283391c79056e0388451086e36d40ad8db287db01c422884371c8a38c40adc28d02b508de01b835f080e)))) (q (q (q (ReplayFast.packedGroup 6 0x71c7348071006a0554188816301020bbc6338167001a08f412891a1235e01c402c817522e1071e7378e35006a058c0408059062202dc37387e90e72025403881ef038e05d6308860902ea319a0f7c1591c85071e04580b70dce1fa439c86e503ce115c124824d0551056601a81630102016418880b70dd61f643938159038e0bbc39f8e2a838f18ec32185a700e2319c3088c6482b318ec32185a7062200d40b1809500e2020402c81591c5638fc04585971a9a1b940f386030492093487f4159806a058c0408059062202dc37587d90ede056471281c70eda0fc20e3c0d30b1d056631d86430b4e01c40ac4163833606441ad86f082b700241d58e26806b10fc01a800702c600240ad4175861e0aba0b1c095006a058c734920d006a01c4721861f05de31a20b1c09500e2190c31d85a703dd02560038e58806b001c03886430c7600d400485a703de058c71385970c06353201ac007006a0f04038800100b202549068175038e1bc428e85190c3e07bc253851f04f5071e04a920d046601c40038175006a0f040408059016e1b9c37487e90fd61e043bb81c71c7e187c37b891308c60b5473541c7812a4834119808100b202dc37487eb0e061b9c3f487810da601c40038175006a0f04000823705de071a11bc61f08ce1a9c28f85191c950256003803500e2020402c86430c760c442d38095016e066c0f78e4e812b18ec32185a700021bac3ec876f012a129c28e814703df187c0b1414786c6393a01ac00700e200d4906800902ea051c0cd86f11c7e114430f8e6b0bba35420a3c071000e00d4906800902ea08cc1e0808100b202dc37386e90dd61fa43f587d90da61e04381876f028e071c17782f105d2361430f8d5108ce118c2ed85d50c22138c6dd83b30cc20d8483941c780e2020402c8167000601ba0bad20f038d051e71f8e3b0c3e354435386111c96361c2288e44806b001c03886430c76169c01a819b02c6187c0a38e4e82c735443088d4e806b034c0008329000e0fb40ba808100b202dc31d86430b4e0f0401a81ef1c6e38ac22882ef02c60ec201ac00707da00d40f7c0811b9105d600380d3018e054c22a83c103de091c125824d0062020402c80b70dce1fa43c08175046e1a84229423787820ff4200822b8c3e118a0f7c63b0c86169c16941759c4e38640f48228828f0004007c0d30651001e0388001000e0194149800f086e051c225844502ae03fc06a8613121d055e7478e850df214620a3c437087610e423285190df239ea007c00705260004007814703361e0c89081570de1051e003829300020ca40a3800f000e0a4c0328071000205540ba86a70e4505d673680ff063a0fac06a4155917608aa0a3c00705260004194800f000e0a4c90680710102000402c8155046602dc37487eb0eee051c35381ef0a321be41fb86f71d0d05560078007241a020402c8155046602dc0ba8e6d089e39c20bac6e90fd61ddc0078007241a01c404083f703de113c22886f71d09055600780070526483403880810002016411980b70dd21fac3bb86a7028f38fc736831d0dee39aa007c0070526019403880810002051c007819b0f06448407d86f101aa021c04688b91cd236e47358155046d003e38b8147000e003c0ba87231cd10fae1f58e6a8e47483403880011d02146437c8e4905de319c2ee8e7a82eb05d4007c147000e48340388081000201641e08723046602dc37487eb0eee003c71f8e710dee146437c8e6a801f1bac3ec876f0dd21fac3bb8703000e48340388081000201640f7851d094e0eb41fb800f0ee107be03880811c9607bc37b8e888e47051c0038293241a0194038808100b208cc05b86e90fd61ddc3538e3f0dee39ac0468722828f051c38bc00700020a4c19446f786be45a20a3c1471cd2001c906814700e2390c230c2ef038d051e00380710102000402c83c10dee066c0cc86f11ba61144735835f08c21de43ec876f028d1bde003920d046601c40408059016e1bdc37487eb0eee1c5c73884511cd60d7c2304717800e4834119808100b202dc37587d90ede1ba43f587030526019403883f705de059c007919d1b751bde1e0800700e202040008059016e1bac3ec876f0d4e051c27d863b0c8a12f46e984ab1a4218441d941478526019488e8231005a161c0a384a707651bc60cd819d1ce116560008295064a0ce48908e04800f001c2c9c00107df0a5419443eb8116377c48743ab8c8618ec1d54007800e38ac03886430c760eac7344007800e0ad62248e7e800f0ad400383eb0336020402c8311016e1bac3ec876f0eda39fa1f5c0710c8618ec22788bb1c660eae2d38158856b0fc414bc0710c8618ec2d381b302b3165c6a686031a9d01b63538e8e800f39bc21f806d000e0c44000851d094e02040cd8059016e1bac3ec876f012a39fa06bc08d07f5025602c83c101ad001e0cd806d00e2020402c8451062202dc37386e90dd61fa43f587d90f021ddc3b780071c5e38c41af83ab052d001e040819b00b202dc37487eb0eee1cbc37387e90dba114406980c700e202541e08e7b02b20fbc1f585dd000e0ad204ac0810336016405b86e90fd61ddc39786e70fd21b4c22880710b2639ec0ac809507d5164e040819b1b91119621e8e8087eb016405b86e70fd21b4c03780050dc901b603683f51cd111868b483eb1c7e) (ReplayFast.packedGroup 6 0xee1988d9c800f18ec32185a702ae45f401d82ef000e38c46ed919705ae2f1a003c15722fa00ec0039147016a05bc22780ac82df18ec32291c482c727dc18a8a0c815b0bbc0568bc90c76190c2d3815b0bba2f7471483451879056e16b8dd7038e0cb2056c2ef0c0a0bbc8a591771792056c71980ad1bfd056e16b8dd7038e165c35d4159800236546228d8c82af45f401d8e3f1c8a38946e682d7028f3604321863b1c86169c0d18bc7181e308c0a0c2ed05ce132c26286a30bb2174c83940758d4a0b941758296807700ec8be807501ee018c88c40b585de1774353850881671c6c73e40ad81d2025690a804c80fb0f4c2e590ef00ed01d600086430c7636546ce8da105de17742d3832d1b3d00ee8a3807d0002365c72284451c4a0174031800700ea02dc37a90830076391a03ac0011b2e1114712805d01ee018c37587d90ede390c1af81a3075e0ed41db84a700ea00640a0407d9c8a1114712805d0002365c07b8063000e451c700807d012a02dc06d910b1b6902562228e2500ba1bac3ec876f0dea147472184a706be068c1da407d9c0239142228e2500ba001c03e80b701d2391c22786f480fb1114712805d0002365c07b86eb0fb21dbc36b8e4b1c86113c1af81a31c8e0ebc1db83b91c8201b6024807c8077037c6da800b808646b2003c007050e0a14715400782b638fa000c0010016453c0058001012a0234003816f005e003c1ff40078016001c000803b04b637a201dc03b000e379c04a8df300da02d405680b30016026402c86430c76169c8ca889b152a45c489486c122220f046fb409583de002c000825b02ad01b6005806d012a051c000914e812b002c00080e101ca02540fa8266828f01b40468001046600ec005800700b2190c31d8de71be637ac13f85a70892165c1bd8879226501b60058001229e002c036809523b6099a04ac0e301c2002c00391ef1bc501b60f7803b000e37ac6fa8de7088a001c6fa8085001644cc0ab403b8b26002e003800102ea01b4003800100b208dc046800b00ca4834114803b015a02d40ca809508a2147428c8d7907f609ec253835706ce10040898deb1be6378c3598535075a37dc3b5908b02c500ee0468007000200ec6f9816f005e0ffc22881b280770234000803b02b2051a0b1c3c10455051e003800100b237ac6e2914701c6112405b86eb0fb21dbc0b18d7906ae0d9c6f883bd075a129c255851d1bf500ee003800100b2044c6f5914701c6112405b86eb0fb21dbc0b18d79005e0d5c1b38df1077a1c12005c237000e000402c800b015a02d404a84510a3a35e413d84a706ae0d9c0898df11be61acc01d814700dd002e11b808d000e000400581591be5002e0368237011a0004005823382de00bc11983fe801704f400380591bd6379c8ca844901c6058c6bc83671be20ef41fa86c1001608920b1c45102c508de11b82ab241a07bc0ab42d39caa177471d42ab80da0c440f7863b0c86169c8a5800702ae37d46f3859705a60c6c15542d3810a001c6f580e307c6479215aca85061e2a0a14bc4c7097e41ca13dc007000218ec32291c50129099e00080e101c6459c5e04229a45a1b5471d406d800e00040368175a3f637ba036c0010d2e1a540368175241a0a4c8fd822902ae115404683fb07fe1e7c3bd417582ea08de00091fb046d07be04481ee82eb0c440368007000201640ba851d094e099c04683ff006200bc1ab83231bce465422483b50ee61eb439591f7000e01648b88de884cf01b400081750a3a129c188863b0c8a099c08984b884cf452c00380591bce37d40ab859706be098c1da8de50ee607a43d6872b044905d600091fb02c5055e003917c80db05d403680d3019a48340ab8229800e02640008df7063a4742036c00702ea08a406980c7013200040368df302de00b41258e430bba39ec18e8e7c8453034c06380070132000422784511bee3a140b785dd005a092c723406d82ea034c0008229063a01b2114c007012a0c44063800102b210dc06980c7000e02646f38df523a20214132824b1b5a079c06c822882eb05d4063800102b208de0038df282eb08cc0ba4157818e00040ab4233818e07be0008158838f17746e641a38b2e38920bac007013205d490681a282eb001c14783c101ca10dc04c8de70b2e05d40d1d1d108a247920bac00700b209948c08dac82c7001c8f2415b851638920acc10d02dd055e0b7802d2239051e1d680b1a2461b4a04ac19f034637840898dfa80e3016404286c51b0d001e038800701c60254058815b1ca502c604a800701c2165204ac0b1000201c400380e301b2039404a81471b7244448a48e6a82ab38ac321863b0b4e39a42cb8d4c828f01c423080b1800e038c07280e101621adc0a340b1800e036407280e1095202c40aa920d22a9055600380d90512038407284a9052d0256321863b1cae39b423682ef0d4e319c74785dd0c223a14632845102ae169a01ac32f1869001e15a80068013115c1334007800e00d400480710c8618ec59686110b4e2caa01ac07102b200d42308e68806b056401a81630102016404a800702aa483436a80b70dd21fac3bb86e70fd21b7403881751cda1bdc735808d222211345ea8db882eb0564038846082b30fdc0aac03502c602540408059062202dc37386e90dd61fa43f587d90e721c0c397872702b2)) (q (ReplayFast.packedGroup 6 0x57a057c009098a132c19780e723ce0f9c0e385dd0bb2174c6c08e2505ae02bc5db866122c502ce169920f224901de00380b306c500d62ee8c3c801b1a4c0038353027a066c04080010d2e00346d08e311caa383402e832f01ce040404586a71d1200d404781410a32151c03b87190f921bb48e180b6828310dc0ab40359caa383407380810d2e36fc0c6803502e6034c51685190c26147c87341019caa3834197869306a63914026c2ef187a180c61f400d8d26001c1a9800d009a02cc0808141000205546c8415b8bb2174c1148bb68283022c09e819b0102000434b8693065e039c0a08d952356056c28c854700ee1c643e486ed22ee02da0adc6430c76113c71985a702e90506073832f0116066c04086970d26017422280b70dce1fa4389814102ae146403b854682af017404580d3048e0934880414183360204073805d088a02dc37587d90ede0cbc00081410a3a129c8b68d9e8283022c00080d3089e091c126914c80ef147c076804300c2072c0b88077014d040609e819b01021a5c0c6803501a6146428e851f094e04046ff91cd1b5e017406e80b70dd61f643b7916d1c1504060cd8081065e039c0808db302e620cc0ad41018336020402e815b02e6111405b86eb1b7a1f641af85970ede0ed2059c007016605540f740b38d260d4c34b818d01661a9c70940b3865e1a9c6c48dc302e6289c50681411459013609e8e271c0645943538e5b037201740cd80811b6e036c05b86eb0fb21dbc01a80d30a3a129c8b7403581161a548938246801b1a4c0038353027a066c04086430c760a7411b8035047a0184080808701da035421b844f22ee169c0c782ef0166055c37487eb0e061cbc0d1800d009a059a0d1c5dd0485063e7008e47065e05d630f8c948203001c3498353046e1a5c34a8275031a063c11980350d26001c1a9813d0202113c28c851f03450406003869306a608dc34b818d031e0bbc34a827502ea00d403e805d05de04f40cd8081086e01343f586e9020202ca0c7c69504ea04f46c08e251c0236d402e832f02e6063c51389e5141a28b426c84cb0bd60bfc17686a303e108f60008d971b22177417783e8846f04f41698e271c76483c8b288bd18ce30f418a804d0fd61c948de8e52846737fc3ad8db280ef11ac03b422b800236920dcc00102aa36620d1c05d0336020434b869504ea06340c782ef03da068c0ba81b91b5e094406e8b67047a0f9c8dc41b983720bbc0ba86970d2a0cbc3a08c3d23320f940238c2f079e10ca0dcc0011b221d6c6c541a38002366403080f92231063e0cd80811c7636d4700817301ba0cbc0adc1cb145a289c38c83e71c21056637680b6806b1a4c0038353006a055434b869504ea06340ac82ef02b605d42648e130eb6370a0bacc3516be0cbc1288dae82b7380c6db8e5b02e6132450a41599c7636d47008e4b02e60cbc2648a26806b00046cb8d991b2214c4177803482af10e48d34155808601848d64147808e426a080c439016e03ac0748e0281bf1a4c34b85431c7638047258e47065e13242918c8480fb151c28c4007800e030c067818f00fa37bc6fa8de7010a0174145917d04c60994123824b088a37946d6824d003600f406f80ad01b61ac206fc0011b1e10242038df1079e37da05ace6d1cd61a5c34a8db90862063420381731481025602390b480fb001c03e80011bda367203ec63b000e190c2d380df012a001c188863b0c86169c8a591770102063c05e80cf0192030c34b8155016a06ac080823504c60994123824b031a09340f3807d028e38bc6e58dff051238541af810302e600f406d80130346024a0a3c2d71bae371c6d5859701b61b9203ec00102ae051c7178d950b1201f471c414782ae051c03e8e8282af2f1c607815d1409051e0008d9f1b1636442cb81731409040631d86430b4e05640a3807d02b638bc7128e3905de177430c40b5800e02f406780c9018602d40f786f502ae092a04ac63b000e190c2d3809501bf38c48cb80df1bb60b5c38a8c2281bf06d435c4095800e0c4431d86430b4e452c8bb8081031e055406f81ab0202023c132814702b60a247198dff05de1774074809518cd056e16b815b05de37320a3c14702bf0bbc5e441598002365c1778158820318ec32185a70d2e1a54218818d020238cc6d98dff080e1b7c0b9831913f9040634a86970862096c11b822a81bf18ec0aa80070c86169c8bb8081019e030c34b8695016a06e437a826304ca091c125843102ea09340f3810301be08cc264825b020200220aac007019e030c0da81ef016a057c37a400782aa00040038d8e82ab05540008d9d000f001c045829102bf057c125425b85ae37746d583190dbd08ce1328235045608dc14482331c6508ae1158c0e846f165c73e8dbd0467101c3088bf48457308c1f28bf282ab001c04582910496008c1318265048e0934040819b02aa03dc0ab422985da0b9c351907282ab452c8bb80011b4205540f781f581fe113c06a415f81ee057a0f7c00103671a9c6d340df9d1e3a047118dc306be00f420380df012e004c0d1c3650dc105d634a869708620b646ee8dab080e312c18c8bec82bf008c0abc01b00e505560008d951b46364c6c5828b007a101c06f80ada312025a003c6430c76001c8be819b1cd638ac71f85dd0b4e39a40aa859702be31e2003c001000e) (ReplayFast.packedGroup 6 0x1c3e8ef83e70f1e2002385c6ad0d3d1c1e27786a08e0b13bc25247038cb219e2380c63b0d3d1bfe25286fb8c9215f2373c2fd0dcd0e8e37883e887330e6400e83a28df303cc05446f78d0218f42bf46f58c96160a378c2e905111bb6355869e8dd7140426c85268d47179c35146e989aa1ef41d8863507c51b9e18782f68dcb1abc29e46df8726160a36ec5b70ce91b5e3c7874e8dab1abc0ec83508d8b0b9c14446c3871a4302360c5570065134628084d08d770ba43f290d48d731e3c1f346b78cb2435235ac29906491ace3ef83e70c624352207c45d0bde103a358c5570aaa00ca0ebc735066907460eb81d101a9098615182608d47021404186a28d4b1f7c86a46a38a9a1782350c6af0d3d1a46161831905f5027627c809d01aa021c0c643af809e029a058c3af016201ba01fc0dd081200fc0564639877a3f7230cc5971e35010e02180a68c2717f421945458a8a1a6c29f46058572034c23a45df836e146a2edc0ff057117661b5839a8baf0d2c34f45d5890e12922e9c3470d3d165607f82bc8b2706d409f458fa1ba0cca2b6c0cf03b915ae07d84748ad313d434f4567852a06dc0fa4531824e043c1684509890e1d22276c36b073d05ce01b81730279132e2738296898f089400883ae839346cc0e444c5836e147225fc0f9213112a61cf85f9213d02de07780b6893b03cc0c58423014d126e018839c89330cb488f4497865a1f3a242c047213111b618e829688cb17b413d446381e610840544461852e0c7419a436b86d60da4327445784fe114e06e803d04b20ffa222c0fd08e502de23c80b708e910de8bc83ae87ff01fc8ae40ad80fe02b21fec05d0dc901c6220807087f7017c36043f9832643f209bc4fb026d0fde03f920487eb13dc859430d83260c321f8c285231d01be02c806e80d7016403543ed8ca615aa111c05d0445025e03f8096847f020c11f4165810205921d7c05f075d024e03f8092876b017c1da422580ba089209dc05b02750fae32a849a87d3195424e43e78caa12621f1c655092d0f3e82990508767194c2b643b18ca6159a1d6c6530ad10eae3f0879886f71f8437d43658fc21efa13dc7f104f50d8e3f8877e86c31fc4385435b8fb21c7a196c7e90ed10c763b3876486371d9c3aa43118ece1c42178c7670dfd0bb63db87b485d71edc3d142e98f6e1e4a173c7b70e1d0b963e887c685b31f443e0424b8ffa092a123c759048d0b563ac87ca85a71eb439042ad8f921eaa155c7c90e3109163f58244853b1fac38e42978ff21a42144c7f70d2109ee3f7869084cf1fb434842658fea1a42131c7f30d21096e3eb863884971f4c31c42498f4e13b2123c7890909004e3618012848b1ad4009413d81c2016409e424380ca447211ec66b21d508de33686848467022c85b423181fa424a055c087015502a604380a8845f02341fc422d811a0ff2114c065045d07e6032822c83e3019411841ef8116092a0e3c08b048906e604582468367022c124413f80c604fa0a2c063028901ee030807a814f021c05340a5810e02920a1c063028505a6044816882db02240b641a3811647da0c7c0011b4d05d60008d9e82cf00046cc415f8002365a0adc0011b25055e0008d8a82a700046ce4141800236a209ed20900d504060d3911481bf1f4439b40b7884a14e205ac6af20d100d60318034816719b434040af8356147203ec7330e0d01de07e847480eb002c89a800680e71fa4380400980fe037412c803d0125001e0038009007706940c0911a8013001c0008077000e00040398009007648343498353000e01340008d991b220cbc0008d971b3235dc34a91d5021a362c13a832304a247a45b881b116ae175c2ef80751b4d00ee0038001007601de0268d9c80e701346d0403b800e1a4c0048353007601360868ded064500ee08980011b2a36646c68d9105ae0cbc54f400b8002366a004c009000200ea004c0070662054c04c8089000236842ee8d970522092c0168323036206ca003c007241a45f40048007001600046ce80f500990026005800901ea001c026c065223100d60d3813e801301dc0058007241a00046cc8da103de420c004400b800e4834032800100ee00d46ce8e6b1c7e177400580f92306393c0008d9d0c8618ec1e98e730b3e39a430e919e801700d47358007241a38fc2ee8e0700023674032800b016900d6349807706a6001c90680351caa3834722832f009900d600380770d260d4c0578035008a01940594035800e01dc3498353015e4834022803500ca01cc34b8693017a030403e403581be1a9c1778e5b1c260cbc01a40b381f201ca057d20d000208f46cc4077815e001c00080771b3902be05780011b4201dc00340af800e01dc000920d03f2365a03bc09501ee0a4c90680650d2a0ae48858276800f37e47378007236e08aa006c061223100260008d971b460bbc2ee91ea800f001c09e819b01021a4c1a9800d0186033c0048e311caa383402e832f01ce1a9c74481b51bb6479c16b8bb705de184c3018e4522260ab2004c00d019e030c349800706a601dc0da80af048e00246ff8d7d1b8e0b5c0594009849a002409e819b010202dc19780e723ce0f9c0a08dcb00b604020a0d1e700ba040630182ac816f389c6c1921701671ca400484c50996056c8f340af8d260d4c09e80b3015e37fc7008dc705ae))) (q (q (ReplayFast.packedGroup 6 0x32148434c9384a209647554bc1924a2f042e34c8581960324192800698f7107c23a4c7984a202b2135c26b02bd01d60668061004a35e403a478989b61e225eac0cd0176105423a4bc9804a00541cf85f9073509161cf839b0bf20912496c0c90176077c0f18171030e0cac22b8f1c925301947d74901a06a0f2c81d48f9831e21ba43ec3b71141063e28f818e90530eec762452b8a9a179c1d6418f8a560edc06680bb08f2063a35ec5530afd169627a82448b33192431e84b8848b008400a9077024d063e0c780611da5041e2e885cf0aa6160a082c27f00ae484c43e889b048a443c2cc8591020a041c111824b0d7a1f6c33a88288a5716942d488f9031e0edc494874b0fca0bb4295852509ca0b3c07080cd019602ec032806308f23d147d98f990292064c01c81e900d604f4369832b225a240415e8fe2920301947d9827f12020892494c8131111114e0328fb304fe018c7a280c9017605247bd81df03c605c40c3832b08a63c82492c66f125116960c783b7019a02ec2d28479206916961e1818f076e033405d8479208516862d2863d0b4123e60c783b7019a02ec47c49219e7205247b748f988f240020c7c8f91ff231e41e383cb08b2117c5e48bd5031e204c06480bb03be078c0c48349124a248434f49258d3e17e447649218bc6249449689210a9a1fd43a5413b85ae0a2c09d4c7991f231960308ecc981f17f4051843491f3117c40983bf077224b43a587dd09aa303c47c8c3589c20fa2607cc0f1026117c22c88ed07720f041db8061186a3b1a622c33b03c530d61c985d0981f0efc1e080611db12fd61938ec0831f033406480610a32063a3e9c4e10a4d02c6334847f0fa60faa008c011000a02c235ec12d02561af25eec5fb0d3d20864108bd580c60f047a081491ef120864108bc988be209a5e0c66d125124062cb9034902724044094b719e5a3ab40a48f5e9253018c24384b8902724a417080631e8e289c06480bb03c63df40a4881296bf16547f24a2780c23b5a48cc063123124a64809004923312ec4314901819a032428c4805863a20123d7c7af219523ce20e869e91d7032c05d82bc91cb204c4318131108522f62fd821b0deb1bd416848bb8aa6168a3d7c7970f5d228606680bb08f1226e13f83fc87f70fec112487b8332066c86f4871a1ba0cd2430c6490c9a0822419c1e910070a34112480181a203040f147fd86ce08ba396c201227d185e02d81a110f90b5602983dd07390a962cb80850bba07b41fe822507e21cb415282d50c2d1fe60e287f783ae1d2a3afc78f0ebd07460e885428feb1f743de83b086eb17cc1ba47f3808a01e23f8c3770fdf15341d8454389e6150a1bac3750b760ec23f6c3770dd11c3e270870e8f9f154c3e747eb8bfa028c13a47e987020e44019472f862a1cba3e6c04f01550d961b287cc8fc316c443d47d98cd61f5e356868285df0bbc42547d38f161e5c25644a9811a021c0158017095210b23e8c4e90e2d1f3e2e0857c8f6f138432a87b68f9715fc32582d08f932464280890e82e706440b947c786323fb23e0c0c7017211e2177c09d05de031406183288f6f0b0c3db47bf88d6151a3dbc319040d096e12d87b585d20f8a3d6c4e70f3110c627c84308f5709ec36ec7dd0e950276170888d013a212c36e88408ef70a5c18d91d28dbb211c44387770ef6197c32887ab0bc617f441883010f5a09ec43a87dd0db91eb627584df11c51eae043808b059e09da3bbc087011617ec3bb477b859e1dea04ec09d10951e4e04380890f251e9e33784b88f331a94131477f84aa093c783409d85c2223404e877f10620574435477f8f561e643d382cf0efd1eae062824d0172021c04580891dca0b3c7a6825905723d423d3c087011209541278ee68f473bc41288f888f3f15341d64799849a1d9204ec087011202743c9c4f303b2063204ec0c505fe031c061801f011a02243cc879309f2027419d83490246001c34f85e310c221c4359c4e10d651e6617f86510bee1e643cdc2630fbe1ada359c6510512098c17486b28f33139c271812311e51e4e17f86511156239482b87df0f26098c270812311c11e4e2f588ea8f1312041f3478789fa3d1a3c1c66921a51e060138017024d1dfe043808b01123b8c7a682511e9d1dee043808b011209c413b83450ef31a740c64777843609da3b5c2dd0ed619d2103c2ff040d1dce3b989290be222823b9c5e50bd6228a3b8c5b7110d1db632f876c8d931b24400476f84da0ae23b6c2dd21aa1dae10187e68ed311e421842ef811602247aa8fbf05de3faa366c6cd07cd1d9e01380c3027d1d9606280b905711ae635c82628de31bc41f146778ca219da3adc3c90ac62bba3accb1115f20dd457342078bd608e413391a505e5081610282070c9d1d5e0b587b10a4d1d5628d80bd08ed1d3e06e80e71d2d1d060f4820c82d306bc0b4473f89e2106434f47399fe60f1c80047378b7616dc66247338b6216d42d68cbe8e6341bc33a472f86060cd2395c06309751c9e328905906064432391c303054641f2390c6cb0fc51c7e13e827f1ded0afe1768288822f045c191413980b604e2157c61f055d04ee0c99159027502a613780f101510ade15f80bf056d1c7618c905920c61aa238dc3550ace151a38cca11060a30c238bc47f07cd1c3e23f870e8e2b149c388c2ed1005) (ReplayFast.packedGroup 6 0x5be26d848107c5058615f852c827317e483b409384b2024c370835b0e81024e12c8092820b0a8c1818336812f025c1e383c9206d025e81083cb204901d62bb85d080d3019433785a280af0efc414403f82920724035403d8472412a001c3bd1fe500060008021002a000c00086970d3a0edc01e80cd017611cc34d85a4807b000401e803f00ae01a481a8f790a4621ba034c03f00ae13ec3958063031e0f0404b8f4480af032405d818903bd00fe0108015000713cc2778126800300f427d872b00ca018c0308075000207340018c65088e3acc7698ea31d6203ac13f84ab10160b3c30b8ead221e07a411182d71d8200fc09c853c807f032405d8c45031d000e0e68003125213ec03190351fbe3d04072843d04fe06841678f97007200fc4968f790a4620341fc403f819202ec02b853d0a7e1abc0ee8171030e3c7403f82590d7d000e0e684fb0e5601940318447015a0f0c1e08fb31e8a3a2c7f182cf034212ac07180031f32202c03481e908a6226c29e83a50cfe0412000c075007a0edc06680bb00c6015c197800107fa21f401f83bd078605840b78f331e7e038c29b82cf0a723cb423a8f29007210042108197074e3b7a0b7c03d057600fa0b0c4fb0e56033405d806500c63cbc7d58fb70956058201fc0651f5e018c7a08075007e3f7a0b0c47502c2241201fc03d03420cbc43e8001076e033406580bb00ae008c13f816f02923de429c8537204602dc5ea84750c263c748188443038e00fc1288fc882df09fc19780e3007a06841fe887d09f6073c00083b7202204e42a0869f0676207406680bb08ea17f40b788268273032c06486af064d000e2238057034212ac40580e304fe0cb409c86d3000601aa1fec03d09f61cac0318ff9012e3ce2197c03d00c23b340318ea3057712ac122c4fb1231058622a80cd019603240308537059e108413c8899048a1a7c0b0919902cd09162d4867f0d5e241c464904d0e421d2a04bc4ab10c501d601e8061012e3af40e68075076e033405d84791ff2073427d872b076e018c1de8f391fe612ac29b85391242207a0e6c71f1ff20f048004097807a025c1a388ea8277408c1e4903a81b70ef41e1902e812f13ec1db80970a8223ac1db88a10672036c09d818f89f61cac03180611d4e3b4c7518523095623fa09dc44709f61cac032806300ae0f047bd8fb31e8a406407081490956202c09d40db876e22846328821206902b61e083c32085025e03a869f019a032c06480bb068a078c29e856b0bfa0aea01ec3b7019623e401e80ad012e0f041de818f01b60734800908f0a8d07361db83c1077a063c0568001019a032c05d853308e9063e39d902d0a5e40a206dc03d012e036c47c412f83da0ff206dc0ad01b60ef400083b7019a032c05d806500c6015c011869f0a6e40b479f8fab0c7214d45ea80e304fe3dd423a9027032610042fe84250882071c78c843f1f8d036e1e183bd078200041db806500c6015c012801520863ecc81490011e8a3f8c34f82cf01c615d45e48f99073a2f0401c84010bfa10a47908259025e0e9a04bc8f9007a02b406d8929120200041db80cb00c6015c01280151ff23d0481a83c701ca408c39d82cf0a8e3e5c01c82450d3e15d4847839d17823f7c200873f0bfa10a413f90311e3a10e404b40db807a018c7a088f9207214d47bc814901c23fe40c781cd062e036a0e6c0631e8214d47bc81930292038406580c90db20aac0e6832b0b2a3f7c1978327202114de06680bb18f514ce84a82b8887f00dc63c416f8546205a056c6af015a05bc4758fde82df1abc06583c102de14cc4758fe282df2d7c82040ad876e033405d806500c6015c07180ad07820ef40b7843f200a40b48208f47059e14ec23a8f9b1efa1004210803903260e9c791443f8d5e032c06480630a6e14cc7bd8f45061a0b5c193901882df3ed42998fb2815b3fe449480ad01b70b3c7cb40ad81b61aac35780ad02de07a413f80e3061a201c1fc8811101e16f43a5906321c1036e0318f40815b1abc21f816f01b602b20b7d0390a6e3de206dc6af019603241978327201e14cc80940ad8c1a235201ec8f900c2036c01e8ecc812f096409780ac807b1c7c03090b1144e05bc1db80cb00ca018c02b8025002a3a8c7588ed31db20ee421d8ec70e760b3c75681e91012151c122869f0aea423c1ce8bc11d66100421485fd01d609fc750803d04b2025c097c817025e2262404c06500c23ac40f480631d46032c06486af0a6e23ac7538eb301d22fd4403c27f0326015c16b832f04462024884474f8da21d2a122c025002a091239dc025002a128c278839a8e3f018475e40db80c23af41db80cd0176036c23a4413853a1cea06dc8f9144e104c06d43a784fe07a412c8097815a025c1d386e12376089206dc2cf080214d4299852f02de0edc06580bb00c6018402b80231d9a3a8c7538ead1d8e064c020869f17aa17f42128ed10572071c75084411d66348406d8c93015905be06680c900c605ba209c41f0842104c20088f9144e14d41678c850e3e421c030807502cd1c7e195829f04f23254030874f0196008c0e388070e3e3484756803d227a025a690c06500c209fc13e8eae8e3f01843a7806500c6015c74e8e971d3e3a5438f81930882440264ac0cb00c2008c12681c719263a641278e9a990b107c20988f9144e)) (q (ReplayFast.packedGroup 6 0xc3c30549a9935226b428389aa97a330c418c8bd09b970c541878bca98ab314c2838c549b9313cc3764dc7821e04443274da78cb2369a309c4f90c250ff61fe8af4822b045425c4dc388b2370a3fdc4dd0ff537162f786768f5b19443d64dc386e640a2663c4f30d411336334848307ca13742838db3198e13322c9c4b90b2612ca47cc3dd11f242626e0c23507c217826dec0bf017a0c9a6ddc5af1ae536e62dd85b715e936ce2838db29b6f04c479c47f18ca61fc26d9c4832191367e1bc8d9e9b571abc6d54db18d5e36be0ec84f30a8d36b685c8f949b5717fc34f4d879b0e099a6d4c2e305a1369e33086631815369617083509b4719ac35590ea9b43030428e4d9f86ee328a6cec66f0c9e088e2ac82229b3701541ce8031043d1e3633081310b4a1e3425646d18cb21b426ccc4e116191e7e2f3879e9b2f1b343a5479f8cea41bc3cf42ad862a0cca0acc159055a143a5d5c6ad05c208da38ac7150d511d5e26c8757209111b6181846d0e5d058622e816097532ea42f285eb0bce2eaa691c5010a0a348a4d4c5010a0a26a267dc4e109b2341a3b0c2a3209a1d84199436586ca1892511c1311e6926ce4d98a22933f2ff44cf813119f51e8624184fd0f424802406c80d076536561b99029204e101c78c4d938182146a3b0c6cb0ec11ebe3d785249b23034423b4d8f85462b4a6c6ccc72091362e22880d69b13113406b4d878f3a133a6c2c6ad1b070b843444d8188ba11646544d7f890613f48654d7d872216026bdca9105462b626bbc373217935a62a988fe99a3154c2c04b5f96be33426b3d0c321a9353e00d80310735334666884e309b2333a668ccd109ba340a223c4470bca17ac5c84d4d820212d23b4c087011a02e406387688f3319443cc4d3f9ee24064291901a9a4f197c32e8bd29a43078c0c64d1f8522071a5d9cbb30bd217ac2f28b88973b2e746a885eb173d2e762f285f1173933de67b85e90bd62e2a67bcbb50bee33da401c5f910050cde13d875d066d33b627084d91a09337628290e89767337467a85f7176533ae27284e314811e863d083ab2195339e1b3822c99bb17bc2f88b868fa7121c3e94cc787561e825d4ccc70be217b45d44cc79ad217d45d94cc580960292661c4e509b2298244dc501113532ee28385011a5929be65d8d4509be29ba65dc4d909ca299264ac4590a49324e2838d268f3719443cd4c858cde193a51fc5e7147d31ee63d8a4509c629ba63dc4eb09ca339a63cd0e30669319627589d6988b0c5483e4a4b988a136426f8a4a988b340c2728a488e63179c39887ee981f17d413d47b58f6a1f0a5fac48108fe34925e4c4e917912f5626d84e11a812f2626d84e114bd2f062408a3c970b0de43744b5f89b6139c2708cdc947f17ac5b94905920a1f0a360c5850afe0e5436047378a0a1cda51ec6550de1023e047817e944f19bc25949b38bce26ca511ca230bea17cc5c34a23975217dc67549b38bd617a45c2498588fa0f9a496c92d130a28e42718a4a930b13942758cd0925b139c27084e9147d24a652984eb19ad248618a833492330a7c139490781e6029a482c2e907d12406226822e91ff19bc2cf48f987aa01241ee48eba14a0eb246ac66b0b4d23260e081bd13651fee33085070ff51b6636c8a28914300bc6bc489b8a0a347a43ec1bd10f92266185871c90fb0c5438e4829a19e0be2410c65d0f31207e016802f03de034c6bc480b819e034440547f18bda1fc240ec48d0065205e22a860c902318bc33a480f88f203f40c6480d85d21f0a405c1ef101300c46bc48078c9218f4259480387161f3a3fac0fd08f11fc62db87aa8eff1dfc68d47d38cda12ca3d1c66b0b3d1dfe3048d168eab180c3088cc48e83180c3088d1887f3123c32740ad815a0fe22b2cf610aca3dda39fc5071fd91cee49a87398e723af235dc6bb07d111ee23d874a8da31b4486a4737a3be1c443e9440188023322399c0cb00651cae235853c8e3f0e2c2c1471d83ae416238cc54d0cb241c2370c7dd0ce91b660df8984807f038401f42a584fa0a921ffc6630e39037606e83fe839316b40e446d38efe1e8a157c0eb055d10e6227875480e30394038417988aa10e209dc30102f1015e1e1805681b7036c09d44a989e212a235fc5e70fe118e62d6873689a313642684137825204da1fbc03707ed185e0d881ce8c1b13e460745a5862a43822b5c4e10e2d03360408df3010637a49068de70c8618ec2b540258196032401280cd1af20ca40034119836204622d1c6ab046d1276025849c8023165c008456b8b2e169c43c453f83ee44fa29dc69d0d32129431f868480cf019c1b883d88a6f0a4c0f8453383ee08a21fdc64b0b45004600883fa8a5f1c6417e8301144511ce17e83011449110e26d844288a7114c23985ef0bda33aa239c4531ad217cc67a44538bca17a42f38cec888f2e3c2f88d1a888713a42738a3c888326f44cc837913490e962dc83a4887f16e42d985bd1acd10e61e08096880318243018cc287fb2bdc2d88af0815b02b485843f99db202b60568900874f2bbc1d2c5bd16810d6e1bc837715c90cbe2d585b90b6e331a076ccc10e6632ea021c0ed00850afe022909682f3137c0bc42bb8c9e0dac111c55b0065046608c8322839f114428c41cd8be60ec20e4c65b0a961fd433a41a18be641c20c7c5971005) (ReplayFast.packedGroup 6 0x5f639f831f0ca2009c00b817109be0c040ae81270eee1dcc14482e702fa0c943f0809110b51f863bb8840864b17e41924747a0b21d1c825477184721c0e0468087011602240488eff1dca0f940ae88c0864b13d41c98e0883c70e342ea40c785de030c05c81dd02460c7c06381e30b6e244c38188fa83c7242438188f4818f030c05c82ef03ba078c09180c70fc21ddc3b98771063e194442388cd118e225424082ff0d71031e06380c501860234043802b0bf2427c1928deb0a71211e17780c30172077409187710eee06ec18f877305fa194414b831d1bcd1dc63b8831e8fc3351447884dd11c11dc645b87031171097e105831f0ca221ac44188871096210411c87e10b7a0bfc42a880310b6187412f473f90ea1dc418f47238bfa41da2cfc6410c96167a369c5f10e45037601b80dc812f16a41e18096863f2234425873f059e031417780c3063e2144423830b01721b4a3bac84710a2031406180b9059e0c7c425830b0da70af43698e1a8e7f030c06282ef0b520c9c3ba86830cda030c063851d018a0c9c4288847109621ac432830b0e7d1dd606380c5018602e4043808b0d321aac28c82bd04ea02e406282bd10a2212c4208775110d1f262fc876907163822369c08701161b4a3bac30f0546180c3e48fda87f719041fd46f38eea1bca360c5f90d8139ee32082d09cf317e42be4e778bd213ac13d4a4d89ca13845264e7584ee39ce07880a69987330c53584df1a8139c62f287989cdf0de4216444d812a0d5220bc41701e6113423a424783b21502009c247002539b621083ae83af197c0eb491985fa0c2c8258333046a2462735c30b05fa41f208ac1150b250db61b68d789cd3371c0194e678dd21b82732c5a70402450224dc01b0935390e02580aa8827090c8ff8365858a0b4213ec5fb04361af2106c5fb0afd067627a8393094906661b283b2832306640c8819d1e55056e34a827302b507ae071827d03d600e412782a908260832291c52303950c5e72183169cc3197427e90c49cbf37ac1b380069cbb13bc72dc0530949395e18c82c305e530ee2fc858497b730ec18c8bda8023112400846f3832a03a43794e558a7a03f42a04b418caa13a413d47218e423ec42cb90328e43162c2c48fac8b5b16b45a08b4d0b562d1a312c7210c4916b62d68b3f0b622cea2d6c5ad0b6e2d12729c2cf06a9394675e81491e71393e79981491d6539262278475017e06dc1944e47840a07ba01fc193007d390e8b582a89c8319cc2e84e3f865202fc23a4e3d8d3e107c71dc0ff08e938e605e80d108e9336e277854697f30b0c17a4a69836a05124cdc99b19b604c45fc493d94d224f40e28a2a944b1aac2a34983836a420249bc10b1bda04fa29fc53f008e02fc84c42df85be07140e0893685bf260c0df8a2480bb016c02e82de9c6f042c0a14e3589d21e62719c6ab016538c623f8d9691d7194c33b862f11d5248618289209c5f143c0b2912b0f5131ae6358319182938b624784b89c570c0413d47ab8ca20c0427587aa887b03ac21e91009c53194427583050f55389e85184b29c4b1ec430d8524899f433c26746df8dbe1ada711caf115e6180457a4e218bde2c1270fc5e50bd22c1a364c6630d92438270ec5fd056d386e045808704e221021a1c3430d3d38667b58f6709563c9a70bc6610d92477a5e4c8051bcd01ae22481e900d5292e0ae920091fb0ef4815487b90de141428088fc8e431c8433a47ef8d9a19d2395c2c306160b6a36fc7dd09aa42f2309c4f10e550abe14182ae886f028c309442f9792292a216c5e70fdd08562fc86de81b317ec10a409381b2024a112c19110f5063e217869d085901ae2cb8437031d001603580050449303e3298c0e8e23149438886a89c2b0acc15880d49c2713741314e1180a642ec0934d7789ce35da1cdc0530735075e0eb86749b8b16c46e243e789be12041f390d10275383e13c8e0d84ee0ac40f74e0b8a024382690c089010e3482704c087011a10ca6f1c0db1d8e378c76c4e07a08a40e41e18ed69c0b0c2c1994dd38aaa0e1c2be4d4589b6139c4714cbb8b0a15fc2aa839a9783136c5e04733818a1cca4b6c30f12d908562ab82150afd081e65d8dd31a89059e1038d3882bf063408d8e0482af059c0af815687f319bc1fc4e05811200ca369c6d31f723bf412c8f829a4302e40618d209c070c8c0c64df3811a37ca700cf911fb2096478b4dff9bfe3eec78482551f1537fe6ff824f04b23c026ffcef304a23e12135cf9b1e4609647f2415b82ce001c135815a9bfb2aec2738abc9bf70a440dc4df9809201e20afd107238e09440af4df78f3a13426fac025031a02246f7810d2396014c0038df386ce00ca6f8c29903dd09ae883826a9bdf00c40168323222e03446f5cd79000d08be1b6822e9b4302f46d0430d9efe3b647f38f49061a3eda6f4c6510f55379e17e830f0669379617e91d29bc70eec7664de18d4e40126e5c11b20f52f7e6e58bde97730c3c5dc47299baa1ca454f4ddf9fb23e441278fc29bbb0efc1e58eb89bb715fc2aa85571baf046c0194463858a0b1c019404f809e118a6eac31506322ada620c00110a52f7e620831917bd374e2828d24833740047ff8fa11fd63fe475e8f55051a165c0cd80709ba30c3c17e86a923e60bda38ec30b05fa1c726e7c21b04f126b605184308c17))))) (q (q (q (q (ReplayFast.packedGroup 6 0x674324821482a3194c2f68e2a82771d340b582f50c6e419a072d0cf09a1016e0df865102ba04ec362870d0e120c443ef837b0f3a46943dc90d50e96016c0a890e90a5a18c431986210796039428184ff09a60bd417c8085080a0a1a267c4cf17f108be11784b898f30c5463c416382c60c3c18c89f8896b420c25a4d4d890e1c126a2ce5503ba150225ac487096934a615e82709a070c2c5fc4cf9838a379a094c4fb02521b22659ccb3137a179c4e24cb38bda17944dd4989936e26240e08940995b1904323864d1c8d325618c90e096c317cc5b0443f8b6610fa0b0c3bf02c1091e357824682af44a40ab46138d56184a44ac187112931ae2438e5c81e703cc7364c638cb63712410c6551041096e32a825a8ec30c0c3b044498cc236ca152c44905491efe27887be881f138c2074c57995a141465940ef81de0eba418c5790b9623542e8428590620a14811490b89de1aac29e48f78d5a242a408c3d307a218323d9c4e306f2399a23dc47b21d10dd647b87b10f661ef43ef881106e91cd66f387350d6d1c462828710986f0c2c5dc4bdb8a0a2012368c1310da12f660988f4497af10742e94bd389ee17525e3c65d09c243543ee8bc589aa1c5a5e1c5c30fb10bee0d582fa900b07044024bb985861e0a35cc6550d711c6e35784f30e361b525ccc4df02ba361a5c2c5d101592dae1b883e896c3139c5c2424789e6091a506c3070be2098a402c5a5100a24824f2c1311db90a16142903493c7395423a853c935b26b46b986111ae926b630186091ae126762f385f516ed25de2ad81ee92df35342a0496d8972042c2c9491d82623cf21f7c295057202f41f749138aea172a485c2e105a2190434249098c8a127c34f4907890e1294029839d005e164a0a7c2c30fa9016e02d8059029d23ee18791de91ef138c64a419388ea151a09ec149032604f247ac6ad1b4923c61c58c3a91c323844f282fd13c5238618182ff14191d66183830116d518e62288638874719541d1435b86b61d6458048cd803600b4093456d817e15b2463c02d0062353c360839e8eb31d641ad837315dd22e6090811b044513b602984ec86b70d6c3ac48b79af2063a40ec1111039144628884ba91471ac410d81328d8b0c04362813a913f012c483489581de029e02580a6911b182c5e945af8b5e16ac2d98aee8b5f2bc42dc8b3a887f16bc59f40ed81da10fc44685bb0b6a3592446c43f1ada157c21f8dba90d700c40d94865805a006410f4079808e01e242dc3010f3121567af85631ee92106358858083af0c2c0de81d68fef0de40e647a98aa617046be47858d3610d23abc1bd066a0c7427582968e7f06f43fb46df8c6213a435c46d18e96052c37e87e48c730d9c6bc424f89fa1d5a107c20f1e163bd41278f048a9f1a641a7451b88d60792287cd231a85131e0d8832285f742ac28d428590620f1c766423f8bfa11d2097c285025d07b67288f6e826717ec2c1412d8c7a18fc361407d8246131c03e812d1a7a141c63586d0825b04b413e84c7155604cc5cc850707fe2d82099c66f15561adc3ee88410e9a04b426381330d1e1cfa099c6b70ca218f436f83710afa178c41082ff0c72318a096c4c715562ca433785150b521d2c3ed87970b3a195c24185070da212b416b8fb482573edc16b8f4880fb01f43ee865721a901f655581710ca219bc32b874d09aa1e1442a885b05860c64095847f0d6e1db436887d50fb604d409985070a9a153c3a182db051a01f4347871680fb395c8e9823f00fa0592095caab10b619bc3c288550e9a195c432866f15560c6416181710cae26ac35b876d0da21f6c096812b0896143c3a18e2f0f520b6c17d918d03da0a1411f86031a552196161865109021f542a68d2890b719bc55588550cde2c7435b8aab10b6141c594485b88fe1f6c3cb8657095a04c44bb485599f2315c4ce884b86320b0c098876c8f0b1d3455587851a1a315c423c23905860c6417f82f2908333e468186570d6e1f6c3cb8db313391e1636d8c0f0e9a2aac39fc4db18c6395c11c8bd48db70bfc56146398fb61e5c32b8db312ed131e3378b1c87c711fc197c37909ce0f8a052c0f301490b4e2fe89ac821f0b44087804b0316029c27a812684a31cfc18a831912e9083e1078fbd04aa3e32107c25904a23e1a076c0ed0c720cbc666406f83d200e4037820f05a61b6a024c049213103ae13f843b077e1634075878522f646ec263446787a601ea037c0e500dd03ae075862308cd0db6228836c825f020c097483b8b8217ec083483190623b1c1e0902890630ee41de8ed28fc3014409347ad8f5a2f6418c8c388f5b0c541878bc48ee72f6c18a830f178d125e5eb8319186d0a1e14384968e7f25b44b7425f863e097a359c30f062a2f0a18fc31f038a06fc4e6431f95b206f44eb425f92a625240e0892e80f703e403d417d862a2ee20b0c3c107723b220afc3c52069031e2438c84805719743d6401f89c6058200bc01f0e7e031c18f8087004e005c04485a904be244c2de85b111ba242c35e8cd10ef20e34093401f90961cfc063831f003e021c0158017005205f43f0883b0eee057c0918773114613cc47d82ff0d6624723f0c17d0e7e031c18f8087004e005c04485a90b621f8409387790eee1dcc12f86bd0b0a23dc44f837105fe2f0212fc73f0eee097a3f0c1231061) (ReplayFast.packedGroup 6 0x1cd61838c0e8c2b13c42a3444b85fe303a0e1cc570a02141c65741598cbe212c1ff8735032e112c30a81c30cf205623bdc0a309f20632364c1311c2d069e09885070d91032657b83a5019221dc55c8871063221bc0d38a370e961f743a68bf902ba32da0d3c5ed034d13060ae84df0ef5069e32f86750e9e180c33b87dd0e9a2fe42608cb4819321dc4388be50192069a438c87710fe21c2442c6af23c121de0918876825f0c64161865920b222643ee87db0fce0ffc0cb874d0e860c742258e5705b647e4073812e90ff0c0451b8603146921de1d28876800307643c98001048d21de43b8ccd0c06332a43dcd830e9d21de57588771952180c65348778e961f74439c4d50f1121c66248603188d21be65f86031979069e5f381a70bda37a20bec17d10de2f3201fc039007d21be0be83191859219e8058fa71f2201ac80848639e7a3b040a48f7089a708e4269485d840a06ca414c09113c9134e1f2848302ba20a42694857890e1f2a426c64d0e09102e26f84eb1939102626e8a30834f27ec26f8be2828b069c0a24407818203440ee44038812102c20384031e19102e7f7840b1e1d10267888ffd08123fc2421ce390df2380a420c6f90a8d20c637c9117031913f627e90d6905b13743cc48279c9e3da2412c30b038a21c45dc471b8ba207461d290068207030c06780d1035e06a408181d1084a1de2000c0010e3520760008840902f000445148138002231a3f4c0011039074600081d08447000411147cb800236723dac00111711ac600086b08edf000470a476d8002376a3abc0011be51b860008dca88c7000423146c180021b0215dc00105751b7600087e88acf00042b341f5800207d2352c00120f518c6000907e81ab000406a448b80024192019c00100650926000848a844b0c143ab4025999a328c01286dd197105de32e86a482cb0bfc3cc41038002034471c81d080e70b0c681830b0eda089419a810302ee059403982488c5f17f438541cd89ce0de43d9862f0c621ed40e646dd88ba40a236bcb610dc1130e1b888170a590d6632f8798854305743c486d717f1069616082d0819717f4051827681932f9c2db8be88177197c33b4069838a1182032cd811949018e5b086dc80c3173c2bf40259956367c6604023a1ca14b2010c1a50302077200ac3830d9d004600081211bad0006034801111ee0002008c00100d20b84008800100d21ab411b88628023082c00080690d5a009406480bb00c6018400a80230042032c342909d03da18fc32b85a90246077c27787050d3e0dc42bc806500221d2427d821f04da0d3c18486a90ffe1ef4473887280cb000403486ad004202ec0648063019601840f6812303be4274342863f0e0a18f403288308197000403486ad0d0a19ac1504021804221bc0348505102500860008021002a032c0ec81268543209430488268197000403486ad01961a7427782a080d70d64035424588fe1ae2058c21b0bf61f2a034cc4100d2222426180b11086197c82c87dd09aa21bc22a806107b60dc461a885d071a0e2443988570be6072427188771ace249443d40b188aa16a44378db30cea1f94176886709b23984122852480d3222426180690b5231041db846b079a221442b8db30cea1f74058885d16c221cc3048d728163019427787050ede18fc32488e50b4e28ec43b40699882018c44280b110c61664034860910ed02c6442806120be1f743de84d507b60dc4058882d109a21741c688730b6e10b443f40b1894e000412384fb1086239409180b110b9130e0308c4107ba31041db88ed10e6130c6b94db98bf202d2476cc41111216a44768db30e6221fa476c06106e20f5a473c3b311ce17cc4764db38cbe210a6d2c69b06a9361e357918a9b0713ec1234d7d88fe053a3b7c1e3124a1722065c001004a032c05d869f0ede0d526bac3011731016e180805a9ae30cf434f485386022d020bfc7c301220b9c0bf40118002242c1e68d82800335c40088001098621dc17185c310a535ce43b85c110a535c66b880650b4135c643b84c3910a180443f40138986004a51dc06500c628ec7974d6d8bca41ca473c5ed0bde239a6b5c0a30bfa09e2255c4ab1e651ece2f987b2909b13a485e401180223102153c66b0d090a860128021002a372409340119086213406580c9064e221405d82bd076e0c5403280611fa63fa475a8f9f05420a9c008473783821cda68ac4550c4932b6277853c94bf137c7154a3b8b2e3d0247eca3b1e790a6617f830113e905860b08ed511fa40da0bcc299195905860bc81611d9d1bfe2e2838d0d021a6434d86fe87771a0431e8580874f297c2838a56874b0e946dc83a7167d0e965a683a515ed057e1dd815e877340bc81d83b9208533be03f80851dd531966d08544975b194c32a8d149717020c03f80851dfd28ee80d84ab202128e66b686031ad5208651c8a451476110c4104ae3862a0c142304a11969a2a6c1518ae293ff165406984509253151c0d5853c914312842484427884e0eba3dcc4e318c91e766ab85051a5d1c3605e80d108f11c2603080451cd11b161ad8ff48b8f03b42e390068c6724a427484e7148918864ff884b1421140e0488ee089ff18747f1445181fe11e2202c4e706f224143fb437b83621144450832286230c4467785f717590c462fa85f317150bd62f98a88850f)) (q (ReplayFast.packedGroup 6 0x19a1ecc9270d46248a033c3d9162e2acc32f80671672138482c8799118e1b342408d4880cf1e7433985ad002e16a40338b250f6a23fa033c95b1566047482c87e50dfa1f7426a85a908fe04c436a846b07d6019c0a646d588a600ac58343d98cb204741ec880310421e6458384e7162d0f661ec8bcc8a7f29243cc43d99566197c3ce811d002e16a4410879909ce2c1c1c58e7911e2155437040f789e603dc350863b0a7e08aa07bc27d0af607641678e530daa0a5415c80f701fe0f62473c38b1cf213c42fc86430d3d1e763ce88e7023a0e341528217043a005c12485a90d871b0c2aa88a291cf1e74410811d0cb230b458d880311ce1e62616c6590f3a20846168e35179930b63ce8821023a200c473879a904304742d48821185a315c10d88f09043200c13e8bb28f3b256c4ef8c890f3a2d2433985ad023a16a43288beb164a417c3ee8e7710422c1a3cecab30cbe047459c84e520b21e643f28453118e0bb4284879d21d12086235882094b728744258a5a9733120c2838b98991319644ef8b1709d21e644638b3e9893363c5454c418ca2098c3ef905f0f32197c5534c09a0be41645534bfb843a1ea2410c38907a90416545810515a51bee2fc86fa8887110c41084eb09be333a4b7c96f149e139c520496f89d213ac66948218d1e110c4b7882091cf32fc4734bef93b213ac5804b758bca38825b2c301098128660df852c93cb279452884e51a1d279627084e914d9239e66a84eb14a1226e44d89e4917707b445d465b9952239a1b9c65b06e527be50c89ef06022d9250cc30705fe2862515cb7513de0c0c5154b75860a0c1c5ba4bed93920c1c54041af835e446a5f5c66f16a3121c4b64b4f969e2fbc2738bfa969f138c2708bea891b12342c941158c9a045251fc2d10242118a4cec99d06060bf45a7499d976e0bfc5a847b98f722bfc27289d090cb267451f8c908fc30b4443287e095f333ac5354a4d88862be2444ca4d1112342a5f3cb0509d6277208ec11d0b6927ee1ca876c874727ec4ed43738cba197c604409f8bf635ac13c809f197505961b983a2823b19cc2d4811d02ca09f40644397872e0e1c019416597ce048c0b24be78b52059408e867301922fb4204811d18822f9c32f8cc10f3131065438307139d2f9e08e8aa08e4f0c1c3cd411d823a16a413e872697c717f42b4482d98fe20b464448439086290c26e8a62908713ac26f8ce0823b2f8c6208be70b7a0594624811d15662b2c4ad884b164904760ec86af09de31ac6d7811d108531266208bb30b7a2c1c66489df09d61e6a620c5bd0b7605942d48b3f17db154c6204be78b521c9c13e8be697c716f45598be315c21d1c5654be78b7a16a439381650aa631045d98ab316722c1c54c8acb09c6337a5bcc387058a228a393c5bd0b762cfa04bc51310dd015e04b80571d860f1476543c39bba3aec1e18ff682df13ac26f8bec82cb16a4655827d02ca2b9c0b285bd162d05966558553199605940b78b79159e33045f38a8715422b94273872697cf005c2d48c930dc10596665816502de2de45f38c3f859e00025f3caa10cbe2bcc5438aed1572138417f8e7096f3332c65585a919a21af41b885f915422b9432f84e70d7505be6658cc1150e2a844e7865f193105966658be71956197c2a985a91702330486a87dd09aa05bc65084e702c905be73c837102de32da0b2c16518912da65bc82fd06062da25bccb7905fe30fa665c5bd15322b2c17f8ccb09b62cba665c5bd19562acc32f85a919961e6266fc65f02c9332e2f186070d7933264ef8307153133066608cc90bd62e02660c5e50be22dfa65fc4e909ce290a269c2c309a532f659b8ac913ba04ec5964caf86020bfc4e34cab8ce60e92654c2fd06062d8a652c2390e8d32661838e3499270e1473c40f184ee09cc07880a6990b371c0934c57946e16c451d4baf86060bf45414a37975e28da616cc2d0b62387c5a44c2d985a35bc2f48cf298830e4c73c4c398492129261ac555091243025d7c5e50be22eba616c5e50bde33c25fcd1b70a8e11bc0064b1b93be16c44ed4afd82de2c6c57e84e721792f962738ce097c72f8c2de8a8715e608e455c4be3a2c22a625e6cb130b622c5a2b3c3510a82159c2a34af995f213ac4e94b738bf6373a152c0170b5216042aa82a4875f02fc1d74a49949216c459a84e11625292667d8b389477413c54c4a379ade17ac5d84a33817e034c23b45b58b6a19cc1fe45b58b7a16d45a24a3185fe2a12147c28f0b01284e55e82ff151527ee26f84eb19bd26d62d4827c832326a40c848bb9352401229fc53f1175070649e81bd038226d237dc3930df60672152c557114506467ad9039207a3ed47f28fcf03220a920eac1d51b8d239e5b982ff1871238647088e706020c1c5ab49e5992634f24b7c4dd1491249605e8d9291db0c14509428f8a7e0f62141c28f05063f62451c12511450e7627786490ab2396c1ce870491cf0c1447048e58cb213642808d66918f179c5a4416d821a05b245ccacb08962a62451c11f0065226626a8e24911329342748a6690ff0c145a048778fd23212205c48d0f9510262058409146501960328c988edf1dbc44246258cb213cc0ec86af10ee221414f862508aa151a43bc30910f504ee18083191c1614040ae813b0ffd21c60d490f303bd21be24384ef12dd) (ReplayFast.packedGroup 6 0xd5a009c65f0cea1f743de842d0ca215343ea835d0a5601043e286a30fb61d0c1258c5b186e004a065cadb003e197c33a87dd0f7a14ac105867305c6048c16882c10cea1f743de842d06e214ac105854d0bce1f143ed823b15a62adc065824b0cb50c2e33982e30616078412f8f6e8617007c32f86c3061632cc09184c28d97231c4de44c392a6253c40982fd128d0c2e091830a86af0bf450986d718a10c2e3618673003e197c33a87dd0f8a1ef43ed82e30d962ea41858baf0a9a14ac21686a30176082c02084d71b5234841608a3f0986092c1ab84a700262af2365c65f0d962ccc0e2871d15891b2e33a87dd0f8a179c3cf8b5f0f320bf455e86d715751b0e00f865f0cea1f743e28adb15b2048c569823b156e13843cf865b88962a12306c947194a250a185c01f0cbe19d43ee874d0cb625e41858ac485a718343ab82d2898741643ed87430fba1d3432f85e7133a02ec12586c3007a2af2156c4e51bd108ee56986d715a1075600f865f0cea1f9c18e87e30d960ab400f89c50e7e29f20a7c1d5024d04262618c7280bb17942f48c7e802741643ed87430fba1d3432f8651058637943a3823b029e017408480128617329418587f9174128a6320811492f3259401e89788f3f179c3cf476d8eee17ec3b64549917a0dc42a4479f8f3e1534398820b06e2032a4fbce371e911db6090876c92770c1417e89f690fb0c1443e48c9945e07145364825823e049440b46d98eee17ec6e980d9114516ee49d88c90db2322a291c67301910dd617e8824832f16ec1ba40298052148a074c0e9032d1b0650b86c0914317046b4412d8b8a04b21b4c3691141286e34b8df4942f155464949f9810233ba36fc6511759024e13c81a304ed00de01b809283af0bf40eb46278c4e1b7a409c4e10ced148e00d8812862f038c18b4197832e148a40bc777102d1b863708a3e8197032c6e08436927728a449d81c514cd24ce029853091db23b418382ff143523b65b3830113e111ce23988ed149124c6499830505fa24c2261c2fd0d1e1a3400f8c6d142e25ec0e686e9038a130c6274975976e0c044fc493392660c044ba4a4988e630ca521ca4f0e2e29624ddc50508f526764dd86750fb61d0c3ee899d11c21a3c2a681231486292417f8c31178a30ca524c6510d862dbc6be8b56948723844dd81230cea1f6c3a187dd133a1a3c18182fd0d862f145ae4a3186060bf45b34a2194422ddc1838a2c94430c0c18289f09377197432f8d2705fa2efa297c9bb0dae14ba50bcc5905fa32024ddc9bb185e0c045104a07940e30f41808a2c9427316c17e8c82940f0c1417e8a1a93770c1417e8a0e814317f4050805304f210d414f8d14927f24fc5038a59089229824dac1bd12412616238873892cf22541aa43a186d6014c1d049638cde121c2c9494582ee1c1224ac48718d6047c3e540af880e02ba125c6510a9a1cc424a824a8e7f0c5439f49239746357c60b884718dd1f3e68684e5149d0ab600f8315055a41344f8873f12cd18e631c84bc8f3b280c26f8c0c8c372f5430d448d805e1232361cb6d16b62e3461b89628c3733b468645b186322ee2156c61f05590fae6758af909d633920bbc37f11450476252807d8912228a00fc11d003e05dc03e83eb0bf616a410d858506e20e342d88ab30c362f322d8c5b1155e2c4c30dc65f0a910fae0bb89b500fb007c03e90f705fe2b2c03e801f21ee0bfc2d88ac681ef0fac601407d823a05dc30d801f0b52248c03e86af024603dc32c8cd106e21524509407d823a05dc00f868f0b521b0c50986bb20b21f7426a807d042e2dac668407d80fa248a35dca9d05fe2a0203ec11d003e05dc3618a1317f6154c00b85a91ad225143e7879d00661aec604807d0fb61e5c4c282ff12862a045468d7f151d26164a38a9d158235fc55f479d9006154c82e879c928b200c1b88afd05d21f9460449239042007a47fc9d3060e2a2a410ccaf13960c1c541444d8fba1f6c26a879715fa253c5878b0d1afe2c2a0a3c1470899186e0bb85a90ce60b8c058861b003d1e76147836e8c372ebc5188ab689ff186c27f46d583b213cc086818c8d771a546e345498d1e1aea0bbc6d50cb2007c347817713be0c04565417782462c5c86a87dd09aa05dc38b8b2482ef1b5432c867321aa1f742d6817715651206521830717110d661ac8a17060e2d8a1acc2ff060227b20bbc65f0b5219445658beb162e2cbc240814f0a9223fa033c9850c9d007e1ac80670b622abc2d4811d00ce0d6441085b10f3a007c1528803154a2a8c2738d691881007e1ac80670b622abc00f8359104204744018b4f0b52019c2d8879d0ca2098c0bb8d69154d0a3e2a98d89051e168200fc821023a019c2d8879d06b219440918aab13922abc4a281bf1006007c55148f1966613944ec48c78c0626ea1acc3591043019c36ac5b70a7f180c59e435986b2047429f86c38b520e34668801717f6085c12486c286b3047429f88030daa2d7c08e80670b621e741ac453f80ce16c408e879d0daa2cd432f853f0f3213940918b1a8f3b17945a1880316e91b56410811d0daa0a9600b838d0e0a0a9437ec11f09121a9236ac067023a16a41ac86d5100635a43ce8b0b0dfa253a3cec4e7129a2bec37ec84b1bf91b562d88bcd09b62caa366c4db17c90fae68d8b91108e316a033c79d0246))) (q (q (ReplayFast.packedGroup 6 0x4262ef870d21e611e207dc6fd1c8215dc2bc80cb0ce608ac00f91910826176c08486af1b720fbc19f80fb03a60ae488d80d301ae066a084c7f102110d0606781de821338dc0f6873b06820d4434d84350cb224b40848677060e0c044af434186821832194c2951c720ca2221c01f104229341548ab3154a110c4e447c188e21f040eb42a98cbe2ecc00f80e3904219da002c0e304fe0aa439e91b1237600123fcc19d05091fd615c80d30a391fc607d91d703bd1fb616886410c8e19342a985310196014c37a81d50d320f2c732834e8bb7174410d85db0796034c228822b1b7113365508ae915d62b94266894a8fcf180c57a47e3867e183202bc05702c11cfe0ab834e855f3b4c1578eb28dd31abc1a28e3d089e15020c9c4ef0d5e17441c985750d42339c003833b21ea177c0c940db81b63afa302c96b172e1cfc5aa43cb81fe18121e4cb27156a133459843c78dfa01e437443c587920f1c1e583c51d6d0f1e75f83c71fe91d563aa85b90fab34c42838d4a8eab34ec2838d5287870f0c3ea46278bf215a227fc4ff1fce187c82140798d5a0b8431380790d0a19ac3aa462785c2398c31340798d5a0b8447b8685213a18fc320863d00f242423eacebf20060f047fd46cd9a461b322acc5590ab6228a3e7c993196238dc6db8be88dfb180c37e479f956a04c459347479a0204c4602473f82623d0c397cb0907ca2cc237ecb4d0c061bf235fc4e90d7d1bf637e8b248d7f0ddc48286be8dfb277c58b895b0fa21e2c3ca874305e21bf40dd88f50612256c5658bb915651bf60a5813115651ba63018b4c8d9b34ac283850e8d97169c73291ff0c9a0b422efc0d32345003e0db800f0bbd100667f8c5b1496341a001cadf0802000a361c0fd08ed1a8e1c685c1059e3342200cb4b05c21ab411b8bc3080238dc79c86091382308c0988d328cbb07b485580d7050a100c64f400395be000c5a5465b909a0b42200c9c50d5a0b8411b8e37185236dc69b419da1561fd203cc579033a01e44c243c9a0063aec1e48ff0876327741808ac884cb195413282d906ee0ec431a8a3c80071ab4170909d11ee1a1433580030801189e17086ad0d0a19ac31f909d09de1c14489869e80073fe43f985cb1d7a15e4001460d86aa0fbe1f783508bd316ac2a58404888713a42f284428a93341c26f8a508a5f14bc27584dd13d514be4f484df1705130e26184eb09ba2852261cc4b09be283a221c6270ced0d7632e867686af180c3088c2482df05bc4fe84dd14010c7649d897486272e1c5c78b951aee2dfa185c7cf09c213a4535424b8116021c13b423b8d16110a0f1c0bf03dd04d6189813505b9075e50b86a50d8107562fc8107187504be27781e2821317ac2f48960820b0c9414386fd033901ce1c688248027004c558801312b2004c084807314420754082407380260424039801f0cbe19d43f3831d136a2772039c109003e197c33a87dd09aa004c33982e3145a281c61e8073190213a41f48371117a32443f88c9680e7234c0978073192104be00f865f0cea1f745168651192e17b452f8c868213004c08281091462007c32f86750fce0c7409741a5960a384c596412f952e2d2456482a31c090426082801f0cbe19d43f3831d0fba13543a680130ce60b8c08485fb0eee048c10d88bd0dc224641b8838518b2313c27383e88213004c0828109025d056659e85ed169104be5a48609025e2b22084c013020a007c32f86750246056459e8013162a028c2fe82fd0d1e1a343f282ed0fba007c37487ed06e2148c28d810882b3004c0918b3d003e004c32f86750fba2c545b08b04820b2b7c009c0130c062aca009d1530c06004a01ec46305a1004e570803d0026007c32f86750fce0c744ef8a99037a1cba050c553018d004e01e80130ce60b8c05080cb843624cc45e40bb837a2322050c77700e7086c45e8b7905a100f6301803c80bb04c4546403d80ba007c32f86750fba1d340398a99007a2b2a039c05d0246004c00f865f0cea1f9c18e87dd09aa1d3433982e30bf61ddc10d88bd0dc224641b8838518b61b341f4405d8246017432f8ae115a62a1455b8ad705fe136c738405d8c0619cc00981230cbe0b8c64188d9117a1b842a4838500ba20b2020c66f0b25004e00980410d962b6c301887d14e9004e020801f0cbe19d43ee87bd0ce60b8c2f3852b041601cc0098949126202ec26b80cb0476028430640cb934a21fc4a0401380e6007c32f86750fba1ef4295820b0bce0104185867305c6032c00981591ce2135c32f86750fce0c743ee8a4d014206940de887f020906964e58ca5138d004e32f86750fba1ef4295820b0bce415405d81a50025032e039801f0cbe19d43ee85e70082032a0acc8e10a5e13c4050c0a10a61032e4e68ab710a62b4a039c01f0cbe179c020830b0a3e124c065894902b224c4738865f0cea1f9c18e87dd0e9a24bc4a38e2909be01ca0acc65f0cea1f9c18e87dd0e9a19444a083051c5225f405d8a5f00e5032e301801f00822b844ef81d71595010602086cb0c06048c02080cb0616147c00f865f0cea1f743e283d91a26247c0ac8c748083032c00f865f0cea1f743e28123008208ec3cf860c8477197c4a786d71299010600f80cb0cbe19d43ee87bd0a56082c33982e302460b4416086030bce197c33a87dd0f8a004c3cc8b690f3e) (ReplayFast.packedGroup 6 0x3c03a82ef021e0234007807900ea01542778d9b043e0b3425081fd212242bc1d281410d42036e20f87d680eb003c03c811f0e0a122417786a50e0a18fc357868509de19143508075074a036c06441ad80ae388a0b0d191035901e6007807905a20b1417788a302c22de41c188f7019211c45c2416180f223dc00782d10c9a1b3c23884a50d3a192c2c186fc81db041c1d2816080f3003c03c8215011a173c07685c7042e1bec1c3847106cd03b60768217186a0bbc4514215801e023412182150af6085c2bc8387072610741b3c8a3015a104a121c00f042a154c121905b2181090e10a8217001e049412185770f8e0a142668af284871b3c1928248842b0a9c38d410f842e03be1c388a2811b003c04682d10c8e03bc08786af09de2f742e5873b0b8d06a62a781a906a9043e16882c505de228c47b85cf016203b4064838300d503be007808d05a2191c07786af09de2f7408740ef801e023416880ef0bf6043a0d4c89502f209c2087c8f701f717442cf40798ce6003c1958079000503be16882c50c82191c3268e0f01de09cc0bc8e4703220d32077c2d1058a049432586470566090c739810f07f6085431785d0811b03bc046821b0b9642bc2e340ef811a084c10d800f0b9603b471180ad08e217f407d40ed9b0a03b407740fb89ea145a077cde303861454822408d801e03bc07d821904260234451836704921c1207dc0ef001e03ec00782130432023445183670492129436780d70d3642ac1aa40fb8426086404682490ab2086c166909123fe1682077c403043606a4077869901f60a9c2e885a0873b1f9c57941df88b2117c4cc40ef8426003c0ef86af0e0e0d541a787a5010e03bc1c188a283bf084c10d800f054e174420e82a7043602b429187ce8353100c10d800f086a1a6434e85fd0a9e0d540d481df0a761c141ce85d120b5077e10c821303be02e461c4435801e10d438386450e0910d620182190426003c3e38435010e092425286cf0d36259a21ac21b054e17443f88435078a1f9a3e3c00f08e213d47048c388807084c10d800f04da0acc3f687d9074a05043838403083a086c3eb441d88e2107428bc3830ed2228a201c00f0fb20e940a091910fe211c471b87f503da100c19f85171bc61f1a3fac3a50a2a26a480447f189ea10ca3f6c21b0ba20a9e35682a68f8f2f8462187c7193a141c64d4427929e0ddc4aa413d9c6e3d240a4813d12a2253c213895c8faf02b4064405d950201744a147719efe3b640a48f488e770b8473d87d68dfb1ce406446d1848645041a946cb80a6321235fcead1f320f047cb462180a60e7a221ca93152e271c35f8a8a86bb0c1c1ae441391be236c4598897106a1dc446e4373997a2ac21a0ceb11f5e0f047d943139fda3cec16b8fa2801f1fcc007430b86e619da007c00f06560d0447b865d06163b64001895915622c8c4fb81490da10c2e007834111ee1974115832b0ba2000c209830b1b7225bc5d9862086171d2c3f282ed0fba135418585d10886290c08381d50bc60c4c2efc3071bd1104e1a088f70ba2173c2a9822b0266104c1a088f70ba2173c2a98133001e0cac001865d0e961f743f284d505da110e185837107d2290c4d18cfd19ba34321a0c00f0682177c007822b065616a422185d1043636e40018bb312de1d2c6f487dd0fb613543cb8313060e24fa221c5df0d5e003c11582e10d0a18fc320863d2122086c2bb85790c1a14e40dd82850885177e00785df068336141a0865d803e2d2a2efc2cf0bbd18864768de88bbf003c2ef8af30ba215e43fc82850bb604241a645df801e0b8435686851c6e18fc320863d2122014409380cb0af200bc30690ab033a1fe48a188b70cba2642221ccb5146a329c1f38c46886b100c582442789d238c20edc301173106be21a80d681f747fc878834e801f1fcc007406b88e202b2007c1db119a1bf400f800f045606bc0358413035e1bf400f800f03b6233407d806b9f3a334481782291f6e40ec6f1806a882736e47084341859e401a0edc341001e1bf4115852303b60e6405a8401883e02b20edc6fd001e076a1a0c6fd003e003c29186590682378a1f7c02f003a049a1a0c6750fba13541b88731111238dc1f4899f1e91076e6f18522835f0b3c00786fd0337007c803400f8dfa19cc720822b033636e400785cf0aa623340d7844283a71abc2a38541079638e42278e3f06a506be09985fb0d42383c07780f318ca109a0cdc6fd1c8219cc2e7800f0336007c0d78673020e07542f1892d104237a20d7c01f0e961f7426a8371035e1a2c1f48446835f1d2c1b88651035e180c4f241af8fba13543ef83e9035d019e1658066835f23fc131419b8aa604cc07dc3710dfa007c3a587dd02d6135432c842f07d22c3c07d81af080217940cd41af8c42291a0cdc47b10b6315207dc9a9131643b44d2400f859e1bf472086730b9e154c466822b019606cc00782d10a621fb4326864100a6012c08386990d3a03ec494854703b61b943fa8e650a9d03ee34c82d10c8208ac07d8dff06aa1fe454340fb8fe21b2c1a8400f8dfa3904065822b001e36e4221400f801e1bf4720821d119a067485580fb032244fc093803b005e35e40cd4191817e0d0207dc871001f03ec37e8e41043a233406581b31c6e07b41aa834d0d5e43c40d785df001e049c0178d790321)) (q (ReplayFast.packedGroup 6 0x4220abc4a50d3a160a09ec125023e006c165809d05c201e433788570d2e241a08ec2cb013a0b8400d86990d26042623881091c22041c2c2802580ae0092084c487023e04943e585cf00f21ac42bf40798b9e1f5a002c353236a006c1958079119a384402a8005009602ac126801d06b61664099401d9e7e3b1c7d58fdd003a3dd2002ce11236a006c195800502060d6c2cc858082073cfc7638fab1fba3dd46d6801d9f2a09fc0a48316800b0b841158e11119a46d4165809d00360cac00285990266173c2388877003a08b41198dff15122a2c6ca8a86800b17341ad85871e7e3b1c7d58fdd1eea36b40a4800480f30d4c03c90f5014d01e6092811f0036121c1a991b505960274170832b02ae1f2c2e7847102d201e203ec3fd023901e602e84ff0b6a2d32035c29b03e1017676c8f491efe3c947ae814902e5006e3f9801a807306dc081401b8006006c17086ad213a23dc34280011c6e18ec01c85770e16062485088ba8073006c17082a70b96427200dc003021201ac27c80390002006c1c287c90dc1006e00180390002006c80380c90a2a381c03c85bd0d9900e6167800300d613e400d80390002046c02e87c90d81017608480390006006c08d8e37000208ac03584f9019202b4210841f0e1a0c8c0c685d71ad6084201cc0030212006c035809d007217e44fd40398006048c00d806b074a3b647ce8039065638dc09e8f7f068a061c6b5805c80d7079c001810900ea048c00d807d045615ec663806b2176050c0cd818a83cf0b3c03e418b88e20d3203ec003021201d400d876d0552000c00d812300d601f203ac1230731006e08480030036000403a84f90ba215e41c287c9147d01d600d8003000211c40c5894b00ea40020c5c01b000604242e8857900a6048c85d8d4f0eae050c2ba800104560dc40f68189112a175c5b981b31bfe16a40c5401b8212000c2e881230aea08ac663807d000604242e885750456331c00d84f90af2174c04e83850022046c09c83490abe173c1a0836903cd0d066b584f9009e0c363868e0283d30f047e4408d9da607ac7e6401b821217442ba8003024608ac663807d0006174409181090aea08ac66384710af2157c2e7832b00360d1c115858702420b2c2ec859d0d7e0d040f4808c8317062c3a586051769062e2268a808037000c2e88123045604242ba869f198e353c2bc85a906e2062c00d8e0d16e5006e26b8bb3003630246f4844d0d75042614e810900060c340008e3705de1b840178a170f82015c0cd834d869a264a186c29d0212000c04e82cf0b0209562ab8555002101be75e90011f1e3efc7898fa104aa01ba084c003024604246d8830d00f90d366588be903ee2f62186c28502130a74001810909e61abc1158db905772f74154c4f303b2074a084c29d0576000c23885f909f21f2437a86e10bb60424154834d030e10ca15dc471053a17e41678106855f015c06440258a460092154c70d08e200bc20b83f30646203a14ec5d10487378c0644211874a0172012c471004907de6668ca308ba32e206cc4f709f20e6203ecaf715d22bb45e38ae680071fcc00140558da2064489f401b961225741e48b4a801f1e7c4ae400383ee006c001800f00aa01f417080c901b20e4c0ff801f15ed00ee01d911b1c72151a0ffccc1023907de00d800300aa0b8400785a903262bdc4e78ae9129626ec576401b800601f402a82e103ee006c10b80c880370154016801b013a0b8440e80c883ef01f4007805505c2174410b8287000610242e7883b198216a45438af7139e0d74574411d95ca2a1c57b89cf09d6177a001c00f00aa01f4016814305c2000c10b81f70ba20e940a0811d093613d4056841f016a35c42e9819d02574074095830c823b0154170807d0006085c2e88de28007003c02a807d005a050c1708003094607fc10880f3023a126c1d2841f0282174c13c805c823b000c10880f303fe003c03e802d028603641c983cb023a01767928fe71f3a3d2412c805c842302b40ffc00f00aa01f400184a309420b842e885cf0abe15d41c9819308e2079a0c9c2e10325079e2c382c503ce00b400d809d065608ac35f82bb0ba616741a0808d90661c948dd829d0e7a084401c82ae8007378c03e801b00aa0b8400785d10b9e20ec14380ab000602340ff8285079637fc540852f0551023602a82e1020e1a7400784a50ba2173c2b7863f0b4d01f603e808d001e015404e82e1023e0e5c064408d80aa0b3c046410f98ea26f460f884b1a5d02360078055013a228c007805500fa023412182e1021e0e940a082cb0ce20daa121c00f024a003c02a809d023e01f404682e1021e0e940a08033070602b4079847109461ba435085a1241a085613885fe834b0ec40d2411d803e000a087c07d001e01541c3809d1145023604e82e101de174203ec055013a0b84007808d023e043c0fe80c900aa003c04e807d0d9e043c02a800f013a023408f81fd0239077e0ef89de83fb049440e41df8ca22cbc52f8aca823b01f400784a50d3a04720d3c3190586069a08ec05505c2003c382847101d9043e007808d00aa027417081070d3a0472046c2cf00a9000e19583c7000501563f9805480f31d54703407583be26dc22d899480ab0154007808d05de0b4403a8b7900f213bc32386a1058a228c1c185fe80eb01e4007865b00ab) (ReplayFast.packedGroup 6 0x32402a902a8053173c49684711c22015c01d80cb0291009600d866f003a0014708803b117a154c1778c850c620144025864f0316041c2a78179061237fc04b401d803a19045a8801a803b11c400282d1003a086c1d285d101920154821401d800a0b4408f812500360bbc42b85cf08e2007435283870359001611580050036009401480b500721abc0ec84f90a8e15040b98513006d00e60128005005202d4357888500721abc0ec84f90a8e109401bc6d506461de2014c09d0052009400d82e1000a04e41a48037072a0d1c19e85f9094e0cac08d82cf03ae1ac42e7866f00c201d40c2841b0b9e161c04f85a7241a01c41ce86bf03d607a404640719fb23da47f08fe31fbe06541418070813f3acc7608ea71d4a3b347688ed30502020402f843b06be1bcc1da407589f210c40c68617022612ea030c4f908420c3201bc2cf03a900a6012800505c2174401483470e4603240f98451015900a603082e1004a00141d285d100363f9c2e883a51db2048c0b882cf059613b47ce80290cde032411480ad1f6e108401b8f2480c30b8414e4025800a00941a28347013e006c170809d000a0184238811b02460484165839b0816173c02e406180360b8404e8005004a0d14030811b02420b3c40e85cf020e010434e80a9031a044c08c84ba80c3001403a8005004a01841a28347013f13cc035c5470a8203fc032c44f08e9018600d800517a60b8401dc5d1021100960028025007613cc35782ba80770b3c01d8025000a0274170801b0246353c85d812105961d5c358887708e2173c056809f07fa2bcc0d9811c807700140128123013a0b8400d811b02420b3c165881d0d62205c2c185cf0d3a1f2c23e80611b62001444281d9007501862388061030e173c33782850b4e48346ff8b810c062dfa030cb5f08e21a642d4832b06a6441c8da82851296209c5b8808d00ca365c0fb403b823604844184025800a0b84091803b1b6201ac012403b800a11c40ec84f30d5e22147248540800b006c00283390076191431d8059800e164c0178e268077006c02c803b00c217e416780ec80c3001401d80610326016417087d68327107c5eb406180760164002809d003601840eb8a171b7230ec73c848f232218f42cc8e27031e260c4034173884a108c2e9411da07e17747e8410385261cb201dc059013a0b8400d81730206064c164821d042e086c08e803a8327040c0c9817300b20b8400d80ed0bf60b2c70880a10075040e0c9817300b2001400d81030d3a03b410d83ca81db03b42bf419380b2006c0b982cf031703b42c0418988e21f5a0b9c059000a0b84030839909461f5c081c6e908e1018602c82e10485016604e82e100360184164805880c301ac04e82e100360b2c0b988cd00c201ac00d82e1000a0d1c16581731c220d142d485cf020e20ec2f1869d0796151c142810282e702842e741698cde25b2002c2cf0009056e1d2814082932bdc5788ae515ea2084631413d842e04762a98876821311c4012403b815a00ea00ecd9b0039040e57b89cf10420ab4576405980d6087410b857300b1036e4ab861112b101ae17085d0804b0e64012405990ee173a01dcaf70b6a07fa00ec5cd08e20aba002c01b000a007401d8db90bf20a1c322863b0c8623342c18395024e042c31c80071be2056a01dc2cb003a0164002809d003600ec08085990b0215fc03c8e110d2a125402ec0ad1c4500ee00d8005003a016416586af013a0d4c8da85990a2216042bf820d0ffa38443e686950d3a125401d806b00ba0b8432e85b50e5e1c845a3405d8656017204bca8f1516271c540882105422a0a02cc0050036007402c88cd05c2173c2a9866f1c22160c41d86950d3a32140d981d3009606ec0808079050a37fc5be8b7b16b20f9c4f340598036064c6a6401d800a0b842e883a502821abc00e906b016a006c02c88cd012e450c06481b3041e110a04bc4f1074a1744357832b06a615042a391b50a26109488d805c80b302d4170801b01b6353200ec2e10ba20014357801b00b223341cc801d0202032402b8079846212ea00ec39906560d4c36891b506b6007202cc2cb05c217441d28141000a1abc04e801b0656047c04b886f09de31ac6a688570076445403c80f30462017200ec103003a012c12680aa800b0274170801b000a016414388cd045601862fc81d5070a0e542318033021616641fc806081db192431e896c80b30b8419580590d320cf41a485d1074a042476c8fe71f3a07ac0648fd1241a04ac88a810b0e1a049c02980ec82130b8400d811f0ba20324056870d027e421425d407d8bce179459f405980b2014c03e8127005e0e7a03ec00500b20b842e883a50282036c2b4405985c201640ce85d1055d0166170805906a646d42e883a5019240bc7bf8ed91e9205242134059800a006c24386ce80ab015422c845f160d015659c845b15fd001608e80052156111444a810103220cec170832b00fa2334708805500b22dcc0e38dff15162a445448dc3150d01661ad8ec71e3236b4814900b1e7e3f747d5805900fe0a2c0cf82d7087a2a845518aab156a065c556407d823a00148558445112a0cec165809d05c2006c243811f024a04f43588b7302ae397c08487cb0bc615d4056807c8213047400290ab0676006c2438445027a047c04e81250d62055c72f82cb05c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee42d6801b1bd206220b9c1410ce205cc0bcc1251b521ac4002838d0b061a5434c864f0322092443081b91bf6441c0bc41419c86068c0a181410b9216b40c585ad0cb206520a0cda90d5e068c09284ef03fe13bc2e485ad028236aa0d1c1a302e705cc0c441a39b52001409282a5071a1ac42c185e31042062432886590cee210c33a87df034a18041d14159817a36420a7c087029d01f603e8158829f37fc70d40f18bf623340a781a301e1053e4668b73029e029e0f180a6829f09cc13885fb0096053a106c08b010e02e40628d2883ff03fc3f941f38bf207cc2bf41fd946616520fbcb4d168e16cc57b41f38e3e173a0f5ccff0262300a0c9cabd15861ecc55d408f8cf2351a02dc1eb00b610bc3a58de90fba0c0426a89d30f12275202dc5e5085e1d2c3ee84d500b6293c3c48a6080b713542fc805b011e1e244d7408f89aa0d8434687890326350410d81bf011e383a02dcd0d1a0a016c4d141eb95821d2c3ee84d50f122af20f4cc6f143a11ec4be41e78cbe0b0c3b541d799e617cc6b241d588ba28620e9c0730b9e1b620e8c1d114ca137452241d189d6137c67141c78b8209f20dbc5c10b3d06be2f885ed152506b660587d1141506a61138aca832f065c5a58b47156a2b345938b19169a1544161847f0caa35b2065c2e30195067e114853306c9067615883450916151a0cdc2d10426228a0cbc1971816199461341978cce19a469a4195847626cc0714193973a1e242234161969a2a6c0b08b18829305246a58c7702ba29da0c8c53703e20a6c0bc418b801e2c2454d850313c103fe8db80ff2131062602a8a9b1662278426f8b31169627845938ab5159a134c584417983220d4a0b9c23b1766007c410830a822b16e41324101820204520b3cd25026226c20b0c5f1048a34d43008d38827b13bc09e8cac82bf2fd4378415b8caa269c32a8d091a3a1d1c66b83e51bb105266ac8d4b1a6226fc3d08c2080cb05246d0806501f505264f180d11a8904f66d080fa823b152427484db14c504566ab85f1174100de5fe84e717e100a6014803682131acc24b4023838a008a083cc77137e30845dc8d3082070fbc31041018bea17b45d140ff88de151a07dc92903ba151a077c12500f1015e02b900a805300a42f6896481db01942a040eb81d60c6418a8c2e81d72eec1878bce81931d043bf40c78b1616247d240b1911a0c643058c3281530ee40af9029077e408a050ce7504e5027e5e8830f062a2ef204ec8a50472231204bcc6102ce2e5a048d01d1fb23e9c80c80eb202102362b185ba80f309244a240758a3a1512038c64b0c9a2de40ab406f8382261a02bcec1077a4042028ca5318ba2e4c66b8d090e8e02440ae8eda80830dfc1ed403792d200a62f885f51379006e66488ed0c0227ba005ce4704e100163f9800b000a000400d401d947e084c008401b803a1ab400d8005046d0076177800b000a0074370801b0c62010401787c1000a006c01480ad006d0106177800b000a0074370801b0c62173c014c02f00810076002801b00521c6a005c0050036002c2d1801d0c8e0b440378005003a191c168805100161abc00d85a302c21cfc02b82170eca027c31d8645212e12e2037c21b00ad007600586af000a006c2d1801d00f241ac10d85d1074a01bc1aa80c9020201c403a406f800a006c00585a3003a01e410d85d10d5e41ac1368707073202340378350811b001400d85a30a721f5a03cc00500160274357835502020bbc00e801b059a01440468db9042e04f404f8e1100f2025a04fc0ef1a99027600e82ef0016001400d82cd00a2027414a833f057203fc04f87e11b7204f47088096813f1abc2778566813b007402882cd05de002c357800500360d44080808d1b7204f41e580970af61c1c70840978b46173c0d6408d8b4617443f080c900e312d4056406f81920ca41e2401d80161abc00282d100de41ac00e8355112a06a413c401d80161abc037906b000a006c2d18071067e007406580050ba20e9403ac3990d8901be00282d10c82193400586af003601d4037835480eb001400586af0fc601c600282d10c82193400586af00360d44037c10109710076277806a80170014005801c80c31a5c34a80071cbe06ba02bc5d102b50076002801b0052007202ac2990eb2287a01cca771a9631dc5b28c20803b0bbc01c85cf003a001402b81d7021600dc056819d00a900de2e7803680af0bbc01c85cf000a074201cc01b0072001403082d100a2233402b4061803619bc08a40578cde1fa44b64039800a007401c82ef0b9e047c0eb8005003a00e4064811f0b9e02b40ce870d027e01560f680da807728a4168403989ea006c243866f007207ec01d85d10b3e031c0928559043e17f43b4403b859a028201cc2d1050e03ea00ec00500360074014c6ad046d0096238835b00aa40a200ec01d0052009201bc3fd200d00962e78471000a00dc05883c30049007600e801b0072154c01d8051059a085c10d876510ed00ee00d866f003a0014168864d020600e401482c50abe11c470885310196012c68f873900dd00e601d80298052173c00e80050036049408f803901621d943588057059a2de40fe40578b9e02c43b2848705a21a941c390c0807300a42e781888053047c4b1801a804b24b40a4401d803a00140128028806f11c41d2839906b6) (ReplayFast.packedGroup 6 0x1c466184d7000a11ac60883190e9e13ec37241078e961f743a689cb020e277442389c8820f27c430189f280e31d2c3ee874d00e2137c6078de90bce2d9a03cc07909b2137c53640799a861394531405b8abe041c0a481430416056c346855f020e01e432986590e9641c43ee854d00b5056e2af8143041601e40af815b11d5057e2af845282b7050c105871907d5041e00f8143041617cc03c86590e9606843f2854d05da0fac4ee87ab18da25ec0ea8c7c81e3141452a407982b60524009800502b6050c32881070426086422980f100f222ac471883716ca22d2078c15b0286082c229865920e218d42a68cd301e22902083c143020e13bc10589b30e961f743de83b306e21c143228daa820f056c328874b0fbe057c34781070901057e0a1820b13662934475415b8026007c0ad865f000a17cc0a1820b0ca2068433a854d0fba1ef41d9837106f22f9c47588ed042608640af8d4d00f2240c487883903b623020afca4f060231620adc0050be6050c105816f11d62fb410982190be619643a581a10fba15343de88ad076601e41bc8c008097012c04941498b6e2c1a0a1c0030025023e04780048283086c3b6401589120052096c12d0dfd04ce34986970a2a151c2358d89000e11a4262410d8b820a3a078c4e90fdd023e35788e680c70cac0e0401b8cc21c42001c01f0036023c09180030c06018a001c01b011e000c09180ca8007001409180190e961f743de800301e210b43018441021a04cc7378bf718a2212c66c413398b6300c0f5831903cd04363c98db110f6091c23483090a261dba078c1230032114c32c86251a361b5c67a40cb966e2c140e68b14811f0064229874b0fba1f7c328808f0032114c0ef408f8c060692031c659162e1b5c58340378cb231a433c8c5a8037007c00d874b0fb6418400c8b3f0c06355460e8c730196351a00dc01b00322c0200dc019003600dc0918063158a1eac3018a7280c729d43d58c74806f006c00c80370c4a050460f40378036006401b80630c0629d2031c7ab158900de32c808f1a21006e00c84528007007c0998003006e2d7c00c86590036018c17f8192806f000c5af80191526006c17f8ac4800719cc17780370246000a01bc019136600dc03180f1021a1894583410d803203c43a587dd0f7a26cc0a1810d02920eca0a1c4e70285043600c80f10e961f741b189b300360974086814986f2050e3128b16821b104422a8db081e31d2c3ee8659149a006c39a88ff0dae2742031ca8900c62a2a01bc019152603c41778019021a050c01b814190f60c640a0414385de03c408680191bd20bfc0a0c62518e904ce1778123021b19cc001410793a2283454440f1803226ca02dc3eb148238ac627404b8096016a06ac3cd0a7902ae1c680aa81970c6470540ab8b823342053c0b102fa0ea43b940978362035200cc01900721db43bb8255002604cc00281c7079a36c4091838b06e2007c5af809680b7029c0504039803e19cc00c80ab104a17ec09986490c7a154c2ab86430196383c025881701e236e4064865921aa1f9417687dd09aa042c3c4803909f612dc02d850e807300e40f483ff06ae30a2055c0190026001403988cd0bf60e441c580a11c1e0ebc0f740978e961f7426a83e90191006632c801f003219d43ee84d50e9a048c028878900e32aa45968a8f108e2b02028caa515162af44238b148073180c30489c11ab643a453c4019803219cc00f8003050e004c002880303e6190c6dc8821085e37a451d8609146d006617780128007000c00c8821007226cc3cd40398d16135c5268bef0baa0dc45f581c90745006e32c874b0cee1f740288c0f05e90066001801302820014243838d023e2fac6a6815700e218f40bc400f976637a2001c01b0032003c00180550dbe0c44319828905d200e416080550dbe0c44319828905d20a5c1018da7034606b418c82dd020e266c1f180968073287c62e87d118c1003e00c801b00060b14326800f000a251418880550072194c0a4403998f60a241768039143e25fc6308cdd18e1003e00d8003058e2f7c190814305c6003a00cc01b003218cc02a800302e600140db81968033006c001801902e5014654985f71601006e00d818b0006006c00980050c9a0b144a286590311006e00180130282006632582c7058a001436e864d02ad000e001801b02ce36a40ca80190156042c67b8005021a18cc02a802f02c217046688371045a01440ad815e80a301444d341618c6601540b041678282006e08f80038036059c0c881270006065618886df0c660154131878f0329068e4d38d010b6230120cac9e1164e1f4458c40038f52000c0b9419182ce006c0938da9000a2fec0c5ca4d136620843cd417386420b8c15b8172831326cc41087b90f3105ce5088bdf1fa5059e0b9818900aa0c44566803983a200e453b8a6514162974522865306321fea01ccda70072194c133874302ce302c5cc8c1282cf0b0c18c84c102ce0b7201cc0391842352c3ea862b063205742674189803605cc6d48125044600140c48821136619643cd816f17de130c42182c30b6e19d43ee87db0e9a1d0c17982db046a088410480ef0f71062641089b30f3605bc18c84c282e7006c6d480050d460b42007c00f1e6d05065d98659003e038e52680e282772974630813b1815006e0b981411366)) (q (ReplayFast.packedGroup 6 0x494111864f00d6015c00287f30cd6047c09282230c9e12844848065014a11c42128be30322483446a40a58cd6047c09282230fe6193c250828480cb27fc1424057800a0b8c00582cb059e19fc025866b023e0494111864f00d6242424f8057023e0494111864f093e12843f98005014a15042a3806517c610941298191019e06e2032c64f093e001403240a5880e15b414280b701fa08fc0dc819080af001470e805680d700140b98909093e04940028065027a2f8c70e80a5150e05f41908e0080970014171867f001638dc16782cb009501762768e3700b9015e035856d211d012e2df866b09da1fcc002804b03c205cc064832100ae09440b181bf0211036606986ee809716fc33584ed119a1fcc00280d9009613c484a869f056e06cc14280a7884a0642025c4ed0fe6001403288cd0d3a029c142889f0096064a06cc8cd000a05f419080c509e2425415b8a870366377a062c66b09da0172053c2b70d3a012a005c00500161fcc1908153014e05d2005c00b000a1dd2045c0c50172022c15e814e8197263c49a898b12e226044c683150e6d03267ba8f79077a3a9a046ca91151a2a045428375150501b618a822480bb252c5508ae906b604c479f400b80da002c02e8df90b960014171808d01b20b2c09184ed073219ec2008700811b036400282e3059638dc09184ed073219ec38087231c3a02344a540ada41a14dc138408d950e172c57a8aa1159e2ba42d782a3144501b6167800b1c4601b402e40778d5641aa036cdf90b9600141718e370206128c05680f300ee032c046806d08e2165420f8278811b172c6fc80ad011a001435586ed0a822f8c227849b00d6032411f40cb8b9637e405681030946023415b80cb00da1c340f883270255032e15b85cb1bf202b404686ab0dda150420f844f093611d4064c2291b7a04aa03bc1e1080e14e420f80768163032c56d40938ca61954588408d887e16bc5a2404f864214540f081c302fa013c7c9900d011a407a02ec00b059e1fcc2e58de3000a014e190817d203a402c7c8875b1d81013e7bb8f611d521d6c7c0400b8016048c049800505c60b3c08d805302821b046fc8e23015a013c02e405380a60b2c33e867f0272176202ec2b71a9e06cc6ff86c68017024c6fc800505c60b3c029805d0bf602c4093811101921bdc355867b1c4602b403680f30b2a002a064c05302f102c636c84a30cfe2f7202ec093059e0dc400282e3056e017407980b10d5619fc3e0802d023e23840d980f71bfe0322058c0b11c2217e447940b1800a0e4c251806508e1017600280931bf20b8c058867f00b902c602982cf000a0b8c0588e110bf21bdc0bcc67d0ae23212058c005056e37e41c984a31c861a7c48980ad150e04f428a81c304d5024e00282e3059e1fcc0c580930272046c0908817056e05e437c8e230642015c15a877301620ea478e8f9704b23f7a049c00505c60b3c0c587f303120eec0bc867d08e20a1c2fc88cd0d3e108c04982b70329062e34c867f0b090626167800505c61aac1dd867d02f2062c0c4889f0bf62dcc13b82910b290626355818b000a06243f982b71c860656711819387de124442e81918642015c6ff82b4831717e4834418989de189c03241798fe60a14711417392962bb45508acf15720dd457440c981922f045cf8609173505be1fa8da4813b0274495416795260a8c59f406d817e034c23c80a900da02b2049c5fb012503c628080f082c31b0c1eb415f8a02436c3c4408783f6021a0adc6eb21b21e2208ed0cd0f1104568748a7e820f06f452b40f7947617c42f28a9681bb037458784db1651037626c8d9881972b4c1bb8ace814317b42fa8a9881332e944b581bf13e902262f68114810f081405040598116021c13a40518abe0fb41d9854b0bda075a017c0130023007c01b8011000630fc01b81230022000c105874b0fba1ef429580ca803b076435782cf0c19004601b80510e961f9417687dd0f7a052409180dd003a06ec02c834b1ad61fac10582130432022c2958011005e0b4c22a861b0a5a2cda02cc0a30bfa13e439190790e021e9402c401d8292028c27c8005031a022408980f70d26026400e837d086e185c25d40f78bfa13e4380811c81bb001405185fd049a13e41db832b02e203dc408822b020e1a7c1a485d706863c4c75e8fd501ba3faa0a4c0a30bfa0014357906b03b2286c28d411d8e4641e48e5800706f612f2083c22b014609340b880991c6e3af478981ed07ed03de7498099200d014601b800500a21abc0ec87be80a300dc091874b0fba1d3402880f71246138445c40518e961f743a680510fba041c08e844b0c062b2208ec4e10c062cda083c603152d037614080dc813317f427c85d3059e35aa01bc037002501e6171819a80e340542cb8fa8806f007c01b405b88d613c41c48cad0e0a151c1b69143031d00de02d80710cb202643988371000a00dc08385090e961f7430185e70ca6047403c86cd1c5607a208eca0914b62502083c6af20da1c1201bc0990c06041c3a587dd0bce194c08e8e2b006d041e04c860313bd026602d807113ba0dcc002874b0fba1964357906b20da02643a4810702ba19e462c41079aa2319c68284e902a101c608380710c062a62083ca9700e3041c3a587dd0e6a137c0388603165d01c6083874b0fba1cd426f830700b6) (ReplayFast.packedGroup 6 0x1a242d488f70416011424980cb019e14ac6ad40cf892603743e182e90e2d032e3568689000a171434286410c76000403b87e0808b15ac26a87b109c21414387852706120112064ca8905462b42008cb5300222d52062c65308c90226044839c817f17b401a40918bf20e2c04840bd8cd616fc86340bb806a180c4ac40b78c1200d2031c1c500c500d600e8ae1006a2aca00ec01d169a2eac59282e11566256c71b8db6803b2acc35b87db20c22cbc00e8b391c160c6456540b390060432037c30300dd02861a3819c80df17c413040398cd204d200ecab3003a2b8401ac03512b500760378b4d0072004459f801900c20072037c03905c2000201cc95b13be1abc443803917560b840378005168a42bc47b8685156638dc2d485c50416051c31f80b71ca22cfc58b854b00621d2454c80a119922c1c1d684eb02fd00e65a680b3169a1adc01c87dd0c0e077a059c037167d00d601a80b3162d00d601a81c5167206f44ef84f303760cac05e86ab0a8213ec59785a510e61ffa059c035037a031201ac035167202ec58b80b3019100d601a84fb18f20bf45654035819602fc5928035169a1c74565403589e619b435580350a81032e59780bf164a277c490875d09aa032c3c48b1681970cac43786ab0179032640280c58246277a060c6c90c6e1e3205fcacb1bce437461b40bd80262d3205dc3150cc6124c59c80dd038a02cc38a40b797560014170806f164a38dc5a2819f026219a405b8789165d02de23f87910f160b643cb84ad095e13ec2828b39215e184c79785a90b8a2c1c2c887f7167d02b605686828167140459740ad9b4638cc00540a7800a004a012c3890a1211ac02d8025198a450c63240a58b6a07da01ec3070079026e2df827c813336346bf40478b8a011a048c46b03ca05541eb403d89d617dc1314031824a03bc018821300790236120808b8c1201263018b42808f19b4023810b1c59011e71980b30d32022c023859900ca01242be404781661a64045808d008e426405e813e811b16142bf8391009202e4358408b9c6619b405986990d26022c1ed839107160f7422784770172019436e86b1096207ec2bf408b87b60e040598699100e12ec2bf87670d4901d6103802f113501be17082a6807f00fc4c4405d80ba01ba035c80b064500d625984bb091e00d2031cbc911f5018610d801880af059c56d404d9dba0b5c77c40258d321e12004c3311fb23fac01282cf05c601340dd833106a61a6c0aa818d02e2003407c80bf126e1abc1958f911e2e002422b86e305563e9c80c80e903e2406c49281190f4d01360dd8feb004a0b8c19883530d32055416782790d5e3e4478b8fd904b2026401b803913da06fc5d04025804a3faa022c1bb11e9009602285a9004a19ac0aa81bb0d021a6c35586ad063e01340c64045804a40742e187f2804b018c0dd87f3008a003419880bf01f207c40358057004a19b433e89251a7e0242012c0630fe60554022806b00ae048c00680f90182018449b868100ca0092035c15500c606ec08d8ded0d36380a032d0ad0975018e03181bb00ca38cc0068ded018203e403a406580c606ec35584670a8e13bc844867d00ca01146428599004901960dd86ab08ce151c27782be80c706ec47a831e80bb24f403181bf191900fe46481bf0176323a012c0251c6e0b3c165867f0cfa002c2e182e1076e00fc00683d1017e07c402e405789e603fa01fc03f0b86036a01fc3210b8a170c2d48057007e0194394886280cb0c840c3880100ca1c8c3948e01011901961d08160807f16a42e185c500ae05c428f806506421ca47b88ec11e7a00fc5b840658642061c03287291c021b1a032c187076e1c8c05683a100b9015e19083b70a6e0adc39183a100ae219a02ec3210e52219a029c2df135500963c088cd07de0b3c33e800b0b8a170c17080250aba1c22012c8cd07de00942ae86ca804b014c190872903c20092029c5a90642233411483d708d6014c02bc7730f5a027c2a5840501d5014e1db88668017002c3f9822a809f10942a3404b951a2b541518b24804b097c7b8400b8096048c3f982cf05960014171800b0cd6009434086990d7a13b46f18052804b0014171800b0096048c3f98e37059e0b2c33585bf0cfe13b40278065004a4834142805708e21c8c053907680af19ac3f9812309da0a1490680051b9201ac3918425241a0642012c065024619ac2df84ed000a017401284f91a42015a02ec1230cd613b43f980051b920a1402e84250e46022c0d9819080cb16fc2d4800500ca48342cd81730cd6193c09184ed1b9201ac3918a87013610946ff409b89e6185429e818706da063a035c06b0bfe13cc1388187013603b2035c4f3144a061c10a4065800a05cc335800500ca1c8c543806b08aa05f457a8761159d022e2ad88d480d7048c254805680cb048c062405d9b9217fc3358005041a015e3da85a6809f012c091800505c6002c33582cb0b7e13b433f87f3056e0364391804f1c760a12027c04b00160014171867f056e1c8c091866b059616fc02e404b859e001404587f3059e0b2c00282e3001619ac02586810d321aac35e80570ab2193c2508de3009d015e167800b000a0b8c33586810d321af435587f3059613b46f181e10fe638dc065877115de097c42a404b800a0b8c00582cf059619ac33f804b023e))) (q (q (ReplayFast.packedGroup 6 0x1e4012407f958630640d38d2c80e7098c13d83ab0f6201cc03f90e91416112452e407f8c063582039c1151ac501c61ff8c5e80df19ac35580ac80cb16cc1ce4059806a180c5964039837a1f443af8920800f0c543a2875d0ffe42fc3c180390666169414680e70a16001a008ca0300221e74506405181e20e9a027c0c700e1001e00384988087001c19640418e6607e201dc44f012d00de0398123006e0c94452883d122a23bc04e8702806f047c01b84890d4a02ac4d64037823e0e3409286b1006e1a940ab4037935a0e34059836e805b19542654007800e00b401b8675003e001a01bc659000d00b63ee87c5005a0f643ee800700c21d34461803b006e223a01dc08101060bfc17c82c3115d00de04080830d2100b63018880800f00dc4278007005a06f440a402d800e0c14040807f005a05ec26f8868805b0b9c3b188451242001e417888b006e001c01d802d010a01fc04183210082010c44888a7062a3f0478a88c305463f5c148920a808700b401d804106420204042807f061e3d5c0c28f148083020404288931162233c45482ff23a61d4c17584d1119500ee0168081007613ec0208893116222a417f91d323e63252020c03b09f600b4040807f0106010442486e71ba21d4433180df00de22ba020c08101060104448403b805a010c041803b00a2013c03f8f0303063d9402c88b1038a206a02cc08300a200ec02c832111520c647e24059805a0144027807f010600ec78181831eca016418780a280b3227444981c51031014601680810106014444e889311221b9c3a6875d19f22062028c0511186180c45f4051805a010c028808101060bfc17b874d0eba1d4417280df0636019402c80948147020404182ff05ee1d4406f807f00de00d204ac07f0106249c03788d080cb148419a88d70c06234202cc085010617ac2f08629052d0146028831524390146454830f114d00ee01d804f805a01640dc81b301a62022021c08100fe020c4678ac3113a1b9c3a880df00de246a016c04300fe021478f804f0642010c0168050809f202c35a803b005a010c040807f00ca3bba016c043214200b406881b1035606d44fc877b045e1452016c043039e4284042807f1b7e27e41918117023200b4327851900fe02140418eff01a625dc027887880cb1a9c774405180fe020c78186a71df9013e30c81f91df5010e02880a30086013c30188e880a3246c04080850106235c461891101ca1b9a027c081010a01fc20786030efa37dc4864043922e180c48d4007810a020c02780071b92010c1348fcb000e1aac39184f300a1016604080831ea5010e35580070e4613cc0218b8b0d560142021c043010201fc01d8eec80a3362c6c4853c800f021403f8083019a001c6da803b1b7d001e0668def014644bc0288df103de001c06980d680a30334089808501063734722813706f6392a027c6ab010a01fc041804f019a47646da8e45225e44441bd8542809f00dc6e486ab00a2019402c804f0f7e10640c089f880cb014409181211b92021403f808300ca0e641cf8419085221ac77f40658d5615d42bd8e33001639ec3414051824637242f1806500a20e7441f885910be213c18184e702c901ae1de839c80a3372435584f3010a01fc02780510302151c20a8f1e809f13cc0c3804e80cb13cc3558bf900b211ac1eb40598d5613cc090811b00b201440c084c70a81016644a884080a3020403f8eec8087021403f8f1e8083223c3318dd08077207c03540378036222a013d04b07e21caa006c00d071e0e3424381230076009c05c80c3213204fc17780510172030c0ee8027027e0b8c0f6882b006e208a01dc03b042605dc006403b97d6047c28484870286164c33689ac801b35342ea8beb0d3a1a6c00682cd0086016404a803b05c620940cd80650b920102032c485126e019204ac5d50086003434d82cf1ca6051c0b780fd07ad010e0068beb012a010c00d83db00e61722021c5d50d36003401d809517d63534284882503fa17241ef403b859e08da006c5d50d36121c021800d007608dc08f921f027e032a01dc00d05c600ea006c04317d6006c15981d30b9200341ed40438baa1a745e9850904f2010c24e83d681970b8c028c66d09710136337848c808b05145348540803b171437b401b85c2006c304801c8037006c15380451a32180c68b401b91ee082c3568689000a171434282a705de006c00080cb0b52195c31f870509de033c018874906e203544d98e4309f603640268c1b14e226e45d3882919d1013602887bb20c2013206ccc2519e629ec4e18829176101360cf86a906120d3c14f89ef0332429c0268bf309d62812026cc95009a103462640cf8d5a08dc71b401b8196011435686850c7e0a9c11b800500361d2406c8bfe80371ab406582a7046e036c1538b3509c61ab447b82a70196011411b80cf184a2ffc22e81231c6e25cc0a381ed00360bec6f040cf819e032a06cce371b6e2682067c6ad054e067c11b8e37019e36dc4e140cf88ba138c282851506260c2400d4045808a032e3568237054e2c82022c4930d5a1a242d482a708fe001447b85c5041601140678d5d1aca032c0eb80d919e5033e15380cf0d5a1a2400285c51675033e35682a70d1216a447b820b08fe08dc2f680cf01b2036e5f98e371b6e265a06cc379101a0cba067c6ad054e) (ReplayFast.packedGroup 6 0x26e04d800c8097006c02540e580363122071c01b1af5011e023800c80af006c02b40b1803602c203bc0770019014e00d805281bf006c43240db8036042206cc01b01f5035e00d80ea8043006c01040d592160032069c01b0f59034600d8772819f006c18f40cd80360b7a065d0c700190326719800c818f006c6ea409f8036027a061cda30019030611e800c817f1a0400640b58cfe0032059c6ab001902be33d800c815b19b400640ab8cd60032054c01b15b5029e00d8850814b006c56a40a380362b4a050c01b15a1027600d81e08133006c56f40978b7e003204ac5c30019023e00d82b6811b006c56c408b80362b72043c5c50019021600d8a848107006c55b404184020102040c2cf00a900460068e33002101fe00d832080f3003c03ac00b00a901ce00d80ae80e3006c54f403180362b4c0188071161e2f6c5524071954a006c00680710ca62b4c18a8031094e0c1402a800b017606f405f8c7908c213ec3098a4c80e300345888035017a1824589401d801a17ec35580550016086c00e40318062137c02c4031954a02ec0388b11006a2c2c00d800d15a60c1418a8609162616fc7198b0f1142008e018802280e3006c569865301762a940de80bf15c501b654585f5162101ae0e2806582b60162030c60915b90016002832080ab015402ec01b0e51015600d805480b7402c808806b1d81006e00d800c80ab0c847f5404f951a2a2c0278a8080a30714555402b801a26cc00d804b00ae194c01583cf0c1228aa015c00d003600d412f80c91af61174015401f803e0162027c11d089100ee51381290f4d009e18d8603004d003e2438169001e19b45a840338496021c0194017801a00ec2d480170ab21e8a006c0350c06003201dc03b014a0e342d6403d8a0a0c54060403b806a013c01d85ab155d00ee027803b071a00f460d403b80760142027c03b009e014623883930b5d013e01d838d009e16ac00d800902b228cc19380170c3a2b7418a80511fb207d480d405189f61f4c590850700b1013e00d800902b228cc1938adb03e22cec2d48315009d00ee01d838d00a216b401a80550c122cea02ac01b0ca616ac2f68add0012048c05d8b0300da276a028c03b071a00fe557803d806a16ac556403b8b520294719800b215d00de03280348063117c1ce402f8b720e72000c12d000100ae26c84fc803f136c0af4007862a1d74003833480330f54054839c80273db470c8f630b1a2c82000c001006d003e00089ac801b00045a540039eb2407c26490168003003400180610246208405380090002147c09187b9003e0184007400d800600bc5628123005e276400080a700122c04271865908a6216a001c02f00062c4432c90d50fba21cc02c40038006029c0068803035100360008abb002600d2001c06100060bfc0068a89006a0004009c45d11ca0162006c061014e200c36340038cb20184000851f01ba007c07b86768003004c053802f006a000459980610cb22a442f8800d0006275c3dc83070f31000e01a8001005e2ccc0308a910be2048c001400d952217c4004800381ba1b6c3cd4001814e00bc00c8061000221d44ec800d163e417c3ee84d50fa22c440048031059e000a006c02f00c2196400089d9014e0034588807d09d2216c56240198056007c0538035005e006454981af0e961f743ef84d5007627640918b110f12016201dc02f0ca20c1c01e8b411602002458840198032029c01f8c3f007500fe401808c80771964053812f1766038a015c0a7006a00ac00481231766000c01d821701de180c441403b805e2a4c4ec8bef0e4d00ae00f80350056180c591402b806a00bc29f874b0fb61e5c05d802b08920162015c0350076023c5d98aa515461aec015403b814e170404540298662055413c4001803605240008003006a180c5a5400180020b3c6c34001800a00a43c981d909e6000412380a10a2604ca014c2b105661e4c0ec84f30d4209bc0c68db10076091a012c58f0f05005614283d7073900466d18b20801314241c48011025a1d2402c847d0036048c71b80150c26078401285c30d0e0b3c190816d00aa194c014803f15860424004801b03c235d47b9831f127100fe2848011025a006c09180150c26015471b805900a200fa02ac32103c2226c2dd87ad1ee5014618e8473126204c43c3403f80b21404008801b002a184c02c84d90ca614241c48123004a170c34382cf00520a241768749047a1a6427a847d20ea0f84215845504be14a2014c1e10bda1b3401f8564804b004400d80150c26142471b812300b205b4012850106420784014825102c606fc7be402983c23dcc01f860900b9009619081e115860424004825f1ee5002602c89a900a2218c0ae80091e9500560088123003613d428485151b421aac23580fa80230054012802f024601641c484f50a12196408288f100ea43543ee87db02d6418400885fd0052359c22a842b07c2411c0388c0680532b0c64a8c148023196486a87db0f2e1f7c3ee810f002623c4328805906b2004413d8071005235fc0804025802a048c02c838909ea142453780bb006e081c03f813b004a178c2fe805500e6194c51c4025890600941f0842b08aa14943d787b11856308450581511795009604c824f037e282a00ac0150d3217f402d401589ea0e2470487050c9a191400a8123016a)) (q (ReplayFast.packedGroup 5 0x5c23e86b904ae021200bc169002b02dc05a4013800200140518003011e003c0718623003d003e054800101460374053808d1fce16ac04580ab00ca396406787b500b2019c2808898800b000406e8003001e195400985ed000a0a8c1818337188a0142002c003001e004c2f6865515020c5400240138caa015c549800101ba17c41818c45013a0cda007c00101ba000c58781c500d90026000800b0006032c02e8093035e037403780050da602a404182ff0111001600080dd010a01a45484003800200d4047800300ea001406480dd00ba00245d7800f00462a42007c2a31c9a1b4a004c001014601c40418085011a1edc04c40038006021401a800300e200042f88047014a1984051847f026200241228717060e1e2c3ca879705e212b4257814b029a1414285850d00be03840e587130c1e010a004c0010146037427380910141000e0008047006a2ebc00485f10546000c00786030c12004406e8c450caa33f2007c047154d000e0008035001217c45d7808f0006003c1228aa4801f000406e8091016e000406e80bd0a3e003c2738bf2801f000458780bd17fd000e00082a30be2011c18a80250c5a1b4c26b80dd01660244022800280130004023804f00b1000e000807f02623cc406b809f09ce0912000c05d001e01d400780030002030405b8b20800701fc0078003002601e471b8009001e10e447e401380fe003c0098017203a0f3403a401380fe004c000800f0e0a38dc31f80bf002a0f4c43180ba802b01ec02d40138a6a02b447e40038026006427780010246000c06c80f500290066009807f015a003c28a88fc8027004c0078515001e38dc03f88fc8027336c000c07900c200041ed8019024a12fa000c00f0166018403c800900521a4c039838f06fe0004010811f0942004c32740298872249447c40138ab6088c85480b908ee23e2000c029023e01e41c7869300e61284004806102460dfc001800f1c6e0004059804100b2023c01580cd00a6004a014c02900f20dfc1c7812300121a4c03986990102047c2508032805301e4030869907b60204014401380263d9a034cbaf00d102760e28c1480ab00d43018ab0800746dc001400b80160152033c06700a901ce057805480430b2c02a400380b201e41bf80090006240403983dc800701e4004837f000201cc16a801701fa0084841807f00ba000a039c3cd0246003c04e807301a903367ef84ab1fc901b65458aa500da024c2364053814a014c0668106816b2a5404582a30069012e025850501c502b6007814480df028c5528abd01ca39aa030c0b500a9002e056800a8037006c030400d80de003205ec0bd0019) (q (ReplayFast.packedGroup 4 0x2dc04a80488013000400187f300ea172c026862100b5001e01a8003012e001c30489da800f000402a8005062a01fc00180870fe6054c04b8663006a018409c80b716262b1c581865505fa139c2f7802d0da6080c013400580aa00d400180c700fe001404b801a800b000400d809500ea02c402686212015000e05d8001006a000c03f80050016032c06e80090136017480e802f166602a40038ac4801300d4002800b0196002403f805d2039002600080dd006e0174563808b166a001e17e8022800b001400180cb0c7601dc064801d001a01fc01a8007203a38dc01f891d0021001e000809f01a2034c2f480d6800b000400280a3011a037403f803500e2017404186630e1e0b0c05280470152407404085ab1f22022c2b18561007611f412d4005800a2b0c06d80350012000417e8b0f01ba2aac4368b1d058600e438b84d5000d002655582c30c122cd482e803a800b000406e8035038a01ac00280470002002417e8de70eba0314588400980022af2002c001000a2ef401e8c52800b00040318b0a800700d40018009011e001406480c3001e3f9c01f8011026238dc7994011819200442d58b1e801f002400280c300290016000808f0006037400280a3001e038c0098017014a012c23f80550c3e1eba00bc00101be028c06e80811f3a) (ReplayFast.packedGroup 1 0x201540028315006a000c05d800702e200c40de830509d2195430484610bca01f404b8b42800f015403f8005062a00d400180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30295 : (runProg 6 (evenMask 217) (s30295,get4 s30295 0) p30295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30295 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4958 u91 91) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5469 u91 91) u117 117),Z1924,Z1924⟩,⟨(R u55 Z2826 55),Z6304,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5613 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6644 u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z387,Z4595,Z387,Z387⟩,⟨(R u62 Z1510 62),(R (R Z5142 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2404 63),Z5759,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3441,(R (R Z6978 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u74 Z679 74),(R Z4826 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1741,(R Z5255 u120 120),Z1741,Z1741⟩,⟨(R Z2610 u122 122),Z5906,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3689,Z7486,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4022 u76 76),(R Z7798 u99 99),(R u65 Z25 65)⟩,⟨Z917,Z4980,Z917,Z917⟩,⟨Z1963,(R Z5497 u91 91),Z1963,Z1963⟩,⟨Z2890,Z6380,Z2890,Z2890⟩⟩,⟨⟨Z292,(R Z4240 u117 117),Z292,Z292⟩,⟨Z1191,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1191,Z1191⟩,⟨(R u74 Z2171 74),(R Z5660 u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u63 (R u55 Z3228 55) 63),(R (R Z6727 u44 44) u108 108),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4682 u120 120),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5160 u20 20) u84 84),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2458,(R (R Z5792 u109 109) u117 117),Z2458,Z2458⟩,⟨Z3495,(R (R Z7027 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R Z4863 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z5292,Z1763,Z1763⟩,⟨(R (R Z2662 u99 99) u119 119),Z6008,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3737,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4124 u20 20) u84 84),(R (R Z7843 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z5519 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6464,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1235,Z1235⟩,⟨Z2299,Z5696,Z2299,Z2299⟩,⟨Z3326,(R (R Z6852 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4748 u76 76) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1641,(R (R Z5181 u20 20) u84 84),Z1641,Z1641⟩,⟨(R Z2503 u108 108),(R (R Z5819 u109 109) u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3550,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z774,(R (R Z4894 u76 76) u117 117),Z774,Z774⟩,⟨Z1825,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1825,Z1825⟩,⟨Z2695,Z6084,Z2695,Z2695⟩,⟨Z3780,Z7654,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4152 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,(R (R Z5032 u109 109) u117 117),Z1100,Z1100⟩,⟨Z2052,(R Z5557 u93 93),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6552 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4516,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1433 90),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),(R (R Z5729 u109 109) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z6915,Z3375,Z3375⟩⟩,⟨⟨Z618,(R Z4773 u76 76),Z618,Z618⟩,⟨(R u1 Z1674 1),(R Z5228 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2564,(R Z5848 u117 117),Z2564,Z2564⟩,⟨Z3617,Z7408,Z3617,Z3617⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4919 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1871,(R Z5443 u91 91),Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6224,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,(R (R Z7719 u44 44) u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3923,(R Z7766 u28 28),(R u1 Z11 1)⟩,⟨Z859,(R (R Z4963 u91 91) u120 120),Z859,Z859⟩,⟨Z1931,(R Z5476 u91 91),Z1931,Z1931⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6320,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4182 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5062 u20 20) u84 84),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u121 Z2117 121),(R (R Z5629 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6664,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4628 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,(R (R Z5146 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u63 Z2417 63),(R Z5766 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3451,(R (R Z6988 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4835 u76 76) u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1749,(R Z5265 u120 120),Z1749,Z1749⟩,⟨(R u55 Z2619 55),Z5942,(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3706,Z7513,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),(R (R Z7808 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z943,Z4985,Z943,Z943⟩,⟨Z1969,(R (R (R Z5503 u91 91) u117 117) u120 120),Z1969,Z1969⟩,⟨(R u57 Z2935 57),(R Z6412 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z296,(R Z4319 u91 91),Z296,Z296⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,(R Z5669 u120 120),Z2204,Z2204⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6790,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4712 u117 117) u120 120),Z493,Z493⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R Z2478 u64 64),(R Z5798 u117 117),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3503,(R (R Z7198 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4868 u76 76) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,(R Z5299 u117 117),Z1773,Z1773⟩,⟨Z2666,Z6024,Z2666,Z2666⟩,⟨Z3752,Z7603,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5013 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z5529 u93 93) u120 120),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z2961 121),(R (R Z6480 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4434,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1316 90),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2310,(R (R Z5702 u117 117) u120 120),Z2310,Z2310⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩,⟨⟨Z551,(R (R (R Z4755 u20 20) u76 76) u84 84),Z551,Z551⟩,⟨Z1651,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1651,Z1651⟩,⟨Z2507,(R (R Z5825 u109 109) u120 120),Z2507,Z2507⟩,⟨Z3579,(R (R Z7288 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z780,(R (R (R Z4906 u20 20) u84 84) u91 91),Z780,Z780⟩,⟨Z1834,(R (R (R Z5427 u91 91) u93 93) u117 117),Z1834,Z1834⟩,⟨(R (R Z2714 u84 84) u120 120),Z6180,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3823,(R (R (R Z7669 u44 44) u99 99) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4159 u20 20) u84 84) u109 109),Z156,Z156⟩,⟨Z1112,Z5037,Z1112,Z1112⟩,⟨Z2061,(R (R (R Z5563 u93 93) u109 109) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3034 57),(R Z6576 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4539 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1455,(R (R Z5129 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u62 Z2367 62),Z5738,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,Z6923,Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4781 u76 76) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5232 u93 93) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R (R Z5857 u117 117) u120 120),Z2582,Z2582⟩,⟨Z3632,(R (R Z7440 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),Z4926,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5452 u91 91),Z1888,Z1888⟩,⟨(R u62 Z2780 62),Z6248,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R (R Z7734 u28 28) u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u1 Z17 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4969 u93 93),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1950,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1950,Z1950⟩,⟨(R u63 (R u55 Z2836 55) 63),(R (R Z6336 u44 44) u108 108),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨Z267,(R Z4199 u93 93),Z267,Z267⟩,⟨(R u71 Z1158 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),(R Z5639 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6692 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4639 u109 109) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1558,(R (R Z5151 u20 20) u84 84),Z1558,Z1558⟩,⟨Z2432,(R Z5775 u117 117),Z2432,Z2432⟩,⟨Z3458,(R Z6996 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4845 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R Z5274 u120 120),Z1754,Z1754⟩,⟨Z2629,Z5972,Z2629,Z2629⟩,⟨Z3712,(R (R Z7535 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4052 u20 20) u84 84),(R (R (R Z7819 u44 44) u99 99) u108 108),(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4991,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1974,(R Z5511 u93 93),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z6428,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4371 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1210,Z1210⟩,⟨Z2228,Z5678,Z2228,Z2228⟩,⟨Z3317,(R (R Z6814 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R Z4737 u76 76) u93 93),Z503,Z503⟩,⟨Z1620,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1620,Z1620⟩,⟨Z2484,Z5805,Z2484,Z2484⟩,⟨Z3521,Z7239,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4881 u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R Z5304 u120 120),Z1789,Z1789⟩,⟨Z2671,Z6048,Z2671,Z2671⟩,⟨Z3759,Z7621,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4140 u20 20) u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1079,(R Z5018 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R (R Z5539 u93 93) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6504,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4455 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5116 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),Z5710,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3341,(R (R Z6870 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z4759 u20 20) u76 76) u84 84),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1655 u94 94),(R Z5209 u91 91),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7332,Z3594,Z3594⟩⟩,⟨⟨Z788,(R (R Z4910 u20 20) u84 84),Z788,Z788⟩,⟨Z1860,(R Z5433 u91 91),Z1860,Z1860⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6196 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3830,(R (R Z7683 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4164 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1123 u94 94),Z5042,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u120 120),(R Z5570 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6592,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4560 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,(R (R Z5133 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R Z5743 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z6950,Z3390,Z3390⟩⟩,⟨⟨Z652,(R (R Z4801 u76 76) u91 91),Z652,Z652⟩,⟨Z1712,(R Z5239 u109 109),Z1712,Z1712⟩,⟨Z2589,(R Z5864 u117 117),Z2589,Z2589⟩,⟨Z3647,(R (R Z7457 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),(R Z4933 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,(R Z5458 u91 91),Z1897,Z1897⟩,⟨(R u62 Z2787 62),Z6264,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3875,(R Z7743 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u76 76),(R (R Z7787 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u90 Z907 90),(R Z4974 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1956,(R Z5492 u91 91),Z1956,Z1956⟩,⟨(R u55 Z2882 55),Z6360,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨Z271,Z4218,Z271,Z271⟩,⟨(R u71 Z1169 71),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u10 10) u44 44),Z5653,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u126 Z3201 126),Z6717,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4660 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R (R Z5155 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5780 u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3472,(R (R Z7012 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4856 u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,(R Z5285 u109 109),Z1759,Z1759⟩,⟨Z2633,Z5988,Z2633,Z2633⟩,⟨Z3719,(R (R Z7557 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u117 117),(R (R (R Z7827 u44 44) u99 99) u108 108),(R u1 Z38 1)⟩,⟨Z1032,Z5002,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5515 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6444,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4392 u93 93) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5691,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3321,(R (R Z6841 u28 28) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z515,(R Z4744 u76 76),Z515,Z515⟩,⟨Z1637,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1637,Z1637⟩,⟨Z2495,(R Z5812 u117 117),Z2495,Z2495⟩,⟨Z3545,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z754,(R Z4889 u76 76),Z754,Z754⟩,⟨Z1819,(R (R Z5419 u91 91) u93 93),Z1819,Z1819⟩,⟨Z2678,Z6068,Z2678,Z2678⟩,⟨Z3764,Z7634,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4147 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5025 u117 117),Z1088,Z1088⟩,⟨Z2041,(R (R Z5547 u93 93) u117 117),Z2041,Z2041⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6520 u44 44) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4460 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1360,(R (R Z5120 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u62 Z2351 62),(R Z5722 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,(R (R Z6879 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z605,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z605,Z605⟩,⟨(R u1 Z1663 1),(R Z5223 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z5841,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7368,Z3613,Z3613⟩⟩,⟨⟨Z800,(R (R Z4915 u20 20) u84 84),Z800,Z800⟩,⟨(R Z1867 u99 99),(R Z5437 u91 91),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u55 Z2731 55),Z6209,(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3854,(R (R Z7701 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4171 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R Z5047 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u120 120),(R (R Z5577 u93 93) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6620,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4578 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1472 u61 61),(R (R Z5138 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2394 126),Z5754,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4820 u76 76) u93 93),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1729,(R Z5244 u120 120),Z1729,Z1729⟩,⟨Z2602,Z5878,Z2602,Z2602⟩,⟨Z3665,(R (R (R Z7470 u44 44) u99 99) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R Z4953 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R Z5462 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),(R (R Z6280 u44 44) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3879,(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7761 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4960 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R (R Z5470 u91 91) u120 120),Z1925,Z1925⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6308,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u57 Z2095 57),(R Z5614 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u122 122),(R Z6648 u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4608 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5143 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2405,(R Z5761 u109 109),Z2405,Z2405⟩,⟨Z3443,Z6979,Z3443,Z3443⟩⟩,⟨⟨Z680,(R Z4829 u76 76),Z680,Z680⟩,⟨Z1743,(R Z5260 u109 109),Z1743,Z1743⟩,⟨(R Z2611 u122 122),Z5910,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3690,Z7503,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4028 u76 76),(R (R (R Z7799 u44 44) u99 99) u108 108),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),Z4981,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1965,(R (R Z5499 u91 91) u117 117),Z1965,Z1965⟩,⟨Z2897,Z6392,Z2897,Z2897⟩⟩,⟨⟨Z293,(R Z4244 u120 120),Z293,Z293⟩,⟨Z1197,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1197,Z1197⟩,⟨(R u74 Z2180 74),Z5661,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u63 (R u55 Z3229 55) 63),(R (R Z6760 u44 44) u108 108),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4683 u120 120),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2463,(R (R Z5793 u109 109) u120 120),Z2463,Z2463⟩,⟨Z3498,(R (R Z7031 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4864 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,(R Z5295 u120 120),Z1764,Z1764⟩,⟨(R Z2663 u99 99),Z6012,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3739,(R Z7594 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7844 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1049,(R Z5009 u120 120),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5521 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6468 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4411 u93 93) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,(R Z5698 u117 117),Z2302,Z2302⟩,⟨Z3327,(R Z6856 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1642,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1642,Z1642⟩,⟨Z2504,(R (R Z5820 u109 109) u120 120),Z2504,Z2504⟩,⟨Z3572,(R (R Z7279 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z775,(R (R Z4895 u76 76) u120 120),Z775,Z775⟩,⟨Z1828,(R (R Z5424 u91 91) u93 93),Z1828,Z1828⟩,⟨Z2700,Z6092,Z2700,Z2700⟩,⟨Z3782,(R (R Z7656 u44 44) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4154 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5033 u109 109) u120 120),Z1103,Z1103⟩,⟨Z2053,(R (R Z5559 u93 93) u109 109),Z2053,Z2053⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4524 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5125 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2362 62),(R Z5730 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z6918,Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z4774 u76 76),Z620,Z620⟩,⟨(R u1 Z1677 1),(R Z5229 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,(R Z5850 u120 120),Z2576,Z2576⟩,⟨Z3618,Z7412,Z3618,Z3618⟩⟩,⟨⟨(R Z809 u76 76),(R Z4923 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1876,(R (R Z5446 u91 91) u109 109),Z1876,Z1876⟩,⟨Z2772,Z6236,Z2772,Z2772⟩,⟨Z3862,(R (R Z7723 u44 44) u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3939,(R (R Z7772 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z864,(R Z4964 u91 91),Z864,Z864⟩,⟨Z1937,(R Z5479 u91 91),Z1937,Z1937⟩,⟨(R u55 Z2831 55),(R Z6324 u99 99),(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z5632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),(R (R Z6673 u44 44) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4632 u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1554,(R (R Z5148 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u63 Z2418 63),Z5768,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3452,Z6990,Z3452,Z3452⟩⟩,⟨⟨(R u74 Z696 74),(R Z4839 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1750,Z5266,Z1750,Z1750⟩,⟨(R u55 Z2620 55),Z5956,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3707,(R (R Z7518 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),Z7810,(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4986,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1971,(R (R Z5506 u91 91) u120 120),Z1971,Z1971⟩,⟨(R u57 Z2936 57),Z6416,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z298,(R Z4328 u91 91),Z298,Z298⟩,⟨(R Z1205 u20 20),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,Z5670,Z2207,Z2207⟩,⟨(R u126 Z3302 126),Z6794,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z496,(R Z4716 u117 117),Z496,Z496⟩,⟨Z1606,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1606,Z1606⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5799 u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3505,Z7199,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),(R Z4869 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,(R Z5300 u120 120),Z1779,Z1779⟩,⟨Z2667,Z6036,Z2667,Z2667⟩,⟨Z3754,(R (R Z7608 u44 44) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5014,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R Z5534 u93 93) u109 109),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z2962 121),Z6484,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4439 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2313,(R Z5703 u117 117),Z2313,Z2313⟩,⟨Z3335,(R Z6864 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1652,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1652,Z1652⟩,⟨(R u57 Z2509 57),(R Z5826 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7298,Z3589,Z3589⟩⟩,⟨⟨Z782,(R (R (R Z4907 u20 20) u84 84) u93 93),Z782,Z782⟩,⟨Z1837,(R (R Z5429 u91 91) u93 93),Z1837,Z1837⟩,⟨(R (R Z2715 u84 84) u120 120),Z6184,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3825,(R (R Z7674 u44 44) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,(R Z5038 u117 117),Z1114,Z1114⟩,⟨Z2067,(R Z5566 u93 93),Z2067,Z2067⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4540 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1458,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1458,Z1458⟩,⟨(R u62 Z2368 62),(R Z5739 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,Z6926,Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4782 u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5233 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2584,(R Z5858 u117 117),Z2584,Z2584⟩,⟨Z3642,Z7441,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z4929 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5454 u91 91),Z1893,Z1893⟩,⟨(R u62 Z2781 62),Z6252,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7779 u99 99),(R u1 Z18 1)⟩,⟨(R u90 Z895 90),(R Z4970 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1951,(R (R Z5486 u91 91) u109 109),Z1951,Z1951⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6340,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨Z268,Z4203,Z268,Z268⟩,⟨(R u71 Z1161 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5643 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R (R Z6696 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4640 u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1559,(R (R Z5152 u20 20) u84 84),Z1559,Z1559⟩,⟨Z2434,(R Z5776 u120 120),Z2434,Z2434⟩,⟨Z3469,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z4847 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z5275,Z1755,Z1755⟩,⟨(R u55 Z2630 55),Z5976,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3713,Z7536,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4069,(R Z7821 u99 99),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z4994 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1975,(R Z5512 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z6432,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4376 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),Z1222,Z1222⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5680 u109 109),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3318,(R (R Z6835 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z509,(R Z4738 u76 76),Z509,Z509⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5172 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2488,(R Z5807 u117 117),Z2488,Z2488⟩,⟨Z3522,(R (R Z7244 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R Z4883 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R (R Z5307 u117 117) u120 120),Z1790,Z1790⟩,⟨Z2672,Z6052,Z2672,Z2672⟩,⟨Z3760,(R (R Z7623 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4142 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1080,Z5019,Z1080,Z1080⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5542 u93 93),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6508 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4456 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,(R (R Z5117 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2320 u61 61),(R Z5713 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3351,(R (R Z6874 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R (R Z4761 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨(R Z1656 u94 94),(R Z5216 u91 91),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z5835 u109 109) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R (R Z7339 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z794,(R (R Z4911 u20 20) u84 84),Z794,Z794⟩,⟨Z1863,(R Z5434 u91 91),Z1863,Z1863⟩,⟨(R u55 Z2722 55),Z6200,(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3833,(R Z7688 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4166 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R Z5043 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2078,(R (R Z5573 u93 93) u117 117),Z2078,Z2078⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z4564,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1469 u61 61),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2390 126),(R Z5744 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R (R Z6955 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z654,(R (R Z4808 u76 76) u91 91),Z654,Z654⟩,⟨Z1723,Z5241,Z1723,Z1723⟩,⟨Z2590,(R Z5866 u120 120),Z2590,Z2590⟩,⟨Z3649,Z7458,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z828 1),(R Z4934 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1898,(R Z5459 u91 91),Z1898,Z1898⟩,⟨(R u62 Z2789 62),(R Z6268 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3876,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3995 u76 76) u93 93),(R (R Z7791 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),(R (R Z4975 u93 93) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1957,(R Z5494 u91 91),Z1957,Z1957⟩,⟨(R u55 Z2884 55),Z6368,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨Z287,(R Z4221 u109 109),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2160 u10 10) u44 44),Z5654,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u126 Z3202 126),Z6719,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4663 u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u63 Z1569 63),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2452 u127 127),(R (R Z5783 u117 117) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3488,(R Z7016 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R Z4857 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R Z5287 u109 109),Z1760,Z1760⟩,⟨Z2643,(R Z5992 u28 28),Z2643,Z2643⟩,⟨Z3722,(R (R Z7561 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u120 120),(R (R (R Z7828 u44 44) u99 99) u108 108),(R u1 Z39 1)⟩,⟨Z1041,Z5003,Z1041,Z1041⟩,⟨(R u7 Z1984 7),(R Z5516 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),Z6452,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4402 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5693,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3322,(R Z6843 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z518,(R Z4745 u76 76),Z518,Z518⟩,⟨Z1638,(R (R Z5178 u20 20) u84 84),Z1638,Z1638⟩,⟨Z2500,(R Z5814 u120 120),Z2500,Z2500⟩,⟨Z3546,(R Z7254 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R Z4890 u76 76) u117 117),Z758,Z758⟩,⟨Z1821,(R (R Z5420 u91 91) u93 93),Z1821,Z1821⟩,⟨Z2680,Z6072,Z2680,Z2680⟩,⟨Z3775,(R (R Z7639 u44 44) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4148 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,(R Z5026 u120 120),Z1089,Z1089⟩,⟨Z2042,(R (R Z5548 u93 93) u120 120),Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z6524,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4472,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5121 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z5723,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨Z606,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z606,Z606⟩,⟨(R u1 Z1666 1),(R Z5225 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z5843 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R (R Z7392 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z804,(R (R Z4916 u20 20) u84 84),Z804,Z804⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5438 u91 91),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u55 Z2732 55),Z6212,(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3858,Z7702,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4172 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5048 u120 120),Z1129,Z1129⟩,⟨(R Z2082 u120 120),(R (R Z5578 u93 93) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3104,(R Z6632 u99 99),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z368 71),(R Z4580 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1473 u61 61),(R (R Z5139 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨Z3434,Z6965,Z3434,Z3434⟩⟩,⟨⟨Z676,(R (R (R Z4822 u76 76) u93 93) u117 117),Z676,Z676⟩,⟨Z1734,Z5248,Z1734,Z1734⟩,⟨Z2605,Z5886,Z2605,Z2605⟩,⟨Z3666,(R (R Z7479 u44 44) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z845 65),(R Z4954 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5466 u91 91),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6284,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R (R Z7752 u28 28) u99 99),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4961 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1927,(R Z5471 u91 91),Z1927,Z1927⟩,⟨(R u55 Z2828 55),(R Z6312 u28 28),(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2105,(R Z5625 u109 109),Z2105,Z2105⟩,⟨(R (R Z3120 u108 108) u122 122),Z6656,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4610 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 Z1516 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2407 63),(R (R Z5764 u109 109) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3445,Z6980,Z3445,Z3445⟩⟩,⟨⟨(R u74 Z683 74),(R Z4832 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1744,Z5262,Z1744,Z1744⟩,⟨(R Z2612 u122 122),Z5918,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3691,(R (R Z7508 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4030 u76 76),(R Z7801 u99 99),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z4982,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1966,(R (R Z5500 u91 91) u120 120),Z1966,Z1966⟩,⟨(R Z2904 u64 64),Z6404,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z294,Z4248,Z294,Z294⟩,⟨Z1198,(R (R (R Z5092 u20 20) u84 84) u91 91),Z1198,Z1198⟩,⟨(R (R Z2183 u108 108) u122 122),Z5665,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3230 63),(R (R Z6775 u44 44) u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4710 u117 117) u120 120),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5794 u109 109),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3500,(R (R Z7032 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4865 u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,Z5296,Z1768,Z1768⟩,⟨(R (R Z2664 u99 99) u119 119),(R (R Z6016 u44 44) u108 108),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3741,(R Z7598 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7849 u44 44) u108 108),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1072 u117 117),Z5010,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5527 u93 93),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2959 121),Z6472,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2304,(R Z5699 u120 120),Z2304,Z2304⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1649,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1649,Z1649⟩,⟨(R Z2505 u108 108),(R Z5821 u109 109),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3574,(R (R Z7283 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z777,(R (R (R Z4898 u76 76) u117 117) u120 120),Z777,Z777⟩,⟨Z1830,(R (R Z5425 u91 91) u93 93),Z1830,Z1830⟩,⟨Z2706,Z6172,Z2706,Z2706⟩,⟨Z3803,Z7657,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4156 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5034 u109 109),Z1105,Z1105⟩,⟨Z2054,(R (R Z5561 u93 93) u109 109),Z2054,Z2054⟩,⟨(R u57 Z3032 57),(R Z6560 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4528,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1449,(R (R Z5127 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u62 Z2364 62),(R Z5734 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,Z6920,Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4778 u76 76),Z621,Z621⟩,⟨(R u1 Z1678 1),(R Z5230 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2579,(R Z5854 u120 120),Z2579,Z2579⟩,⟨Z3619,Z7431,Z3619,Z3619⟩⟩,⟨⟨(R Z810 u76 76),Z4924,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,(R Z5448 u91 91),Z1879,Z1879⟩,⟨(R u62 Z2774 62),Z6240,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3863,(R (R Z7727 u44 44) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3947,Z7773,(R u1 Z15 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4966 u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1939,(R (R Z5482 u91 91) u109 109),Z1939,Z1939⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6328,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5064 u20 20) u84 84),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u121 Z2123 121),Z5633,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3192 62),(R (R Z6676 u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4635 u109 109) u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1555,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1555,Z1555⟩,⟨(R u63 Z2420 63),(R Z5770 u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3454,(R Z6993 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z702 u94 94),(R Z4840 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1752,Z5268,Z1752,Z1752⟩,⟨Z2623,Z5964,Z2623,Z2623⟩,⟨Z3708,Z7520,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u20 20) u84 84),(R (R Z7812 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z4987 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1972,(R Z5509 u93 93),Z1972,Z1972⟩,⟨(R u57 Z2937 57),Z6420,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4356 u91 91) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1206,Z1206⟩,⟨(R Z2212 u44 44),(R Z5672 u109 109),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3303 126),(R (R Z6802 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,(R Z4722 u120 120),Z499,Z499⟩,⟨Z1608,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1608,Z1608⟩,⟨(R (R Z2480 u44 44) u64 64),Z5800,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3506,(R (R Z7211 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4876 u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5301,Z1787,Z1787⟩,⟨Z2668,Z6040,Z2668,Z2668⟩,⟨Z3756,(R Z7612 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4138 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5537 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6497,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4440 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2316 u61 61),(R Z5705 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,(R (R (R Z6865 u44 44) u99 99) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R Z1653 u94 94),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2512 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7308,Z3591,Z3591⟩⟩,⟨⟨Z783,(R (R Z4908 u20 20) u84 84),Z783,Z783⟩,⟨Z1856,(R Z5431 u91 91),Z1856,Z1856⟩,⟨(R Z2716 u84 84),Z6188,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3828,(R (R Z7678 u44 44) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4161 u20 20) u84 84),Z163,Z163⟩,⟨Z1115,(R Z5039 u120 120),Z1115,Z1115⟩,⟨Z2071,(R (R Z5568 u93 93) u117 117),Z2071,Z2071⟩,⟨(R u121 Z3047 121),Z6584,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4542 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1459,(R (R Z5131 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2370,(R Z5740 u120 120),Z2370,Z2370⟩,⟨Z3386,(R (R Z6928 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4799 u76 76) u91 91) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),Z5237,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2586,(R Z5860 u120 120),Z2586,Z2586⟩,⟨Z3644,Z7442,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R (R Z5456 u91 91) u109 109),Z1894,Z1894⟩,⟨(R u62 Z2783 62),(R Z6256 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3873,(R Z7738 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7780 u99 99),(R u65 Z19 65)⟩,⟨Z897,(R (R Z4971 u93 93) u109 109),Z897,Z897⟩,⟨Z1953,(R Z5488 u91 91),Z1953,Z1953⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6352,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨Z269,Z4204,Z269,Z269⟩,⟨(R u71 Z1163 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,(R Z5644 u120 120),Z2141,Z2141⟩,⟨(R u126 Z3197 126),Z6714,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4644 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1560 63),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5777,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4852 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R Z5281 u117 117),Z1757,Z1757⟩,⟨(R u55 Z2631 55),Z5980,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3715,(R (R Z7542 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4076,(R (R (R Z7823 u44 44) u99 99) u108 108),Z35⟩,⟨Z1023,(R Z4998 u117 117),Z1023,Z1023⟩,⟨Z1976,(R (R Z5513 u93 93) u109 109),Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R (R Z6436 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4380 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5683 u109 109) u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3319,(R Z6839 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z512,(R Z4739 u76 76),Z512,Z512⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5173 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2489,Z5809,Z2489,Z2489⟩,⟨Z3524,Z7246,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4884 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R Z5308 u117 117),Z1791,Z1791⟩,⟨Z2674,Z6056,Z2674,Z2674⟩,⟨Z3762,(R (R Z7627 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4144 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5021 u109 109),Z1082,Z1082⟩,⟨Z2030,(R (R Z5543 u93 93) u109 109),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6512,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4458 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1353,(R (R Z5118 u20 20) u84 84),Z1353,Z1353⟩,⟨(R Z2321 u61 61),(R Z5714 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z6876,Z3352,Z3352⟩⟩,⟨⟨Z602,(R (R (R Z4762 u20 20) u76 76) u84 84),Z602,Z602⟩,⟨(R Z1658 u94 94),(R Z5220 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2541 121),(R Z5839 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z798,(R (R (R Z4913 u20 20) u84 84) u109 109),Z798,Z798⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5435 u91 91) u109 109),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u55 Z2723 55),Z6204,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3835,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4168 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),(R Z5044 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u120 120),(R (R Z5574 u93 93) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6604 u99 99),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4568,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1470 u61 61),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2391 126),(R (R Z5747 u117 117) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z6957,Z3425,Z3425⟩⟩,⟨⟨Z655,(R (R Z4813 u76 76) u93 93),Z655,Z655⟩,⟨Z1724,Z5242,Z1724,Z1724⟩,⟨Z2598,(R (R Z5869 u117 117) u120 120),Z2598,Z2598⟩,⟨Z3651,(R (R Z7464 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z830 1),Z4935,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5460 u91 91) u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),Z6272,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3877,(R Z7746 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u76 76),(R (R Z7792 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R (R Z4976 u93 93) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1961,(R (R Z5495 u91 91) u117 117),Z1961,Z1961⟩,⟨(R u55 Z2885 55),Z6372,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨Z288,Z4227,Z288,Z288⟩,⟨(R Z1177 u119 119),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5655 u109 109),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u126 Z3207 126),(R Z6724 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4664 u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1574,(R (R Z5158 u20 20) u84 84),Z1574,Z1574⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5784 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3489,(R (R (R Z7018 u44 44) u99 99) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z4861 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R (R Z5288 u109 109) u117 117),Z1761,Z1761⟩,⟨Z2648,Z5996,Z2648,Z2648⟩,⟨Z3733,(R (R Z7562 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R (R Z7837 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1044,(R Z5004 u109 109),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z6456 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4405 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2241 u99 99),(R Z5694 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3324,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z519,(R Z4746 u76 76),Z519,Z519⟩,⟨Z1639,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1639,Z1639⟩,⟨(R Z2501 u108 108),(R Z5817 u109 109),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3547,(R (R Z7261 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z770,(R (R Z4891 u76 76) u120 120),Z770,Z770⟩,⟨Z1822,(R (R Z5421 u91 91) u93 93),Z1822,Z1822⟩,⟨Z2683,(R Z6076 u99 99),Z2683,Z2683⟩,⟨Z3776,Z7641,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1093,Z5027,Z1093,Z1093⟩,⟨Z2044,(R Z5549 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R (R Z6544 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4484 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5122 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),(R Z5725 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,(R Z6907 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R (R Z4766 u20 20) u76 76) u84 84),Z609,Z609⟩,⟨(R u1 Z1668 1),(R Z5226 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),(R Z5844 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,(R (R Z7393 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5439 u91 91) u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u55 Z2735 55),Z6216,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3859,(R (R Z7708 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5051 u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2083,Z2083⟩,⟨Z3106,(R Z6636 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z369 71),(R Z4590 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1504 62),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2402,(R Z5757 u117 117),Z2402,Z2402⟩,⟨Z3437,Z6973,Z3437,Z3437⟩⟩,⟨⟨(R Z677 u10 10),(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1739,(R Z5250 u109 109),Z1739,Z1739⟩,⟨(R Z2607 u122 122),Z5894,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3671,(R (R Z7483 u44 44) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R Z4955 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5467 u91 91),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6296,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7754 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R (R (R Z7764 u28 28) u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4962 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5475 u91 91),Z1928,Z1928⟩,⟨(R u55 Z2829 55),Z6316,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R (R Z5628 u109 109) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6660 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z402 1),Z4614,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1520 62),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2413 63),(R (R Z5765 u109 109) u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,Z6983,Z3446,Z3446⟩⟩,⟨⟨(R u74 Z689 74),(R Z4833 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1746,(R Z5264 u117 117),Z1746,Z1746⟩,⟨Z2613,Z5934,Z2613,Z2613⟩,⟨Z3696,Z7510,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4038 u76 76) u120 120),(R (R Z7804 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z4983 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1968,(R Z5501 u91 91),Z1968,Z1968⟩,⟨(R u57 Z2933 57),Z6408,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z295,(R (R Z4315 u91 91) u93 93),Z295,Z295⟩,⟨Z1202,(R (R (R Z5093 u20 20) u84 84) u91 91),Z1202,Z1202⟩,⟨Z2189,(R Z5668 u117 117),Z2189,Z2189⟩,⟨(R u63 (R u55 Z3231 55) 63),(R (R Z6789 u44 44) u108 108),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4711 u117 117) u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5163 u20 20) u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5796,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3501,Z7191,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z4866 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1771,Z5298,Z1771,Z1771⟩,⟨(R (R Z2665 u99 99) u119 119),Z6020,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3742,(R (R Z7601 u44 44) u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5012,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6476,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4432,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2306,Z5700,Z2306,Z2306⟩,⟨Z3331,(R (R Z6859 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1650,(R (R Z5185 u20 20) u84 84),Z1650,Z1650⟩,⟨(R Z2506 u108 108),(R (R Z5824 u109 109) u117 117),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3575,(R (R Z7287 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z779,(R (R Z4904 u20 20) u84 84),Z779,Z779⟩,⟨Z1831,(R (R Z5426 u91 91) u93 93),Z1831,Z1831⟩,⟨(R Z2713 u120 120),Z6176,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3806,(R (R Z7663 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4158 u20 20) u84 84) u109 109),Z141,Z141⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨Z2055,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z6572,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4530,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1450,(R (R Z5128 u20 20) u84 84),Z1450,Z1450⟩,⟨(R u62 Z2365 62),Z5736,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,Z6921,Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4780 u76 76) u117 117),Z625,Z625⟩,⟨(R u65 Z1692 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z5855,Z2581,Z2581⟩,⟨Z3620,(R Z7437 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z811,Z4925,Z811,Z811⟩,⟨Z1885,(R (R Z5451 u91 91) u120 120),Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6244,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R (R Z7728 u44 44) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3963 u120 120),(R Z7777 u99 99),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z4968 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1948,(R (R Z5483 u91 91) u109 109),Z1948,Z1948⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6332,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨Z247,(R Z4195 u91 91),Z247,Z247⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u121 Z2125 121),(R Z5635 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3193 62),Z6680,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4636 u109 109) u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u63 Z1557 63),(R (R Z5150 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2423,(R Z5771 u120 120),Z2423,Z2423⟩,⟨Z3456,(R Z6995 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4842 u76 76),Z705,Z705⟩,⟨Z1753,(R Z5273 u117 117),Z1753,Z1753⟩,⟨(R u55 Z2626 55),Z5968,(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3710,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4051 u20 20) u84 84),(R (R Z7813 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4988 u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1973,(R Z5510 u93 93),Z1973,Z1973⟩,⟨(R u57 Z2939 57),(R Z6424 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4359 u91 91) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2213 u44 44),Z5673,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3306 126),Z6806,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z500,(R (R (R Z4733 u20 20) u76 76) u84 84),Z500,Z500⟩,⟨Z1614,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1614,Z1614⟩,⟨Z2482,(R Z5804 u120 120),Z2482,Z2482⟩,⟨Z3519,(R (R Z7223 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5303 u117 117),Z1788,Z1788⟩,⟨Z2669,Z6044,Z2669,Z2669⟩,⟨Z3758,(R (R (R Z7614 u44 44) u99 99) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4139 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6500,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z4443,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5115 u20 20) u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2318 u61 61),(R Z5709 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3339,(R Z6867 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1654 u94 94),(R (R Z5208 u91 91) u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2516 57),(R (R Z5829 u109 109) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩,⟨⟨Z787,(R (R Z4909 u20 20) u84 84),Z787,Z787⟩,⟨Z1857,(R Z5432 u91 91),Z1857,Z1857⟩,⟨(R (R Z2717 u84 84) u120 120),Z6192,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3829,(R (R Z7682 u44 44) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4162 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1118,Z5040,Z1118,Z1118⟩,⟨Z2074,(R (R Z5569 u93 93) u120 120),Z2074,Z2074⟩,⟨(R u121 Z3058 121),(R (R Z6588 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4548,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R (R Z5132 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z5741,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z6929,Z3388,Z3388⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4800 u76 76) u91 91),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1706 u99 99),Z5238,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2587,(R (R Z5863 u117 117) u120 120),Z2587,Z2587⟩,⟨Z3645,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),Z4932,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1895,(R Z5457 u91 91),Z1895,Z1895⟩,⟨(R u62 Z2786 62),Z6260,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3874,(R Z7742 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3982 u76 76),Z7785,(R u65 Z20 65)⟩,⟨(R u90 Z899 90),(R Z4973 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,(R (R Z5491 u91 91) u120 120),Z1954,Z1954⟩,⟨(R u55 Z2848 55),Z6356,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨Z270,Z4208,Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u44 44),(R (R Z5647 u117 117) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3198 126),Z6716,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1564,Z1564⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5779 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3471,(R (R Z7005 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4854 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z5283,Z1758,Z1758⟩,⟨(R u55 Z2632 55),Z5984,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3716,(R (R (R Z7548 u44 44) u99 99) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R Z7825 u99 99),(R u1 Z36 1)⟩,⟨Z1027,(R Z4999 u120 120),Z1027,Z1027⟩,⟨Z1977,(R Z5514 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4384 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),(R (R Z5684 u109 109) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,(R Z6840 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z514,(R Z4742 u76 76),Z514,Z514⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2490,(R (R Z5811 u117 117) u120 120),Z2490,Z2490⟩,⟨Z3531,(R Z7248 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4886 u76 76) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R (R Z5418 u91 91) u93 93),Z1818,Z1818⟩,⟨Z2677,Z6060,Z2677,Z2677⟩,⟨Z3763,(R (R Z7628 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4146 u20 20) u84 84),Z88,Z88⟩,⟨Z1087,Z5022,Z1087,Z1087⟩,⟨Z2035,(R Z5544 u93 93),Z2035,Z2035⟩,⟨Z3018,Z6516,Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z4459 u120 120),Z334,Z334⟩,⟨Z1358,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1358,Z1358⟩,⟨Z2348,Z5715,Z2348,Z2348⟩,⟨Z3353,(R (R Z6878 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z603,(R (R (R Z4763 u20 20) u76 76) u84 84),Z603,Z603⟩,⟨Z1659,(R Z5222 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z5840 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7364,Z3609,Z3609⟩⟩,⟨⟨Z799,(R (R Z4914 u20 20) u84 84),Z799,Z799⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5436 u91 91),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2729,(R Z6208 u99 99),Z2729,Z2729⟩,⟨Z3840,Z7699,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4170 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u94 94),Z5045,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2080 u120 120),(R Z5575 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6616 u44 44) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4572,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1471 u61 61),(R (R Z5136 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2393 126),(R Z5748 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z6959,Z3427,Z3427⟩⟩,⟨⟨Z656,(R (R Z4819 u76 76) u93 93),Z656,Z656⟩,⟨Z1726,(R Z5243 u117 117),Z1726,Z1726⟩,⟨Z2599,Z5874,Z2599,Z2599⟩,⟨Z3663,Z7465,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4952 u91 91) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),(R (R Z5461 u91 91) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2792 62),Z6276,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3878,(R (R Z7749 u28 28) u99 99),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4014 u76 76),Z7794,(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z4977 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1962,(R (R Z5496 u91 91) u120 120),Z1962,Z1962⟩,⟨(R u55 Z2888 55),(R Z6376 u99 99),(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨Z290,Z4236,Z290,Z290⟩,⟨Z1182,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1182,Z1182⟩,⟨(R u74 Z2169 74),(R Z5659 u117 117),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6725,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4681 u120 120),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5159 u20 20) u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2454,(R Z5790 u109 109),Z2454,Z2454⟩,⟨Z3491,(R (R Z7023 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R Z4862 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,(R (R Z5289 u109 109) u120 120),Z1762,Z1762⟩,⟨(R (R Z2660 u99 99) u119 119),(R Z6004 u99 99),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4123 u20 20) u84 84),(R (R Z7838 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1046,Z5005,Z1046,Z1046⟩,⟨(R u55 (R u7 Z1987 7) 55),(R (R Z5518 u93 93) u120 120),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2956 121),Z6460,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5106 u20 20) u84 84) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2297,(R Z5695 u120 120),Z2297,Z2297⟩,⟨Z3325,(R Z6846 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4747 u76 76) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1640,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1640,Z1640⟩,⟨(R Z2502 u108 108),(R Z5818 u109 109),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3548,(R (R Z7268 u44 44) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z771,(R Z4892 u76 76),Z771,Z771⟩,⟨Z1824,(R (R Z5422 u91 91) u93 93),Z1824,Z1824⟩,⟨Z2694,Z6080,Z2694,Z2694⟩,⟨Z3778,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4151 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1098,(R Z5029 u109 109),Z1098,Z1098⟩,⟨Z2047,(R Z5553 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3022 57),(R Z6548 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4500 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),(R Z5727 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,(R (R Z6913 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R Z4770 u76 76) u93 93),Z615,Z615⟩,⟨(R u1 Z1672 1),(R (R Z5227 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R (R Z5847 u117 117) u120 120),Z2560,Z2560⟩,⟨Z3616,(R (R Z7407 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1870 u108 108),(R Z5441 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2738,(R (R Z6220 u44 44) u108 108),Z2738,Z2738⟩,⟨Z3860,(R (R (R Z7714 u44 44) u99 99) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5054 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5605 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3115,(R (R (R Z6640 u44 44) u99 99) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),Z4594,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1509 62),(R (R Z5141 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2403,(R Z5758 u120 120),Z2403,Z2403⟩,⟨Z3439,Z6976,Z3439,Z3439⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4824 u76 76) u93 93),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1740,(R Z5254 u117 117),Z1740,Z1740⟩,⟨(R Z2608 u122 122),Z5898,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3672,(R (R Z7484 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z849 65),(R Z4956 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5468 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6300,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3882,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30295 ok30295)
