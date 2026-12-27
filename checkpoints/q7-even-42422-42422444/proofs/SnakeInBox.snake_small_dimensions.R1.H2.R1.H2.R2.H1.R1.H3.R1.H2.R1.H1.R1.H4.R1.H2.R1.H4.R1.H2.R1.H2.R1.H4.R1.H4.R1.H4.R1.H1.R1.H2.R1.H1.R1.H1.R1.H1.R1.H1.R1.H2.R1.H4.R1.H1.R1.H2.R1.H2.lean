import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s20435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265105214304626065460) (lf 57349) (lf 57349)) (node (lf 3691307031) (lf 936823494652772360) (lf 3691307031) (lf 3691307031)) (lf 136355549880550) (lf 11274764328)) (node (node (lf 139275) (lf 9150621000632472748108) (lf 139275) (lf 139275)) (node (lf 5436399685) (lf 882782497342308364) (lf 5436399685) (lf 5436399685)) (lf 16712130791) (lf 131954281152576)) (node (node (lf 33537319477275) (lf 1130514566540247052) (lf 33537319477275) (lf 33537319477275)) (node (lf 7584096337) (lf 114356591919142) (lf 7584096337) (lf 7584096337)) (lf 3326247) (lf 819740900799725596)) (node (node (lf 3288670247) (lf 16846225450) (lf 3288670247) (lf 3288670247)) (lf 6510338139) (lf 3424615) (lf 8855446054063609479208))) (node (node (node (lf 1597603) (lf 8486367065097252634678) (lf 1597603) (lf 1597603)) (node (lf 1414163272303001642) (lf 7674728314962298044424) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 16175177901) (lf 117659287601196)) (node (node (lf 5436219409) (lf 8634112174264247173210) (lf 5436219409) (lf 5436219409)) (node (lf 99740291179273090748661770) (lf 738672805482364950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056411) (lf 123159932829786)) (node (node (lf 6375596059) (lf 1130514567211335702) (lf 6375596059) (lf 6375596059)) (node (lf 14698569875) (lf 1044943978355015748) (lf 14698569875) (lf 14698569875)) (lf 3227961) (lf 6641602578033813061672)) (node (node (lf 10994736881380184383498) (lf 138004280164422) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1585320401457315872) (lf 3506545) (lf 819749696892747820))) (node (node (node (lf 11074183301) (lf 1035933474257109050) (lf 11074183301) (lf 11074183301)) (node (lf 4362477601) (lf 1044953869933281288) (lf 4362477601) (lf 4362477601)) (lf 16175169768) (lf 126455917625396)) (node (node (lf 12147925139) (lf 9150639029324633423974) (lf 12147925139) (lf 12147925139)) (node (lf 1495239061920104516) (lf 1044953870872805398) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3383707) (lf 131956831289446)) (node (node (lf 2885984291) (lf 138004279803930) (lf 2885984291) (lf 2885984291)) (node (lf 122610110881943) (lf 1044953874765119568) (lf 122610110881943) (lf 122610110881943)) (lf 3490121) (lf 8043591156435308150824)) (node (node (lf 15839109260) (lf 5534653800828964536328) (lf 15839109260) (lf 15839109260)) (lf 15772475619) (lf 3506557) (lf 8633995055385167888428))) (node (node (node (lf 221195) (lf 1080990361923141690) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 13690830906)) (node (node (lf 14362787991) (lf 1130514566271811592) (lf 14362787991) (lf 14362787991)) (node (lf 1062963875027648652) (lf 999889284612472868) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3227927) (lf 8486276978811053899804)) (node (node (lf 95119098552453) (lf 16844718118) (lf 95119098552453) (lf 95119098552453)) (lf 8120967257) (lf 3211615) (lf 1080956277062320168)) (node (node (lf 12148170915) (lf 675614718278418440) (lf 12148170915) (lf 12148170915)) (lf 13208400242012121219142) (lf 1053968763756265479) (lf 8264961099116549947444)))) (node (node (node (node (lf 286727) (lf 8634058110177997701172) (lf 286727) (lf 286727)) (node (lf 8120623157) (lf 74770012258312) (lf 8120623157) (lf 8120623157)) (lf 1925227) (lf 119858042454056)) (node (node (lf 253959) (lf 8486511197877514797142) (lf 253959) (lf 253959)) (node (lf 5436399625) (lf 127552744456204) (lf 5436399625) (lf 5436399625)) (lf 16577781943) (lf 123158993305676)) (node (node (lf 88521223397525) (lf 1130488178797658132) (lf 88521223397525) (lf 88521223397525)) (node (lf 15034097868) (lf 127556502716458) (lf 15034097868) (lf 15034097868)) (lf 3522861) (lf 1008892084880883740)) (node (node (lf 26940786647049) (lf 138002265882672) (lf 26940786647049) (lf 26940786647049)) (lf 6376087639) (lf 3441003) (lf 6715425585324827770924))) (node (node (node (lf 2483101701) (lf 981884781036519478) (lf 2483101701) (lf 2483101701)) (node (lf 4094124085) (lf 882780301137838088) (lf 4094124085) (lf 4094124085)) (lf 7584211051) (lf 126455380754476)) (node (node (lf 3422740499) (lf 9150666044325327929434) (lf 3422740499) (lf 3422740499)) (node (lf 129206375243971) (lf 891795194289455126) (lf 129206375243971) (lf 129206375243971)) (lf 210014640652382) (lf 131956025983066)) (node (node (lf 53328528777233) (lf 137998776516630) (lf 53328528777233) (lf 53328528777233)) (node (lf 14497235140) (lf 1044949475913236548) (lf 14497235140) (lf 14497235140)) (lf 3391803) (lf 7895981175048344272936)) (node (node (lf 33538393350187) (lf 1130525565817438282) (lf 33538393350187) (lf 33538393350187)) (lf 123710025179297) (lf 3408249) (lf 963864884029112364))) (node (node (node (lf 188423) (lf 1035940071326974010) (lf 188423) (lf 188423)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (lf 974947) (lf 12214288438)) (node (node (lf 12147925125) (lf 138001997799494) (lf 12147925125) (lf 12147925125)) (node (lf 114912724082885) (lf 936833392271032346) (lf 114912724082885) (lf 114912724082885)) (lf 3260681) (lf 6346436651858344083484)) (node (node (lf 1351717) (lf 137999447097376) (lf 1351717) (lf 1351717)) (lf 118211661586583) (lf 3391821) (lf 8043600163634562908200)) (node (node (lf 62125695672337) (lf 7305541231908302716936) (lf 62125695672337) (lf 62125695672337)) (lf 15772442787) (lf 3408255) (lf 8486484153190006341676))) (node (node (node (lf 42334217805837) (lf 8633995066380284166208) (lf 42334217805837) (lf 42334217805837)) (node (lf 13758931077) (lf 675616912738271244) (lf 13758931077) (lf 13758931077)) (lf 991349) (lf 819258)) (node (node (lf 50031738740763) (lf 138004279656456) (lf 50031738740763) (lf 50031738740763)) (node (lf 7449747535) (lf 122052099260454) (lf 7449747535) (lf 7449747535)) (lf 3277083) (lf 810733698726395932)) (node (node (lf 810742502202319010) (lf 138002668584998) (lf 810742502202319010) (lf 810742502202319010)) (lf 16711950553) (lf 3440993) (lf 8265060171711282511912)) (node (node (lf 819754100241744018) (lf 7231862342004387381256) (lf 819754100241744018) (lf 819754100241744018)) (lf 128108608643271) (lf 98966515908636) (lf 1008905279020417076)))) (node (node (node (node (lf 286739) (lf 1116991671688265780) (lf 286739) (lf 286739)) (node (lf 4362510377) (lf 891787497708060680) (lf 4362510377) (lf 4362510377)) (lf 1630361895557480490) (lf 128654135607336)) (node (node (lf 1140957193) (lf 8855473100950141190230) (lf 1140957193) (lf 1140957193)) (node (lf 5973254153) (lf 7969885229540465754124) (lf 5973254153) (lf 5973254153)) (lf 1693419988264583256) (lf 136353133035596)) (node (node (lf 87971467575444) (lf 137998642298900) (lf 87971467575444) (lf 87971467575444)) (node (lf 1761491) (lf 15570157610) (lf 1761491) (lf 1761491)) (lf 3260721) (lf 1116978477548388380)) (node (node (lf 11342741640) (lf 16846225456) (lf 11342741640) (lf 11342741640)) (lf 123160269373654) (lf 3244399) (lf 8043591158634331406380))) (node (node (node (lf 4630618117) (lf 8486511180285328752694) (lf 4630618117) (lf 4630618117)) (node (lf 4362575917) (lf 1044943974328483848) (lf 4362575917) (lf 4362575917)) (lf 7449960527) (lf 100067638165556)) (node (node (lf 10403111059) (lf 8855473106447699329120) (lf 10403111059) (lf 10403111059)) (node (lf 128656552321218) (lf 82470754451478) (lf 128656552321218) (lf 128656552321218)) (lf 3187075) (lf 128657893703776)) (node (node (lf 10625756967207516225552) (lf 137999044395034) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14497120404) (lf 7969930297422576746566) (lf 14497120404) (lf 14497120404)) (lf 3350935) (lf 8633850937998068514856)) (node (node (lf 33538393350181) (lf 138002668830800) (lf 33538393350181) (lf 33538393350181)) (lf 123709958062240) (lf 3506553) (lf 1053936877918699564))) (node (node (node (lf 2751602697) (lf 1035947767908483130) (lf 2751602697) (lf 2751602697)) (node (lf 14161584323) (lf 666609713215078412) (lf 14161584323) (lf 14161584323)) (lf 13651122103079349665842) (lf 119858981978166)) (node (node (lf 10256777031044682629126) (lf 1130485978969063432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 130306155323589) (lf 127554354987044) (lf 130306155323589) (lf 130306155323589)) (lf 3244301) (lf 7084306414808068325404)) (node (node (lf 55528894308389) (lf 137999715450916) (lf 55528894308389) (lf 55528894308389)) (lf 8191327264458147414166) (lf 3342673) (lf 8633895973994342301736)) (node (node (lf 11216124835161333661736) (lf 5682272789415183171592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 13134604253569890156580) (lf 12214255623) (lf 1035922479141126188))) (node (node (node (lf 95118293049477) (lf 8634112159970596012096) (lf 95118293049477) (lf 95118293049477)) (node (lf 6912925767) (lf 7674521151578461880332) (lf 6912925767) (lf 6912925767)) (lf 991351) (lf 16643981370)) (node (node (lf 120407060603027) (lf 1130488178260787212) (lf 120407060603027) (lf 120407060603027)) (node (lf 6375989319) (lf 15569649702) (lf 6375989319) (lf 6375989319)) (lf 3277089) (lf 810733701544968220)) (node (node (lf 810742502202318980) (lf 16845226022) (lf 810742502202318980) (lf 810742502202318980)) (lf 1558297154224275530) (lf 3375461) (lf 963862685945610280)) (node (node (lf 3557072917) (lf 7969732104954111623176) (lf 3557072917) (lf 3557072917)) (lf 127558852821190) (lf 112160655638556) (lf 1080962874132086836)))) (node (node (node (node (lf 1335429) (lf 1035927976698921014) (lf 1335429) (lf 1335429)) (node (lf 1405158271735988264) (lf 127552476020744) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 16175177963) (lf 100067101294636)) (node (node (lf 2214731785) (lf 8634085152666482901082) (lf 2214731785) (lf 2214731785)) (node (lf 1663051) (lf 936825695689637900) (lf 1663051) (lf 1663051)) (lf 16712122584) (lf 126458199326806)) (node (node (lf 2214846491) (lf 137998775959574) (lf 2214846491) (lf 2214846491)) (node (lf 14698602707) (lf 122053173428272) (lf 14698602707) (lf 14698602707)) (lf 3424565) (lf 9150449837458353291292)) (node (node (lf 58827831877675) (lf 138001863524420) (lf 58827831877675) (lf 58827831877675)) (lf 14967062742) (lf 3408241) (lf 8855247897879028072492))) (node (node (node (lf 13221568645) (lf 8634112154473037873206) (lf 13221568645) (lf 13221568645)) (node (lf 4094009373) (lf 7969930263337716285448) (lf 4094009373) (lf 4094009373)) (lf 202317723713616) (lf 117659824472116)) (node (node (lf 1220629) (lf 1080990361923141732) (lf 1220629) (lf 1220629)) (node (lf 44535388921925) (lf 7674737329858134196246) (lf 44535388921925) (lf 44535388921925)) (lf 3285391) (lf 15704342628)) (node (node (lf 123158188531868) (lf 1130514567479771162) (lf 123158188531868) (lf 123158188531868)) (node (lf 103367511432038939215151174) (lf 8191291228506517274698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293511) (lf 810740295796162600)) (node (node (lf 11068316686594672459788) (lf 138003608354910) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 6913040483) (lf 3391869) (lf 8486367059599694495788))) (node (node (node (lf 11275411588) (lf 1117015860944044090) (lf 11275411588) (lf 11275411588)) (node (lf 15235342531) (lf 7305577262904345001996) (lf 15235342531) (lf 15235342531)) (lf 2023603) (lf 128655075131446)) (node (node (lf 118209782145171) (lf 137997836402696) (lf 118209782145171) (lf 118209782145171)) (node (lf 1062963875027697860) (lf 127554355068964) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3293455) (lf 774704901707366428)) (node (node (lf 95119098552483) (lf 1130514568150859812) (lf 95119098552483) (lf 95119098552483)) (lf 1777753) (lf 3359067) (lf 981877083783774248)) (node (node (lf 3691421747) (lf 7305586267904576503816) (lf 3691421747) (lf 3691421747)) (lf 61029808365607) (lf 774711497837576199) (lf 9150620983040286703660))) (node (node (node (lf 112160656171140) (lf 9150593979034708475980) (lf 112160656171140) (lf 112160656171140)) (node (lf 15436669122) (lf 1044925282898968588) (lf 15436669122) (lf 15436669122)) (lf 974951) (lf 123158187999296)) (node (node (lf 14631002258) (lf 137998104838156) (lf 14631002258) (lf 14631002258)) (node (lf 6510223439) (lf 999906875724562470) (lf 6510223439) (lf 6510223439)) (lf 3211559) (lf 9150395794262824747036)) (node (node (lf 10847144912192706764806) (lf 138002265882666) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1126021967331868826) (lf 3506533) (lf 8634058103580927934504)) (node (node (lf 12148162708) (lf 74770012225544) (lf 12148162708) (lf 12148162708)) (lf 136905372803303) (lf 136349911810076) (lf 9150449850652492824628))))) (node (node (node (node (node (lf 155653) (lf 8855401024664405458996) (lf 155653) (lf 155653)) (node (lf 135252212596886) (lf 999873890375483400) (lf 135252212596886) (lf 135252212596886)) (lf 131957033582760) (lf 105564391079976)) (node (node (lf 253969) (lf 9150639015030982262860) (lf 253969) (lf 253969)) (node (lf 5973270597) (lf 936825693676060684) (lf 5973270597) (lf 5973270597)) (lf 16712130775) (lf 136352327729216)) (node (node (lf 15944730714125) (lf 1130517865075179532) (lf 15944730714125) (lf 15944730714125)) (node (lf 101553901350691461298487312) (lf 127557845057574) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3162411) (lf 9150404801462079504412)) (node (node (lf 26940786663433) (lf 16845226026) (lf 26940786663433) (lf 26940786663433)) (lf 6510338135) (lf 3457383) (lf 1035920280117870632))) (node (node (node (lf 106663500726404) (lf 963870382527004726) (lf 106663500726404) (lf 106663500726404)) (node (lf 1414163272303001626) (lf 7969876220142187741192) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 15906480301) (lf 119858310889516)) (node (node (lf 1204243) (lf 8855473103149164445786) (lf 1204243) (lf 1204243)) (node (lf 99740291233317385855918090) (lf 882787994900414486) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 25502318652) (lf 14630551642)) (node (node (lf 6375596055) (lf 1130517865746268182) (lf 6375596055) (lf 6375596055)) (node (lf 14564352197) (lf 1044946177378304068) (lf 14564352197) (lf 14564352197)) (lf 3277113) (lf 6715389554328785485864)) (node (node (lf 10994736881380117200906) (lf 138001997742150) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1585320401457250336) (lf 3506547) (lf 8486322023603420708908))) (node (node (node (lf 13221666949) (lf 1053947873035026490) (lf 13221666949) (lf 13221666949)) (node (lf 1581216) (lf 972852293685411848) (lf 1581216) (lf 1581216)) (lf 16175169744) (lf 128654940913716)) (node (node (lf 99516339626117) (lf 9150666050922397696102) (lf 99516339626117) (lf 99516339626117)) (node (lf 1495239061920104460) (lf 936833390257422362) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3178761) (lf 136354877866086)) (node (node (lf 2886000675) (lf 137999044952090) (lf 2886000675) (lf 2886000675)) (node (lf 119311441649815) (lf 999913473868283984) (lf 119311441649815) (lf 119311441649815)) (lf 3195211) (lf 8264952085320225423400)) (node (node (lf 129753983254668) (lf 5682227753418909384712) (lf 129753983254668) (lf 129753983254668)) (lf 15504007363) (lf 3539325) (lf 9150503889449974857772))) (node (node (node (lf 352267) (lf 1080992560946430010) (lf 352267) (lf 352267)) (node (lf 6778560579) (lf 1044916486805815308) (lf 6778560579) (lf 6778560579)) (lf 1859763) (lf 14362001466)) (node (node (lf 1269787) (lf 1130517864806744072) (lf 1269787) (lf 1269787)) (node (lf 5436465227) (lf 3221569574) (lf 5436465227) (lf 5436465227)) (lf 3277079) (lf 8633850931400998748188)) (node (node (lf 99517145063557) (lf 138001863180326) (lf 99517145063557) (lf 99517145063557)) (lf 15101272279) (lf 3318163) (lf 7527136365566029725736)) (node (node (lf 12148170899) (lf 738665108229881864) (lf 12148170899) (lf 12148170899)) (lf 13208400242012121219110) (lf 1080992560946429959) (lf 819754094939258932)))) (node (node (node (node (lf 548871) (lf 9150566944242804670516) (lf 548871) (lf 548871)) (node (lf 4362526761) (lf 936823494652805128) (lf 4362526761) (lf 4362526761)) (lf 61030076604459) (lf 123156577386536)) (node (node (lf 647175) (lf 1035945568885309526) (lf 647175) (lf 647175)) (node (lf 5973270537) (lf 7674728317161321299980) (lf 5973270537) (lf 5973270537)) (lf 16577650871) (lf 13691027532)) (node (node (lf 88521223397517) (lf 137998641709076) (lf 88521223397517) (lf 88521223397517)) (node (lf 16107839692) (lf 936857579513495594) (lf 16107839692) (lf 16107839692)) (lf 3178801) (lf 85768618328092)) (node (node (lf 2751766537) (lf 138002668585008) (lf 2751766537) (lf 2751766537)) (lf 6376087583) (lf 3457387) (lf 810742494819418156))) (node (node (node (lf 4630585349) (lf 8634058111277509328950) (lf 4630585349) (lf 4630585349)) (node (lf 4094124077) (lf 7674737322161552801800) (lf 4094124077) (lf 4094124077)) (lf 7584211047) (lf 128654404042796)) (node (node (lf 10134659219) (lf 1035951066443448416) (lf 10134659219) (lf 10134659219)) (node (lf 129207314784459) (lf 909809593067372566) (lf 129207314784459) (lf 129207314784459)) (lf 25636552814) (lf 136354072559706)) (node (node (lf 53330676293661) (lf 1130491477735243802) (lf 53330676293661) (lf 53330676293661)) (node (lf 14497235092) (lf 1044953873959813188) (lf 14497235092) (lf 14497235092)) (lf 3440955) (lf 8043555127638289121320)) (node (node (lf 26941055131661) (lf 138004280197194) (lf 26941055131661) (lf 26941055131661)) (lf 123710025113761) (lf 3424633) (lf 1008900880973905964))) (node (node (node (lf 319495) (lf 1080976068271767610) (lf 319495) (lf 319495)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (lf 974931) (lf 105565330604086)) (node (node (lf 810733704834072708) (lf 138003608412254) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 114912724082829) (lf 90162772361252) (lf 114912724082829) (lf 114912724082829)) (lf 3293449) (lf 6641584557038233780252)) (node (node (lf 55528357404707) (lf 1130512368859136032) (lf 55528357404707) (lf 55528357404707)) (lf 135804653068487) (lf 3440973) (lf 8264961092519480180776)) (node (node (lf 62126769446953) (lf 7453115184498247565320) (lf 62126769446953) (lf 62126769446953)) (lf 1053968771877191842) (lf 3441023) (lf 8634058105779951190060))) (node (node (node (lf 80999653353768227677749252) (lf 8265105220901695832128) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 112163408068740) (lf 675616913140924428) (lf 112163408068740) (lf 112163408068740)) (lf 958565) (lf 15435874362)) (node (node (lf 85231410240267290920763402) (lf 137997836992520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5302214727) (lf 111055640854566) (lf 5302214727) (lf 5302214727)) (lf 3522845) (lf 7084360458003596869660)) (node (node (lf 774711505958748292) (lf 138003205521446) (lf 774711505958748292) (lf 774711505958748292)) (lf 136354476007638) (lf 3473761) (lf 918826689671823400)) (node (node (lf 1482805) (lf 7305649318299359805448) (lf 1482805) (lf 1482805)) (lf 135805324288199) (lf 100066027552796) (lf 98962757861428)))) (node (node (node (node (lf 548899) (lf 8855473082258443518004) (lf 548899) (lf 548899)) (node (lf 8120705077) (lf 909801896485978120) (lf 8120705077) (lf 8120705077)) (lf 1126029664987136202) (lf 131952670539816)) (node (node (lf 2214731789) (lf 9150621006130030886998) (lf 2214731789) (lf 2214731789)) (node (lf 5973352457) (lf 7674755338759085572108) (lf 5973352457) (lf 5973352457)) (lf 136905775456473) (lf 119861129461846)) (node (node (lf 87971467575436) (lf 1130488178931875862) (lf 87971467575436) (lf 87971467575436)) (node (lf 1794259) (lf 936856480001851440) (lf 1794259) (lf 1794259)) (lf 3309873) (lf 7896071240443822080028)) (node (node (lf 15570641060) (lf 16845226032) (lf 15570641060) (lf 15570641060)) (lf 123160269373654) (lf 3285391) (lf 8264952087519248678956))) (node (node (node (lf 9463472261) (lf 8634085132875273601078) (lf 9463472261) (lf 9463472261)) (node (lf 4362575901) (lf 891787500392595464) (lf 4362575901) (lf 4362575901)) (lf 13503521126143666995278) (lf 12080070708)) (node (node (lf 12013723795) (lf 8855491120846208843872) (lf 12013723795) (lf 12013723795)) (node (lf 128657491853515) (lf 7305793441184017317910) (lf 128657491853515) (lf 128657491853515)) (lf 3219847) (lf 131956428636256)) (node (node (lf 123708011454621) (lf 137999044444186) (lf 123708011454621) (lf 123708011454621)) (node (lf 1761367) (lf 8191291226307494019142) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 8855211866882985787432)) (node (node (lf 26941055082509) (lf 1130525566756962392) (lf 26941055082509) (lf 26941055082509)) (lf 1013431976446263456) (lf 3187075) (lf 1080958476085575724))) (node (node (node (lf 9740061023700435124228) (lf 1053962166686400570) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15235326147) (lf 666609713483513868) (lf 15235326147) (lf 15235326147)) (lf 2056439) (lf 123157516910646)) (node (node (lf 10256777044238822162438) (lf 1130488177992351752) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 114912724033677) (lf 90167335764004) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 7527028272577902870556)) (node (node (lf 55528894341157) (lf 137999715483684) (lf 55528894341157) (lf 55528894341157)) (lf 9076798002144061571222) (lf 3408215) (lf 9150404808059149271080)) (node (node (lf 11216124826914660876304) (lf 675614713715015688) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1603345245796859940) (lf 12214255627) (lf 1116987273641754668))) (node (node (node (lf 112711552835717) (lf 9150620994035402981440) (lf 112711552835717) (lf 112711552835717)) (node (lf 98531217821735768159698950) (lf 693631311247785996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 112163071557696)) (node (node (lf 10470252690) (lf 720652914045222924) (lf 10470252690) (lf 10470252690)) (node (lf 7449731143) (lf 7382368294) (lf 7449731143) (lf 7449731143)) (lf 3293473) (lf 8486313007608072929308)) (node (node (lf 56628540153895) (lf 16844718122) (lf 56628540153895) (lf 56628540153895)) (lf 1558297154224275482) (lf 3391845) (lf 8486466136592473571368)) (node (node (lf 93091568025196665124454420) (lf 1044925282630533128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1108013067185963206) (lf 123155772080156) (lf 1116991671687921716)))) (node (node (node (node (lf 1597573) (lf 7527136373262611120182) (lf 1597573) (lf 1597573)) (node (lf 11511308769138041061416) (lf 74774173057032) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 15906726093) (lf 11543199788)) (node (node (lf 3288473609) (lf 1035947767908565082) (lf 3288473609) (lf 3288473609)) (node (lf 58829979623499) (lf 999880487445250068) (lf 58829979623499) (lf 58829979623499)) (lf 136905708339416) (lf 128657222615126)) (node (node (lf 2214846487) (lf 137998776008726) (lf 2214846487) (lf 2214846487)) (node (lf 14430134467) (lf 7674737355146901635140) (lf 14430134467) (lf 14430134467)) (lf 3473717) (lf 8486484144393913319452)) (node (node (lf 58827831861283) (lf 1130514570432561222) (lf 58827831861283) (lf 58827831861283)) (lf 1843297) (lf 3441009) (lf 9150395803058917769260))) (node (node (node (lf 10000375941) (lf 9150620988537844842550) (lf 10000375941) (lf 10000375941)) (node (lf 1581239) (lf 8191291192222633558024) (lf 1581239) (lf 1581239)) (lf 202317723713584) (lf 119858847760436)) (node (node (lf 10182836931262867980292) (lf 1117019159478976612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 44535388921869) (lf 7674755344256643710998) (lf 44535388921869) (lf 44535388921869)) (lf 3318163) (lf 16107044964)) (node (node (lf 15033958561) (lf 1130517866014703642) (lf 15033958561) (lf 15033958561)) (node (lf 103367511432038939215151126) (lf 1044949476315889738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342663) (lf 7084360464600666636328)) (node (node (lf 130303739076749) (lf 15570215022) (lf 130303739076749) (lf 130303739076749)) (lf 7181475939) (lf 3416479) (lf 8633941012189639344172))) (node (node (node (lf 11275411588) (lf 126450683117626) (lf 11275411588) (lf 11275411588)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (lf 2056419) (lf 131953610063926)) (node (node (lf 12215050386) (lf 137997836435464) (lf 12215050386) (lf 12215050386)) (node (lf 936861435992506508) (lf 7674737337554715590692) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195157) (lf 7084324429206577840156)) (node (node (lf 99517145063587) (lf 1130525563267301412) (lf 99517145063587) (lf 99517145063587)) (lf 6510288983) (lf 3391835) (lf 1008898681950650408)) (node (node (lf 3959857203) (lf 7453160220494521352200) (lf 3959857203) (lf 3959857203)) (lf 65428391780423) (lf 774711497837576203) (lf 8855491092258906521644))) (node (node (node (lf 112161729912964) (lf 1035940071327170636) (lf 112161729912964) (lf 112161729912964)) (node (lf 126458200121538) (lf 882782497342275596) (lf 126458200121538) (lf 126458200121538)) (lf 974935) (lf 12885721152)) (node (node (lf 1286173) (lf 137998104870924) (lf 1286173) (lf 1286173)) (node (lf 6510223437) (lf 936857579513495590) (lf 6510223437) (lf 6510223437)) (lf 3227943) (lf 819740897981153308)) (node (node (lf 1384489) (lf 138002668585002) (lf 1384489) (lf 1384489)) (lf 1126020317460381850) (lf 3539301) (lf 8855419032465845207080)) (node (node (lf 99517749035156) (lf 882780298319020040) (lf 99517749035156) (lf 99517749035156)) (lf 132506789404841) (lf 94569274638376) (lf 8265060178308352278580))))) (node (node (node (node (node (lf 286725) (lf 8265123228703135580212) (lf 286725) (lf 286725)) (node (lf 4362526773) (lf 127552475938824) (lf 4362526773) (lf 4362526773)) (lf 136355080093864) (lf 112161460944936)) (node (node (lf 647185) (lf 9150666036628746534988) (lf 647185) (lf 647185)) (node (lf 4765294601) (lf 127552744407052) (lf 4765294601) (lf 4765294601)) (lf 16712130743) (lf 117661435084876)) (node (node (lf 10478020867438799962132) (lf 1130525561656688652) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 132506252353741) (lf 15569649706) (lf 132506252353741) (lf 132506252353741)) (lf 3195179) (lf 864776894657544220)) (node (node (lf 2751782921) (lf 138001863180336) (lf 2751782921) (lf 2751782921)) (lf 6510338127) (lf 3359083) (lf 8855473075661373751336))) (node (node (node (lf 872488965) (lf 8486466144289054965814) (lf 872488965) (lf 872488965)) (node (lf 11584825526706189451290) (lf 8191237149027105013768) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1080994218401956012) (lf 123156845821996)) (node (node (lf 1812111379) (lf 8855491117547673960538) (lf 1812111379) (lf 1812111379)) (node (lf 99740291233317385788735498) (lf 936831191234166806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056429) (lf 126458467762266)) (node (node (lf 1318945) (lf 1130525562327777302) (lf 1318945) (lf 1318945)) (node (lf 14564352149) (lf 7969930296323065118788) (lf 14564352149) (lf 14564352149)) (lf 3326265) (lf 774711498777133096)) (node (node (lf 1417261) (lf 1130517869235929162) (lf 1417261) (lf 1417261)) (lf 1585320401054597152) (lf 3252619) (lf 8633895976193365557292))) (node (node (node (lf 13221798021) (lf 1080969471201902650) (lf 13221798021) (lf 13221798021)) (node (lf 1597507) (lf 1044957168468213768) (lf 1597507) (lf 1597507)) (lf 16175136976) (lf 131953475846196)) (node (node (lf 10537312389) (lf 9150666053121420951658) (lf 10537312389) (lf 10537312389)) (node (lf 1495237412451287052) (lf 999883785980133402) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211529) (lf 136355146301546)) (node (node (lf 12013838499) (lf 137999447015456) (lf 12013838499) (lf 12013838499)) (node (lf 135804250415255) (lf 127557308366928) (lf 135804250415255) (lf 135804250415255)) (lf 3244363) (lf 8855247895680004816936)) (node (node (lf 62125695672361) (lf 630578717172793352) (lf 62125695672361) (lf 62125695672361)) (lf 15504007331) (lf 3359103) (lf 8486466138791496826924))) (node (node (node (lf 614411) (lf 1117021358502264890) (lf 614411) (lf 614411)) (node (lf 6778626117) (lf 666609718046916620) (lf 6778626117) (lf 6778626117)) (lf 1728691) (lf 14630469690)) (node (node (lf 32437673631771) (lf 1130522262853320712) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436465223) (lf 107756703268902) (lf 5436465223) (lf 5436465223)) (lf 3293463) (lf 9150359765465805717532)) (node (node (lf 99517413499013) (lf 138001997414438) (lf 99517413499013) (lf 99517413499013)) (lf 16711885015) (lf 3375457) (lf 7896071247040891846696)) (node (node (lf 12282388643) (lf 738665108498317320) (lf 12282388643) (lf 12282388643)) (lf 13208400238163494748198) (lf 92369446043676) (lf 864790088797077556)))) (node (node (node (node (lf 286731) (lf 8486511179185817124916) (lf 286731) (lf 286731)) (node (lf 8120705079) (lf 127552475971592) (lf 8120705079) (lf 8120705079)) (lf 1630363545429098570) (lf 11275108392)) (node (node (lf 647199) (lf 1117010363385938006) (lf 647199) (lf 647199)) (node (lf 5973352517) (lf 1044942875085275148) (lf 5973352517) (lf 5973352517)) (lf 1117028512710705334) (lf 126457528238156)) (node (node (lf 86322065875085) (lf 137998641741844) (lf 86322065875085) (lf 86322065875085)) (node (lf 16107962577) (lf 127557845057578) (lf 16107962577) (lf 16107962577)) (lf 3211569) (lf 1053928081825677340)) (node (node (lf 3288670217) (lf 138003205521456) (lf 3288670217) (lf 3288670217)) (lf 105784551419033653416149022) (lf 3162479) (lf 7084360466799689891884))) (node (node (node (lf 1409392645) (lf 9150566945342316298294) (lf 1409392645) (lf 1409392645)) (node (lf 4094124061) (lf 7969885227341442498568) (lf 4094124061) (lf 4094124061)) (lf 7584211023) (lf 131952938975276)) (node (node (lf 10403094675) (lf 1117015860944076896) (lf 10403094675) (lf 10403094675)) (node (lf 129207314768067) (lf 972859988790083606) (lf 129207314768067) (lf 129207314768067)) (lf 25636552798) (lf 15033204832)) (node (node (lf 10625612834976808796176) (lf 1130493676758532122) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118761350267028) (lf 127556503060548) (lf 118761350267028) (lf 118761350267028)) (lf 3473723) (lf 8264916056523206393896)) (node (node (lf 33538124898341) (lf 138002266177610) (lf 33538124898341) (lf 33538124898341)) (lf 123709622460577) (lf 3449251) (lf 94564711350316))) (node (node (node (lf 581639) (lf 1117004865827602490) (lf 581639) (lf 581639)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (lf 811091) (lf 112162400469046)) (node (node (lf 1237015) (lf 16845283438) (lf 1237015) (lf 1237015)) (node (lf 130305886871749) (lf 90163175014436) (lf 130305886871749) (lf 130305886871749)) (lf 3178765) (lf 6715371533333206204444)) (node (node (lf 29140078370853) (lf 1130514567882424352) (lf 29140078370853) (lf 29140078370853)) (lf 122609976533143) (lf 3457357) (lf 819747497869492264)) (node (node (lf 62126769446929) (lf 7674476113383164837896) (lf 62126769446929) (lf 62126769446929)) (lf 1603345245797105732) (lf 3473791) (lf 8486511174787770613804))) (node (node (node (lf 81000833945388945089052676) (lf 8634058116775067467840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1630279) (lf 7231799293808627335180) (lf 1630279) (lf 1630279)) (lf 958517) (lf 15704342586)) (node (node (lf 85232590831888008332066826) (lf 1130484879725854732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6375989323) (lf 114354578391078) (lf 6375989323) (lf 6375989323)) (lf 3178785) (lf 7527082315773431414812)) (node (node (lf 810740302977712260) (lf 138003608223782) (lf 810740302977712260) (lf 810740302977712260)) (lf 1794139) (lf 3490145) (lf 8855355982071061905448)) (node (node (lf 3557187605) (lf 7453223270889304653832) (lf 3557187605) (lf 3557187605)) (lf 1108013067185963206) (lf 10469457948) (lf 1035926877187293236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308705334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8120606761) (lf 936823494652854280) (lf 8120606761) (lf 8120606761)) (lf 137454793089250) (lf 136350717116456)) (node (node (lf 3288473613) (lf 9150666042126304673878) (lf 3288473613) (lf 3288473613)) (node (lf 1477229061658427460) (lf 909804097925365772) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 136905708339416) (lf 123159664394326)) (node (node (lf 86321998758028) (lf 1130493676490096662) (lf 86321998758028) (lf 86321998758028)) (node (lf 1728707) (lf 936857579513495600) (lf 1728707) (lf 1728707)) (lf 3326257) (lf 864776897073512476)) (node (node (lf 15570641032) (lf 1130514570298343492) (lf 15570641032) (lf 15570641032)) (lf 15034212570) (lf 3342703) (lf 810742497637990444))) (node (node (node (lf 10000343173) (lf 8855446061760190873654) (lf 10000343173) (lf 10000343173)) (node (lf 4094074925) (lf 7674755336560062316552) (lf 4094074925) (lf 4094074925)) (lf 1974385) (lf 105565196386356)) (node (node (lf 14161207443) (lf 9150666047623862812768) (lf 14161207443) (lf 14161207443)) (node (lf 128657491845314) (lf 7453367393773962166294) (lf 128657491845314) (lf 128657491845314)) (lf 3227907) (lf 136354475212896)) (node (node (lf 12886220956) (lf 1130511268944838682) (lf 12886220956) (lf 12886220956)) (node (lf 48934106488855) (lf 1044949476047454278) (lf 48934106488855) (lf 48934106488855)) (lf 3211591) (lf 9150359772062875484200)) (node (node (lf 11068316686594672508964) (lf 138003205701720) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 123709555343520) (lf 3219847) (lf 1116987273641410604))) (node (node (node (lf 11275411588) (lf 1035951066443415610) (lf 11275411588) (lf 11275411588)) (node (lf 13624729795) (lf 666609713886167052) (lf 13624729795) (lf 13624729795)) (lf 2023651) (lf 12214632502)) (node (node (lf 10256777044239291965446) (lf 1130491476527284232) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 130306155323533) (lf 127554355019812) (lf 130306155323533) (lf 130306155323533)) (lf 3211535) (lf 9150341751067296202780)) (node (node (lf 55528357404677) (lf 137999715532836) (lf 55528357404677) (lf 55528357404677)) (lf 9076770979996205891734) (lf 3424599) (lf 864783491727310888)) (node (node (lf 11216124835161333628944) (lf 675614714117668872) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1892455) (lf 12885426183) (lf 8634112148975479734316))) (node (node (node (lf 112711552966797) (lf 9150548943038434689100) (lf 112711552966797) (lf 112711552966797)) (node (lf 127008023044291) (lf 7674539165976971395084) (lf 127008023044291) (lf 127008023044291)) (lf 8121147479) (lf 117660629778496)) (node (node (lf 14631010459) (lf 1130491476795719692) (lf 14631010459) (lf 14631010459)) (node (lf 7449862223) (lf 891820483057057830) (lf 7449862223) (lf 7449862223)) (lf 3195173) (lf 8633886960198017777692)) (node (node (lf 10846928731713944436742) (lf 138001863180330) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 122610245001371) (lf 3424613) (lf 8855401018067335692328)) (node (node (lf 99517816152213) (lf 738665113061720072) (lf 99517816152213) (lf 99517816152213)) (lf 135255501365446) (lf 10469802012) (lf 7896071253637961613364)))) (node (node (node (node (lf 1335443) (lf 7896071254737473241142) (lf 1335443) (lf 1335443)) (node (lf 1405189058732654632) (lf 7305793433487435923464) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 15906726061) (lf 105564659515436)) (node (node (lf 5435957257) (lf 1053962166686482522) (lf 5435957257) (lf 5435957257)) (node (lf 58829979639883) (lf 693636808805924886) (lf 58829979639883) (lf 58829979639883)) (lf 16712007896) (lf 131955757547606)) (node (node (lf 6375612447) (lf 1130511268676403222) (lf 6375612447) (lf 6375612447)) (node (lf 14430134419) (lf 7969885260326791331908) (lf 14430134419) (lf 14430134419)) (lf 3522869) (lf 8634112140179386712092)) (node (node (lf 10994520700901422022666) (lf 1130517868967493702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 53332690018337) (lf 3457393) (lf 819749694074175532))) (node (node (node (lf 11074117765) (lf 8855491097756464660534) (lf 11074117765) (lf 11074117765)) (node (lf 1573046) (lf 1044949471886704648) (lf 1573046) (lf 1573046)) (lf 202317723467824) (lf 123157382692916)) (node (node (lf 99516339626131) (lf 1117021358502264932) (lf 99516339626131) (lf 99516339626131)) (node (lf 42336231399437) (lf 1044949472826228758) (lf 42336231399437) (lf 42336231399437)) (lf 3416479) (lf 16643981412)) (node (node (lf 1335331) (lf 1130522264061280282) (lf 1335331) (lf 1335331)) (node (lf 103367511432038389123694614) (lf 936859780550099018) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3424585) (lf 7527082322370501181480)) (node (node (lf 11611177100) (lf 16846225518) (lf 11611177100) (lf 11611177100)) (lf 6778806339) (lf 3441021) (lf 9150449846254446313516))) (node (node (node (lf 1376393) (lf 136347495727162) (lf 1376393) (lf 1376393)) (node (lf 15235375299) (lf 7674512144379207122956) (lf 15235375299) (lf 15235375299)) (lf 2056403) (lf 136351656640566)) (node (node (lf 14362534034) (lf 137997836484616) (lf 14362534034) (lf 14362534034)) (node (lf 1062963875027697804) (lf 7969885242734605287460) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3227925) (lf 8043555121041219354652)) (node (node (lf 99517413499043) (lf 137999716040740) (lf 99517413499043) (lf 99517413499043)) (lf 66526963769431) (lf 3473755) (lf 1035920280117526568)) (node (node (lf 3959873587) (lf 7674521149379438624776) (lf 3959873587) (lf 3959873587)) (lf 65428391780391) (lf 1080962874132037639) (lf 819754092120686644))) (node (node (node (lf 112161730035853) (lf 1117004865827799116) (lf 112161730035853) (lf 112161730035853)) (node (lf 15436792007) (lf 936825693676027916) (lf 15436792007) (lf 15436792007)) (lf 974903) (lf 126456722931776)) (node (node (lf 18143888236565) (lf 137998104920076) (lf 18143888236565) (lf 18143888236565)) (node (lf 7583965261) (lf 999913472794427430) (lf 7583965261) (lf 7583965261)) (lf 3260711) (lf 7084369465202851627036)) (node (node (lf 26940786663461) (lf 138003205521450) (lf 26940786663461) (lf 26940786663461)) (lf 1826911) (lf 3359079) (lf 8486511172588747358248)) (node (node (lf 12148048020) (lf 891787497707978760) (lf 12148048020) (lf 12148048020)) (lf 136904835915945) (lf 98967321215016) (lf 8855355988668131672116))))) (node (node (node (node (node (lf 548869) (lf 981883681524891700) (lf 548869) (lf 548869)) (node (lf 3691421737) (lf 74774172975112) (lf 3691421737) (lf 3691421737)) (lf 136355549880488) (lf 117659019165736)) (node (node (lf 253963) (lf 8486484176279750525014) (lf 253963) (lf 253963)) (node (lf 5973352519) (lf 936825693676109836) (lf 5973352519) (lf 5973352519)) (lf 16577781975) (lf 119860458373196)) (node (node (lf 10478020867438799912972) (lf 137998105427980) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 131956429430988) (lf 936856480001851434) (lf 131956429430988) (lf 131956429430988)) (lf 3457325) (lf 918820090991296540)) (node (node (lf 3288670245) (lf 138001997414448) (lf 3288670245) (lf 3288670245)) (lf 6510338079) (lf 3391851) (lf 8855491090059883266088))) (node (node (node (lf 1409359877) (lf 8634040096878999814198) (lf 1409359877) (lf 1409359877)) (node (lf 4362575931) (lf 1044942874816839688) (lf 4362575931) (lf 4362575931)) (lf 62129856929895) (lf 11543543852)) (node (node (lf 1812127763) (lf 9150639022727563657306) (lf 1812127763) (lf 1812127763)) (node (lf 120410282221763) (lf 82466593652758) (lf 120410282221763) (lf 120410282221763)) (lf 2048236) (lf 128657491050586)) (node (node (lf 53328528793629) (lf 138004279771158) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564237461) (lf 8191291225207982391364) (lf 14564237461) (lf 14564237461)) (lf 3359035) (lf 7084324435803647606824)) (node (node (lf 26941055131685) (lf 1130522267282505802) (lf 26941055131685) (lf 26941055131685)) (lf 123710025179345) (lf 3375481) (lf 864785690750566444))) (node (node (node (lf 73735) (lf 1116998268757737530) (lf 73735) (lf 73735)) (node (lf 4765294659) (lf 127552476528648) (lf 4765294659) (lf 4765294659)) (lf 132506990739664) (lf 136351522422836)) (node (node (lf 12147990677) (lf 16845283366) (lf 12147990677) (lf 12147990677)) (node (lf 1495239061920055308) (lf 1044949473094664218) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3227913) (lf 136355548954736)) (node (node (lf 15235063971) (lf 137999447048224) (lf 15235063971) (lf 15235063971)) (lf 122609976631495) (lf 3260747) (lf 7527091329569755938856)) (node (node (lf 62126769446957) (lf 7231754255613330292744) (lf 62126769446957) (lf 62126769446957)) (lf 15772442819) (lf 3383707) (lf 8634040091381441675308))) (node (node (node (lf 1155085) (lf 1117024657037197370) (lf 1155085) (lf 1155085)) (node (lf 13758931139) (lf 6051207673089068548108) (lf 13758931139) (lf 13758931139)) (lf 1126035161941164210) (lf 15033172026)) (node (node (lf 50031738724379) (lf 1130525561388253192) (lf 50031738724379) (lf 50031738724379)) (node (lf 6376005711) (lf 114354578341926) (lf 6376005711) (lf 6376005711)) (lf 3195163) (lf 6715425576528734748700)) (node (node (lf 6641602578041397330052) (lf 138002265882662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 136904298930391) (lf 3408225) (lf 8043645199630836695080)) (node (node (lf 12282388627) (lf 738665108900970504) (lf 12282388627) (lf 12282388627)) (lf 13208400242012120989734) (lf 94568469331996) (lf 918833285130829876)))) (node (node (node (node (lf 548875) (lf 8855446060660679245876) (lf 548875) (lf 548875)) (node (lf 8120623145) (lf 882780298319101960) (lf 8120623145) (lf 8120623145)) (lf 1630363545429098538) (lf 126455112319016)) (node (node (lf 9961593097067841011718) (lf 8634112172065223917654) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 5436383241) (lf 7674737324360576057356) (lf 5436383241) (lf 5436383241)) (lf 2039929) (lf 131955086458956)) (node (node (lf 88521223348365) (lf 1130514567077117972) (lf 88521223348365) (lf 88521223348365)) (node (lf 6107619411) (lf 122053173428266) (lf 6107619411) (lf 6107619411)) (lf 3244337) (lf 1080949679992553500)) (node (node (lf 128104447385737) (lf 138003608223792) (lf 128104447385737) (lf 128104447385737)) (lf 123710025195735) (lf 3211631) (lf 7527082324569524437036))) (node (node (node (lf 2483134469) (lf 1008906378800791606) (lf 2483134469) (lf 2483134469)) (node (lf 4362575925) (lf 8191246156226359771144) (lf 4362575925) (lf 4362575925)) (lf 7449960551) (lf 136350985551916)) (node (node (lf 14161191059) (lf 8634112177562782056544) (lf 14161191059) (lf 14161191059)) (node (lf 119860459299010) (lf 999881586956959766) (lf 119860459299010) (lf 119860459299010)) (lf 25636487262) (lf 126458870415456)) (node (node (lf 87046201075363972919820304) (lf 137999044362266) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14094467220) (lf 909835983762571334) (lf 14094467220) (lf 14094467220)) (lf 3522875) (lf 8486276985408123666472)) (node (node (lf 24741897609229) (lf 1130525566220091472) (lf 24741897609229) (lf 24741897609229)) (lf 123709958062288) (lf 3473785) (lf 1035922479140782124))) (node (node (node (lf 1122313) (lf 1035945568885194810) (lf 1122313) (lf 1122313)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (lf 811059) (lf 117659958689846)) (node (node (lf 10256632915856606773254) (lf 1130480481410842632) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 112713566560397) (lf 909817289648685092) (lf 112713566560397) (lf 112713566560397)) (lf 3195149) (lf 756690503197851676)) (node (node (lf 55528357437477) (lf 137999447605280) (lf 55528357437477) (lf 55528357437477)) (lf 9076798002144061571270) (lf 3490125) (lf 8486322021404397453352)) (node (node (lf 11215908654132547092496) (lf 5534689829625983565832) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1603345245797105700) (lf 3506559) (lf 8855446056262632734764))) (node (node (node (lf 81000834017446539126980612) (lf 9150566950839874437184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6912860231) (lf 7453160222693544607756) (lf 6912860231) (lf 6912860231)) (lf 2023543) (lf 16107044922)) (node (node (lf 85232590957988797898440714) (lf 1130485979237498892) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7449731147) (lf 122052099309606) (lf 7449731147) (lf 7449731147)) (lf 3244321) (lf 8264952078723155656732)) (node (node (lf 810742502000967812) (lf 16846225446) (lf 810742502000967812) (lf 810742502000967812)) (lf 52232909840411) (lf 3514795) (lf 8265105207707556298792)) (node (node (lf 4094074917) (lf 7674584199774221926408) (lf 4094074917) (lf 4094074917)) (lf 135255501365474) (lf 105563585773596) (lf 1053941275965210676)))) (node (node (node (node (lf 1204357) (lf 963870381587251254) (lf 1204357) (lf 1204357)) (node (lf 8120705065) (lf 972852292208689160) (lf 8120705065) (lf 8120705065)) (lf 137454725906634) (lf 98967589650476)) (node (node (lf 5435957261) (lf 8486511200076538052698) (lf 5435957261) (lf 5435957261)) (node (lf 1477229061658411016) (lf 8191291194421656813580) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 16712122600) (lf 14362116182)) (node (node (lf 87971467526284) (lf 137998775926806) (lf 87971467526284) (lf 87971467526284)) (node (lf 1728659) (lf 114356591919152) (lf 1728659) (lf 1728659)) (lf 3391797) (lf 8855301932278463594524)) (node (node (lf 127554691563656) (lf 1130525565414785092) (lf 127554691563656) (lf 127554691563656)) (lf 15034212566) (lf 3375473) (lf 8486313016404165951532))) (node (node (node (lf 11074084997) (lf 1035927976699265078) (lf 11074084997) (lf 11074084997)) (node (lf 4094074909) (lf 1044946173351772168) (lf 4094074909) (lf 4094074909)) (lf 62129856716849) (lf 112162266251316)) (node (node (lf 12013756563) (lf 1053968763756265572) (lf 12013756563) (lf 12013756563)) (node (lf 1679437) (lf 7674728322658879438870) (lf 1679437) (lf 1679437)) (lf 3252619) (lf 15435874404)) (node (node (lf 15033704604) (lf 1130512368456482842) (lf 15033704604) (lf 15033704604)) (node (lf 52232641372183) (lf 1044953874094030918) (lf 52232641372183) (lf 52232641372183)) (lf 3227975) (lf 6715425583125804515368)) (node (node (lf 11068316684945203691532) (lf 138004280361054) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1859683) (lf 3375485) (lf 864785693166534700))) (node (node (node (lf 1122436) (lf 1080987063388209210) (lf 1122436) (lf 1122436)) (node (lf 14161600707) (lf 7231790286609372577804) (lf 14161600707) (lf 14161600707)) (lf 2023635) (lf 126456051843126)) (node (node (lf 84023517546408279781031942) (lf 1130493675550572552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 130305886822541) (lf 936838887815643172) (lf 130305886822541) (lf 130305886822541)) (lf 3244303) (lf 6641602571436743295004)) (node (node (lf 88253503491431971867082756) (lf 1130512369127571492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9076798001593970114710) (lf 3490135) (lf 963862685005856808)) (node (node (lf 1466419) (lf 7231799291609604079624) (lf 1466419) (lf 1466419)) (lf 61029808365639) (lf 12885426187) (lf 8855473077860397006892))) (node (node (node (lf 94568470126724) (lf 1008918473428697164) (lf 94568470126724) (lf 94568470126724)) (node (lf 14362927298) (lf 7231862344203410636812) (lf 14362927298) (lf 14362927298)) (lf 8121147447) (lf 119859653066816)) (node (node (lf 119857237680274) (lf 1130493675819008012) (lf 119857237680274) (lf 119857237680274)) (node (lf 1712209) (lf 936856480001851430) (lf 1712209) (lf 1712209)) (lf 3162407) (lf 8855247889082935050268)) (node (node (lf 10847144904496058220550) (lf 138001997414442) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1126021967331868874) (lf 3457381) (lf 8486484150990983086120)) (node (node (lf 12148162724) (lf 74769609572360) (lf 12148162724) (lf 12148162724)) (lf 135255434215622) (lf 128653330300956) (lf 8043645206227906461748)))) (node (node (node (node (lf 1597587) (lf 8043645207327418089526) (lf 1597587) (lf 1597587)) (node (lf 33539064422427) (lf 7453367386077380771848) (lf 33539064422427) (lf 33539064422427)) (lf 16175177933) (lf 112161729380396)) (node (node (lf 3288604689) (lf 1117012562409193562) (lf 3288604689) (lf 3288604689)) (node (lf 99739700883462732043010058) (lf 738672805079711766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056427) (lf 136353804124246)) (node (node (lf 2080595991) (lf 1130512368188047382) (lf 2080595991) (lf 2080595991)) (node (lf 14698569923) (lf 8191246189211708604484) (lf 14698569923) (lf 14698569923)) (lf 3178809) (lf 8855473069064303984668)) (node (node (lf 10994736873683535806474) (lf 1130525565549002822) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1585320401457315920) (lf 3482023) (lf 7084369473998944649260))) (node (node (node (lf 13221601413) (lf 105559827677242) (lf 13221601413) (lf 13221601413)) (node (lf 1581121) (lf 936823496666382344) (lf 1581121) (lf 1581121)) (lf 132507057856721) (lf 12080414772)) (node (node (lf 10537312403) (lf 8855491124144743727206) (lf 10537312403) (lf 10537312403)) (node (lf 44535388872717) (lf 936831193247776790) (lf 44535388872717) (lf 44535388872717)) (lf 3482023) (lf 128658296356966)) (node (node (lf 2617548835) (lf 1130525562596212762) (lf 2617548835) (lf 2617548835)) (node (lf 122610110881991) (lf 999910175333400650) (lf 122610110881991) (lf 122610110881991)) (lf 3457353) (lf 7896017203845363302440)) (node (node (lf 15839109284) (lf 5460866824533992112136) (lf 15839109284) (lf 15839109284)) (lf 7181492323) (lf 3473789) (lf 8486421102795223040044))) (node (node (node (lf 106507) (lf 1053968763756265530) (lf 106507) (lf 106507)) (node (lf 8338874188302428700867) (lf 7969660049559096819724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2056371) (lf 12885426234)) (node (node (lf 117659959222418) (lf 1130512367248523272) (lf 117659959222418) (lf 117659959222418)) (node (lf 1062962225558880396) (lf 7969930278730879074340) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3162391) (lf 8264916049926136627228)) (node (node (lf 99517413531813) (lf 16844668966) (lf 99517413531813) (lf 99517413531813)) (lf 8120901719) (lf 3490139) (lf 1053934678895444008)) (node (node (lf 12282405043) (lf 1044917586049024008) (lf 12282405043) (lf 12282405043)) (lf 61029808136231) (lf 1053962166686400519) (lf 8043600170231632674868))) (node (node (node (lf 918828892453707908) (lf 8634112166567665778764) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 126458200121538) (lf 999876089398738956) (lf 126458200121538) (lf 126458200121538)) (lf 7986798679) (lf 128655746220096)) (node (node (lf 18143888236557) (lf 1130512367516958732) (lf 18143888236557) (lf 18143888236557)) (node (lf 62128917192781) (lf 127557308121126) (lf 62128917192781) (lf 62128917192781)) (lf 3309863) (lf 7527091322972686172188)) (node (node (lf 2751782949) (lf 138003608223786) (lf 2751782949) (lf 2751782949)) (lf 53332690034775) (lf 3408231) (lf 8634085125178692206632)) (node (node (lf 1499191) (lf 909801896485896200) (lf 1499191) (lf 1499191)) (lf 136905372803241) (lf 100066832859176) (lf 8043744285419708792884))))))
set_option maxRecDepth 524288 in
private def p20435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c413784ed11d509be4c189710286264c03184e9047a08fc13744e9810e264c0c189830286012c04f81a509d1151e12081ce89db03f404389830286012c4c9809f024a00f40d2805502f613bc274c24103fe073c5be8174897316cc27b40fd810e03be25281c0810f260c07e8993010e06ac48381a712ba00f403b810b128603ec043898301fa264c0d58907034e257401e8077021e244403d8063094202945da80ef1252012408f86dd019e138425b84d7011e12e45dc89ad13720b8c5e240ef810e260c07e89930356241c0d3895d007a01dc03d84a101de12e44d6836f13720eac4d884e9068226d4143834d134513a625083988973128424f84b881df264c0d589070942127c07789ad09732e0416782cb1346266414089b081df264c0d58907021e244405282b700c6128424f84ed13620b8c5e68547097213a407781990d4d2f3603184a10546066433244ed856e12841d582d3137226645dc812109d92ed607e8993010e260c2508bb5135a02844d883ab13720dbc25284a11326069c0d581c90136257448388eb007a2d9c22086a8976b021c4c184a1093e264c15981ab01422ed236ec20112e113b612480ed053e13a42c98546825b027c5e740fd929e04b407d80f501fa250a096c98309de25c40a181ff129e1b745e68993009606041208175025a13dc2d984ec979f04b4047851109d92f364a7809301322f325e3cbaf09dd03d625080f489df090c11e44af8156036a137c183013e1b74025812d09da13bc25884b709a613dc263808f02ee014c1ea826f0056268c5b08998853b033c02984df0b66130a043c087025f25c40c08992810f12843118983053a08fc04384a100c612bc4dc89711326012c09744af80c60a7411f84af010e2f1a5e6c90711d62f2e0198056978f2ee4250849f02e225c44c9894300962efc1b784f1012a2f1c4d64bc985960aca14ec4af010e189c250849f047a07fc4b881711326260c025814302ea250c03184f709f213ec25884b3096e142c28284d7033e0eec14e89b917720dbc04789ad014202545e3c2b3176b26c41658906853b25c402584a108b6114c1be8399069a0fdc5da8241053a253c04783ab014226c25dac04b0f7213c40e888cd88f22e1a257c087094224a425789b9178e0e644c18333119a028c0538bb4978f12bc4dc89290092021c250823f1326260c031812f825e13c44a78bc5875626c2257c9290092021c2508bb9071212bc032836f128603e40518983119a08fc25080f5010e264c0978bbf129e02540858906919b012411e81ff01ae25c4272814302ea1f1e25d84fe8f53089c25144af87120df431388cd0942127c22e8453135a2e041ab89830f521f1c1dd840d0b0a13042db84af12862f0e07c801f056912be10f84a2853b2ee414e84af081a2f062e485878b76161a3c8c4ff011e12ec26c417189422f02044c3ab1371021e04480871286189c0bd817112e205fc0c2895d11d6010402a417182f6117c3c881f902d305a400c81708f23128422f895d03f605443c880e90f15021e36e894f010e020c31384a101ea03e408480fb0216005c00e80a31222241c016806b09a212dc26e808902f605ac4ae815101751b76250811902362f0a271c14302e90226044808709422f144b88993130626e40a18399072a0ccc36e823d03fe05d427c84fd096612e428284e3033a2f1c4a180f9014602c40698928978f128407486228dbb021c04184a1047e2f1c0e789430a160464258894f0a0604cc0ce80e901ca1b725e3c4a101ea03e409980b1129e046c4944bc58942048c0908bc39252250c5e0c0b101f12efe0e78bbd811e142c288c5b309a513c6250849f0142073c28584b109a6023c17182e50b3904be250809f039e142c28884b10972134c278808f177226e41ca839b025e03ec07e80f5128503f607d80fd01fe24444838bbb807601da5dcc4a1093e0bc4176859d93462e044d644bf897e16725a9c47109562d4c2484bb7807201625dacbb112852ece1af86209763128407c4baf88be114c1014b8586c20c045c24bad86ca12625d5c47309212ea60738104974f11c42564ba5892211a425e85a88a2f16ec28b4ba389822e862db84a2973f0c045cecb99073d2dbe23f8271067116e60ef81f88747128c1d18b6f0b712e6e24284989733159c25ec4bd0b72128a5cbc14500452e56188836517212e4e23e84ac9723031c1954b6f8b76159a28cc4a316de14625c7c3f9171b120424b45598b8e156224ac3f909292e2e09983b4971316b428c4b87895210e42e285c70b2d2e162488b83873e16ac2d685689703095415a4b7f83a62df627b85b30a152dee1438a3096f3164c2714b7784f22dd61f483eb08cd2dce23583d316e3128c2ba8b6f8b5a16f20a2c145028e119a1a8c48704f20d425b2c36d07562d925b6c40716d7100c5b4c48109312d9e0c7805896cb23841b788e696c70d4c1a8848716c10abe12782ae96c3093413c43ab87560e52157c2c9055d2d7e22e84a696bb0a6c1b884a30ab22d6e2e385b696b316a42b9c5bb0ae52d5e22e8b558846129a5a9c5a716a3171c2e2484588c2115c1f947178e2e089c119870e8e2f1c5c1168844969f0c5418b8022969b071c21e4b4b86fe0c3c1b84b4986b60bec5a3486b86be0d84435449188d2124243cc2fd060221e25a3c2710529) (ReplayFast.packedGroup 6 0x2f244b3893901d2039c07e86e1013e026c5f38b65129903fe03680630a26114c22d83f702e2021c040817b094a128424f80ef01fe044c097834f035602543e487af0faa0444370819b0886039c09d892f12561f3409380fc869f018c47c88f111ea024c04f81190f2104ee250849f0f921ebc3ea81110dc2102c18280e7056624e2097c4a1093e0ba417a82f317c623fc4ce899f056606ac1ca8305022103fe0408087094204bc07f82e905ea0bcc4ce83ab133d04be0b884a108ba114c050809b012a240c46783ab17ce015c09b8017075a04ba07fc0ef00da114c22d83f702e202040bd8087094a03fc2218111035623fc4788903086e0a2438f8be7119d044624f87d508521f6a07fc51302e2128422e8453075603940d587c9027612641a787d90f8a0e241af89b281cb018c47c88f1120a2f7c049406d8a26114c22d83f702e2021c04084a101ca25dc46d82f30136044447d802505120a2c142897b12fa25d41578979027623ec49889290942127c089894701fe01b438e829b0e3504ee0b883ad027604dc11d84af022901b608c80ff011e01b4266c4d30b661332088c11101ca236c4bb8289050a25ec4ba82d3007e01ea088c0e511b625dc0b884a501de06fc01e828905160a144bd897d12ea0b4c03c832706120eb408840e58a26114c22d83f702e2021c040817b094a24a44af893112ee0bcc5f380e50e3e11040c781bf12a604fc0bb84f70962142c5f588fb012a06cc0e94beb806601da072c17b094a128424f8981031e06fc4a9813f02ee13ec25b84d717d20394214871c81cb0394073808f03921f225f4c49f0852217a38fc4a111462184073871e97cf015c5f2c033006a04525f1c2ef05e6266a5f0c4b701d22f625efc4fb02422f7625b8bd989ae023a5ebc5a50a6d263627f85630a71255624f88bf10c206640e94513809601344b24093828605da040c087012625542898bcb12c225cc0a1817112660204025817b0942237404c809d1292262c1d58191131e00f45eb84b309f205dc1ea83df130e2d8413e898506860a444c64bd797aa14142a18bc91312102c1b7819f054606945e7c2b700f52f26250849f1791144e4aa808301262584025817b123625cc0a18bcf11ba02644a4810b040224cc0ba80a70a2613f25e7cbcb01252f160cc886092ab024c4b0808717ba25cc5e2895517b12f160a18bd5009605ec250849f02e224cc5e2817707aa0f7c4c38b81179e2624047840b09aa12cc2a18991131e0dbc152824504f126462508990978b05c44998bd50096128427d84b709ae023c5eb8121178a25225eec06312e52f6648d8bd5009605ec04784d7096e13ec100804b09c625ca4aacbd711d61f0608589488127021c5ea89610096128447e805f12e6024c11e87c112aa023c5eb894917b2246c475812301ea263c5edc13307292f662508171126604845e2c98f07562f144c54bd78232046c499817112352f3e2508171126604844c78991869a0e624aac14300be012c0bd84a1093e134c26a84d7096212cc25b84c30a0a13ec0bb83df1322261c5c089890816067c0d78955031e237401280528f8303bc4b988fd12c2021c04b8091131623745e787c117a300dc02b47c191fa25540d787c1130e0f7c31447c191fa1294250849f17022d844c4898505be102c15e87c0979f1294250849f08b6114c1f783f707f62e0418582df179b00e402b4093810e2f344c5896112e6050c0bd804b03fe05d427d84b709ae23f402f8bd508be114c5e7808f012625245e8820297ab128424f82ef05e62f4e4c48b81130d2f4647e805f09420eac4c782f5011e024446e823b02e204d45da8114979f12845d781711266048408c898f075625225e6c96112e6050c0bd804b03fe05d427d84b709ae23f402f809705d2023c5d781711266048408c898f12922f16250839507320ea41a6898d050e261a3edc49f0fae10bc3ed4bbb80920094048826e976b00d402b400980c606ac04a800896cf128417482f512f60eac4bf49b58146029c5d88930819f012404d818d011e134c26b84b1096e130c270800380a6000c06749b1806e2d9a267c06b039e133c2da850c929709044a549a38852184a4ccc4e112e3169426b451396f2033a25dc4bb0a2525760c688d2929f253c49f81231225253e08f812112490026250849f039e2efc2858009009201342588919123e140c5c0819f08162482494c06100c624c2471c0a10136238a483c1f902dd23ae499811f12351446498811f123113c60878bba89db01240f88219019e137c28f44e98a860a8226fc5b309bd09be029808f0a22130a0cec199085e1d72044c49f0e6210bc39740878112021c25281be825f0d3c06e40fd8096023c5df84d7047e12dc11e84fb03fe05d2044c4ed11d625c4044894f09d213ba044c0fd010e264c27688eb130625c40a1804b025e09bc0d2809b01f603d44a18063094204d4483823f0962140c0ce80e509e22efc4d88bb90111244608f80ce84df24440ff80fd010e264c27688eb008e09bc4a78983034a25c40c184e309ee12c4483410b821603d2483c18d0136011c261850b039e08fc09a810f120d2446043899309da23ac04d80471306069411e823f12e206340a181cf0a16143c25884b709ee131c0ba82011252036c055890792221b76013805289db03f401e805684df)) (q (ReplayFast.packedGroup 6 0x2040bd84a1093e012c1ec8b81132203f44d589a9034e0bd40908959031e238404d808f09a6135c25884b70a1613ec169c2d309c50f6604383df0286012c040817b13360f641ed819f0a06141425884b30a1613e427181ff047a08fc0e881cf086e02544ce8bc911fd0f6e217808687b3021c1ef89a1010205ec25281a70356255c47f818f1792110c4ce88e305d210dc21783d78286012c250849f114a218c38d80e90962023c28584d703aa12dc11f84fb047a07fc271438d8942127c497893907be2e0449b421f81ca05c4494806d07aa0204043840b043e24bc1ef8941126e0e340d3892d031e234c5b0827d126a0d0c148893c871b050c02584e8843f021c072806d01020f640b8892908160e344b6899112ca0f6c1eb851312de231c20582ef02f6129424f83dd0dc206a410f81a10f6212c40df815f0856142c3f7822f03a10f7625284a1093e16f40a481a7037e1f2a1c6c2ef07aa1174090836f071a25945b0827d06860ca21c6c4a1093e177c1258271054a150c25984d50ac2023c1c6809f01360e6c4a288d917ce04da0d0c4d30a06067c0d0814101d22544047818f013623621ecc08701ca05c4494806d01020f741ef83d90b1a06a437088c91322232a38dc4d30a06023c07481a28dc3178425645e388d22e9c2f0c4a316b61712260c4c10b8a12b22dec4a50942127c21588a508820ffc453889d08d20f3c5d385b796a215c22c8c99d132226ba2c7cb6511a916360a1804b081613a60bd819f0a06141425884b30a1613e427181ff047a08fc21581d087b301b404383d901ca050c025840b02e224a4040817b094a128424f836f10a610ac10f88a508820ffc453889d08d213a43e5819f037e057c28288090966082427c817489d3069c273cb71079d07362de84a281cb05c4494806d010e02040bd84a1093e257c498804b07be25dc5c08991039a25e44bf82ef02420dbc04784d309aa135c25884b3096e142c2a184fb01ca05d4169c1ff047a08fc21581d481cb127c25083df12ee2e044bc82ef002610bc152406d82e2021c040817b0942127c0368b81132203944af897f126225e417a811180ca0734025899112fe0484088808f177e135c11f84b7047a13ec0ff8178839b026c04a88db179623ea088c99112fe0dbc0908065009605c40d280ed011e026c04a88db11f62f9c5f540ed834a019402584d509ae12cc25b84e70a8613ec0bb8011002603b414f80fb056e01a403e88fa81cb01b44c88171010e02040bd80e501fa102c0e4892f022225b20e4c0630096050c049819f09f2071e2da85048223021c0bd808100da039407e840b05de018c25284a1093e116c229812106de177c45087cb07de0ff41fd81bf02be229c45288090222084c5df41118942127c0e6886d041208ec41540fd80c6264424f84a1170205c449c8967135204840a182f501fa03ae04d809511c22f2c48040e580c6264424f84a1170205c40bd81a5034e06ac0758435086e071c0e480e51272259c4d481210096024c17a879081ff25c427d40e582f6128424f82ef08160444072804b01fe177a072c17b05de102c08880630942127c07282d3096e13ec0498969125e25441b7803d061a21b403b834f8266090a169c4a1093e135c0478121070e04741c5892d113224ac436803d026601da088c063120a256c4b689af007a012c03d8093056e0b4c27c89970966092427440eb932205c40bd80eb05de102c2198591096e13ec088896d025f012c049411182f61294250849f025e11041fd85e102222282097c4a1093e178c4528111812603fe1b7892e81d706ac0d381a500c6264424f84a1170224044b389591352012c049803d05ea13e427d84b3096e139c26b85910866066424f84a1170205c449c8077132203ec4d482f50242023c075809f014a2534278890e80db05c4043808102f6129422d845307ee01b407f8111034a069c0d4813b025e11042218bc9069e102c4cd8959007a063c03d88e105a60a144ca434f97c6018c289849f086622dc2c78591096612dc2a184fb012625944b3824b0542066e1328b728277069c0d280630a2605ec250849f086e2fa40e381c9033221c4450813b085a2f240cd808f01d20e2c49f83ab0485066e031851309aa135c25984b70a8613ec049896512ce254412582a1007a2f3a09dc0630a2625a44ce893b01260bcc5f084fa825f127c5e288be822303fc03680630a26114c22d83f702e2021c040817b094a04444978143012613dc27c84b10966142c282819f081624e45e484431276028421b8954822312940368111037e052407f80630a26114c22d83f7010e02040bd812f088604ec0cd834f086e25a40a1809309f212cc2828429033d0d3e250849f0e3e01d4159419b80c612844d28be312ce028421b814301fa228c0748860825f12940368111037e052407f80630a26114c22d83f702e2021c040817b17922f8c097813b12ce050c04984f9096614140cf84290e3e2f9c089413b8942127c205885f114222dc10f80e716e61c74132807510fd04be25281bf02f6128424f843508820ffc0c781130816217c45088b7118210cc1b7846b0b1a2e9c25885c50a1613040e885b70f51044e4b388e10126026c5bf411181fe01b4031845308b60fdc0b8808102f6021c25284a1093e1f243d787d50222066c20584310886) (q (ReplayFast.packedGroup 6 0xe9c4b4401180220bc424f84a11702267c1428289132e0abc4d742f180220bc404d898e85e300444dc89a905de25fc205896d002226e44bf806101c6127c4c780090306024c1c5875e80230dbc008809b013a1582008c36f0a26021c250849f056a093c5c0850b024201842c682f107be00422c6c08712ca13ec4c3451386de128424f82b5049e144a2b0c55b1792262a1b7c36f0a16048403089ad12f215842b1c09b131115864b3898909f7060c04942f1808e0bc45ee84fa8ab7026c04888fc89f7011c27d828512c626140a1818302ed144e1b785128a77072417789828a53128424f859c89630f64258894281a30ccc05380d08a4f24a4498814309fd144e4ba8285039113fe3c8817689cb026c0ea44cb8136000a14ec0d70a1d004614289628007011c001856309fe05d400880050539000e02384cb09ca000a285c2f5177103fe07f81788a0b0d0406e44ef8a6214ea266c4cd011d022604480ba89d316ec29443d989d205c45d783d889d313a4499895d09de2424274817b07ad13be05c84ef09d2114c24f8505042a07c4362892d092e26c44698185125d141624f864289df117c0fc43d9893e196428284e902f613bc28583d91265142e22f82d31762042c0fc801d002e03bc0b3450588be07dc274849f040e190a281c5bb0ab513de2d685aa89b3136404744ed8aae15bc2e744e98012127c30844db894a0c1422144c788f60e0c25644c589e2090a25bc1dd044512ce11183dd9746149a075c5c70b8a2e9a044c4db0b6a131202cc4a108be116c22984a5093e002404383dd0e4a1cac39885db0bb20224075842908620fdc39a87331702110c02c84b309620b4c0b882030e4608240fc8720896703a41ed809b013e163a258c931081624e202cc45d00b200d601a8039065d0f760048181030e06344a888d9006e016a1ecc181125d0e2e074838b127d0f5e01a805a85a702b45d8421f929a046c49041d1928e046408d893102e22462072c0e509da23ea0e4c4a1093e25e45c089768127012c04784d7096e13ec26984b10a160b4c04940fd8b4a13ea075c49f08b6114c044873107de0fe4214873281cb06cc0d5895281af169426340cf8096060c36e40818942127c17782f312ce2e044b2406d8092023c4cc80d68013021c0bd808100da087c0678967093e12845c0896505e6245c02483d908be114c1018bc7047a08fc07e895f0012018c47c808f1792134c4b484b1086e142c0ea40cf81ca01b404380810942127c22f845b08a6080c5e3823d01d62e0415a83f70036007c1278bb1019e247c48e828500ae2342067c929047e05ec10081c90a222d9c067805711b5072602584e309ee12c428581c9014202541eb83df103210a40cc81d081d701b4229845f040608f411f804b01ca087c043808102f624844bc8201028605d427b84b10a1603ac0e4c42903a906862e385268277093c17040e580da117c22980e5040608f2072c06d01ca2464072821f00da021c250849f08b6114c4bc8b8107ee257c24f84a11702117c229820307ba25da072c21f00da127c22f845304060394490896704021962072c06d178e114c031823f010e02040bd84a1093e116c5c082b507ee007c5d884b30276245c072896501fa063c17981a111b104ee229845b093e12845c083f708be080c0bd84a50276110c17b8bc90756253c0e484e907ae267c17a800889d3127c1eec3df040220e20e4c91f11de0bcc004413b82f6127c1ee891f07be22fc0e4813b035623ba1eec45308be080c10083dc8967114c22f8203094a11041ee896f0402249a1ebc4a1093e2e0415988ff0596267210fc21f010e0bbc036808102f6128422f845304062f1c11e823f0966246420583d7001223bc08589130a0606940d38915007a01dc0998395124a0dbc2744503881601940bd858d039113a6250849f0d4d0f5e043806d178e12cc48c840b08a6117c101823d0102128424f83d701ea042c09980ef11de0e540d5892507161f2a1ebc083010e01b45e384b31232102c10f82ef00ca02040bd84a50942244c4a783ab08860f5c49144b380da2f1c229845f040608f410f8081010e1294250849f0966047c091820109d214444a7840b0756110c49d8437107913a6250849f01ea04cc1ca897f081619621ebc43707ad12ce0368bc708a6117c101823d047e049410f804b010e0bbc14c8065010205ec250849f0402033c25984e911b6102c00484e31056233c27d810b096e234c26b858f11c6023a274c45308be080c11e823f05de05ec252849f031e06fc5e58bb509d2102c00487a509db069c47b44e9936a254c276890c8967129422d845308820fbc1ee840b13010f7624f883d085620e210fc08705de0194036808102f6117c229891712be102c1018bc7047a08fc07280fd034223640c7896e8343012404d808f177e2eec26981a511f212c427884c30dba242a07ec4a1023e048c497896d17b603d2072c95f094a127c0df8951034e18aa036c06d02e2021c49480e5043e0e3407e8967085e06821edcbbd03a5068604083d9010e25bc21581a087b3028404a8969179223e20d0c087093e12845c0896505e6144c040817b094a0f640e9850b096206843e588a501de2f2422143d9893e12845c08965034e06ac4a888f9031e2f2446c828912d103f6043817100da087c1c680e51252) (ReplayFast.packedGroup 6 0x9e22e0c32908ae12622dfc3cd0b7b14742c445bb808609aa165c2cb060d16d61ec84bf087916ce24184988b5b0c4c19545ab86260cba2d2c4a1094d168e24f84a6865b0c44196459f86220caa2cec2ab06dd16562b3839e8b2713ac20a459182be15522c7c0c5065d1636189836e8b17031c0fd458580ca017c161458380ca018c2be4581818e07f2161c2ff058515f61dd8410801b012c29c8bd70f8e2f6400681768aef00fc03c413b856604ec15a4575813a024404d8a868adf0f041694033806601e22b6c0b101e5158e21182de8ac30c641c7836e8abf02b408480f28ab705a40b581e103f102661e4809884b3096412b84668aaf0c44194455583be07da259c1dd096515461748a948a9f106c169454d866603722a4c41f094d14ee013805289bb036c268c01700ad0f761ee82208177093413b406b80d602ec26e84d0871b14ec1c640a78402029a2a1c43f094d1506010826a8a7f05140b5453d828a05ba29dc4fd08620862271c01d0166241a1cac4e3072914de03584ff09a1094e27f850e84a3094c128846685af00f40dd82d700f514d60dd84a68a671784254453189f60e7a297c4e1082513fe06b8052899f017c267404f80be013a1a9c04b09fd034602580d086a30d441a943d185262dea029c04700a50a8623583d082eb012c0ba419f80c6067a035c05f00d509ce03282a0809b01341394177809605da0bcc04b02f1034e02480d281ab012406a429f80ca0a7a151c065054514a617f82c083e711b40f941a380c6068a152c06505490f4e23583d2879b11ac1e643cf88d60f3a293c5ad0b01148e2d685548a4316b429e451d8b5a15d2289c5bb0a9100562d280148a23169429044dd8b4a1372285c5330a5d1426299851c8a0f14cc28444eb8a6613aa27dc56f0ad913d62b7855e89c715bc2ab44e18ade153a26bc56f0a8113562cf858a89a7167c2c144cd8b3e1532265c59f0a7d12d62cf85768963171c2c244a38b8e15f224ac5310b29114629885508863164c29144178b6a13d220ac5c30945104e2e084a287b316fc25143958b46114200ac4b500290e3602584e2814f029c02489108717120c5d6437b893e10521bcc4a106f10dde250837a86df12841bb42f1893e105a169c49f0825087e240849483a3095413b40118022239a0e4c01111c9067600888de82e3004446e41678022236a089c01111b1044600888d68217004446a40ff8022233a076c01111a5039600888e881330f1c011408f8836129a044c59f0a0d021e21181be8107108c16c4081875204da037c1830995000e08f8201000501461078846809f133403740118942127c0278bc3002224c40088933125e060c24f84a1009e2e0449b829907b2116c229808700120fdc1c6819d0e5e03bc5e48050809f128402780f9002e00740b8801107b2021c00480ed0132042c077805901ca059c0f58081081606ac4804081894203e405180f501f60b4c0478083121a020401380888133023c00883d903a2102c10f408f8132023c250849f1786023c24f84a117020044023892f126e24cc0c1808705e60f7c293408f811e026604c809b002224ca047c08f00220f642188086811f023c031806512f1023e00883d9009e03b40438047011e134c2d984c30102102c27d896681db26244b9840b1325033e1d483548133026404d87c10ab5020625080f9015a25cc48680cf12bd0146144893a809f12c4008c4a1093e0044027809b013a156c4c58bc90ac6021c0048973081601443bc404f802203b4043800901fe0bcc040853b0306013a07fcbd5132503b600880ff010e0024076818d009f011c02784a108b6114c24f87590ef210bc0cc840b08521ddc0898b8107ed03b6004808701fe004403080e3008e128422d8453093e257c0c18779085e10a43bb83f704da07240888511011e03b41ed40ff81fe0044250849f1316264c004896106de0bc44b9840b030a1de21b7c9611326128422d8453094a127c13683df07ee22844288973081606644c487c91792070207fc0ff05ca0ba4171852885e3128424f8bd281ff0bdc00884a1094a110c043800901fe0a24043800906de0bdc252844300c2038c02382f1011e04844758991131d0bc626a85b50a8625cc24f84a117022624008806108160a8c17e88a481ff10dc0c6877a81a303fc04740938a6a01b62da854280230044036809901360274285406d80da0bc4250801106fa021c04983ab01a226445e340d1801225944c381831296090c301409380c2128424f8969131626741c581831702047c4d282ef012625ea036c2f705e2128400883990666129404382e9088600241b78991067e01b421b80d1023e03a448b81830ec103461748061008e023c26b85a509c203441498183012625f2036c06101c62584475891b014e0804036436f85ee1294221845b08a6127c4b2898707ee060c21b856085e30a24136801100c2011c250845b08a6021c1fb82f305e214dc2d284d7011e0464074850b00120dbc1d5894507be060c3ae436f88a609b422d83f7094a25a422183df0a250bc6250839505e20914125836f0942127c15a42f185e612841cc8333072a011c139828b07be0bc22b0c785085e1e1a289cbe910c1142e25089490756262a1c5c59112450dbe1458289134e0e9c4d240d1808e12844b28991122e03441cc42f192d6)))) (q (q (ReplayFast.packedGroup 6 0xe0c1c087fe8e771cec1188720974718f41ae863897330dac1944b9186be1a525c1c64b040e180a40ec47708ea20725c0cb81047e2cac102865c97032cac3414b7f856a0b7a5bdc24f05612d2e104865289eb0a6c27a459586fe16545a54b6f86220d941944b67885610e2599c27112191cce5d0847908560e0c3994b27964e2ccc1428a3a96cb2d442634b5b88e208e45d246e3846a1b8a585c23502a62c2a5a9c4c7104921be24483c508cd20b6416886e966f118422b83f69657084c104864a96432d642484b0b839a2c1e5c4851d03e62bc415045bb862616ea162c26505892bce2438466929f11a44a745bb865216b412785ba95e3098405c832e95330d641944a9586262a4e0228041065d26d64da894e950f2e0c46a499b84ca263a4cbc99b178226e2375c9970dae08c43754a19845e08dc11a86da93b708d40a98b7292e725cc32149b9885e11e425449b5877623542d485730b0e0f3c0d6857c93670c1415949af87b2073425a8b89089f07cc22783ce935b266c26a85cd130d26ae1c184a893530efc217895c934f0d844a746e187061b824d2c489040526861048658932b12144cf48d389122652162c2c511a60a824cec46d046a267201ec03d00fd26264c481cc91c7116424b425b84b6238a4cfc3ff092d26760a9898293370efc217840c93330eec40c499587f2125a2a5c9950a95265e11c82330f19265628e83cc932700f403c49918a3607ca4c7c3cd07972d6446a425d84ba0f2a4c5c0330385262628e852e8dff082437f4987885e1ea2416c205105926161c086e093070eec27348e1877623824c0c2c906520c5418982b492ff12041fb497d82561ab24bdc48707ed25e623d83890dc125de1b086ac8bef04ac2fb458f84d2163a2c4c5890a3a235a408c46908d620422cac5030b2905b600d816c903f082440f49758636008a3efc20d0fbd254622484908deb254437a43e382fe0f8a4b9c2130cfd239647282b4820f164c0834971877220624b7c301123125b62c3896b8b3210e24b4c479085612a24b3c72b087605f41f143ed89020fb24b2c429085e204a18ec31d08cd258e1c4888892c302ac101495f842a18424aec27107c1256e13b83f692b30d6424c495788522d4a4aac4d50b9a12aa384c229046e1c224a9c12b1231254611482370e19253e25e85a911a91bde37b822d0fe116f62de83ce929b083c31847ef8fde1f9411686ea9297082410a85fe92930c042da49478c8e251631a820d0c61250e1148237045e1c12378c7eb045a1bc23f7c233044e1ba237ac7ef045a1bd2001c1850005138e05584e2899f0254267490d88f2243241ec22b10791576050855c8a8f027c2a348f785ee23da483c22d17512416482890689eb10a427a494196162c1c1428a0a927f0bfc1cf493d88da08a41ec493b846a06de0a981b692730494121493786d2126249ac3b90a5d24ce1fe8b8c926309941e9492f877614ba496c201124d24ae23183f2925311941014927827e05fc0ba49158452089c31a4713844e08b43894903842618ca47bc28912290f4647b8a3d07a2290247bc90311ed14de0128536868f0d1c1cc492586260de2491c3c5004514de04885369243106c1e382a905a5247e01f8076923b0f7c0bb491b850228ea47dc13f11f524665cc83a4922f0db41c8491596420a3c59a491386d62446188832e921f0a044ee47778eee10e2486c42b07c1242e21587a887eb0fd414a490796420a4459b4905850a0a2c595490385160a245a0490182860d4a20bc4170a1923fe5188283144d23f621084a691f705f41a948f9946a0af44e648f7966a0a4c59b43f589ae16c21f8c3f508aa0fc247ac42300ea0b82478c15307a515961dc83cc898313042b24531895a14c42e748ef890a125a1cac47f072a2dba475c13f02ed23a62fc85ef042617a2473c04902461362472c31b11c7097423348e187b2135420648df8c3201a42f548dd8622236e245846691b30c5413548d787760f32297c265079913d61c084f5089a112c2068bc1095113d61c084f50a5d2356238849091a308e446848d389c215e2468c069119f0f6426682c6919710a42dfc3bb0b7e1032297c38106e114a629785289193109c1df840c918f108c03a81c0917f14742cd48a782be06f2452c0570321228e2058af291430bf421c489d913a29c415c8a6c913b0aec15e8ab691330bfc5ce487f85f60e7a1b3c3670b6512ce07384b290e32d44255486d83ba092a28dc4b50a35218e1b1859e90c30eec1e74853804a014a428c3d9097e10e241ec199044a103c415c4d50a5920661ec84b5079920260a7872a8fb7135420747d98bc212aa125c22b04950f7618c837685d711242268338849706641ee409385d6092c026809305491f2e1d483968f830bbc12583df00991ea623c84aa8f4b0b342534791969e1cd23c3c7871432061457847878302063450240eb81d6169a3c2c3630ef70c445c8477987760a823bbc4bf0b5d15462a88a9905de2a4a2a8c2e30aa11d764f0840b13b51d6602280228e6b0f0c2448466833f05040d3819e8abb10dc0ea44f589ea173c2ae84d50852103422484a88e672d44254473186022e1a395c3b9079d1c7e25185708e3b0e8438dc4fb0b9d1b7618c83788bbf02b407945db885212aa2ecc3130651171e1b485ac8b8b106425345c384aa) (ReplayFast.packedGroup 6 0xccc1c88a4909a203721c8c333066a0cdc52f8a61179a0ea42d5839095432a8414489be83a7069c0be81d29203018c4804c9f823a046c5308a49074e0d041cb4c9d80c6294a64dc17d192f060c5318c97149d32665318289192f26c44df4b2585922dea037c06f14912a861408bcd14ad29ae02b89be848f0f7c12382f30099033e0678356944729ac5118289164929ae140828514711f9664a822b04621f92533ca67035e069c5354a6794ce06ac5504c95845e08d411487a6922b245432f822f0c65324e3488637042619ca4a9c23312a52b46568818b1409324630586030256179205bc0b701e52bce20c85a2944f0a241408a26940f0c44579490785fe0e922c9c593120d238623588e092571164495475d8eba274a4fbc9f70816281a0f4c021003e07a2647c3fb0325323600f831f191703cc1bb4b219642235a644c2e105ba098414c88ca990f08e425e4c8587ee07441694c838cf6084c31f4c5387ee100256dc3f708090a7614e81d487630854306413382660ec2559c64702a61af2464c1db033208922a0c40715650dee20e83c106f5109e2138c53119112b619f81d0882f080c60f88dd01b906d62ef8376831308ac0da415793de0a2c56d40198032150203fc03b00fd05065a5863c8053026c0a08029034e06240e7841702ad0cee23d833b09593206431836318ff010c1944a1987822862466c42b11991f8e18282d88f430ffc24e449b86d2126a3c4c7890fc605343d0478982a2053c3c4400583060012556c0e5094d2aa655689d505162aa263ec1ab039d31ee07a80ec98f3054c2734c7780d218ba63ac0f318e3005c6384c7384121912539c06300c229ca638c01f04d531be010801f03d209424c8c99111e131b631e83830c7131ae05880dc98d3077c02081f8801f003c009835298cf0bd4174839e98cb10840df4c6385560dda216c42d070a12a2630c0ab01bd317e022816e98bb106422048e391c607da1f9c3c304ea0fca273c46b174a11242734c5b818e16e262cc1490aa9023e24f808e98af10a44b5886098ab0bf413288bf887222fc1e64c53857210e2628cb2107a5313e1e083ee989b134c2e643f587ea1242625c2ad06dd310e48585b70e552cf61dd84b518860f3a4b6c96d08191f6e23587da85db0bb417382f516791456228851498930a64169422383b608a41114b29850a2ca2623c46308aa080a622c5730e56310e0a481be92cf108422042b3877217242e585cd0ae6149c25f896682770acc20f89b3027501be100806e943310641bd456380ea158a375ca190dd520462368810988302ac06e479180421e424c6c3df0f8226340bc400589fa1324029800502ed30fe23584bc987b057c0fb4c3b83c607e261cc14907a530de11684bc874304ac1d04c35920a2902619c0d904f20d52618c0d90405224e2388892981304cc08b4b8186260c5c07c4b15962a2e025d7c38317392c5658a8baf181130be5e08602836b06640da4c2d844e1e2a615c38f0db905c61b0874281ff0a6c4d6405982e2016407f431d890e0c72614c3f115660742600c0f1180120f60cc822082cf0efc217883c80b301640d58166984f093c01147ab846a08a43d54c25865e2e4e23281f8907712b45c9883a962b2ebc31a48db83be236a589ca1516260a1458a4c23891230642334c21849a306a125c1db04952e461b08b90983f080c05a8466983b02f40114c1b83c2078c0114c1983ca079c0114c1793be0cdc5184c15969e008c05f832a982701d416e4c1186be193a607c35f0c7120ee23c883a981b18ec1c48638968f0bf45a34b8397061a841c48694981712342334b818c8e2e043414c09842e17f2603c683180b197410586149807083410b85fe98030c841bc4bff883a168a5c3c429170d200e1af8802956f04ec16e4ab3890e0fba4ebcab713ae0a245594b2b8cba081c30a494596562512449c47b08f2224a5fec45909312fee126827a97f30eec2064bf7832a2f440c94bf588e22d625f9c80b03ed2576213895c97e31094253496b8ae625aa1b9c37317412fbe21486c68bc317844854bed884e06a25f4c655041218fa403c209100d2c2e2358b0a97cf121c23389238786248a5f1c20f0ca5260e133832e89db0114135802102d50cee276833a903f02e440f482d870203ae07588d4903f0984198480b82b6058c01147678ece08343a447f7885206a239ac31b0e691f7e1c086aa887710ec10987de8877207c3fb41ad905a202a0d4c46b035212f45d089830b3212c421d81a717a906a60d485990ae6161c43081ad17a916262c48bd496b312445ac886090e321c42cb4be188d6139a5efc36509352f7611a81cc926310a449884aa8e6310a43984bdb81b60d5226bc4d70af11c7638e84ac926316dc43045bd82a624c20d8c26116e506a61dd843b035206c42de8bd4933311ac4cc4b8387020e0c349495592aa2f52102cb83040a08442ff4bd58776103a5e9c0dd04051b8623d86e0979f053c2fe47db87b20eec3ed4bc9840a19425e3c365043d0a5e2bc84d7052d2f16235898297870bf41604747842e1d1a5e0c20f0c952ef65de839e8ab30a6413082d886e715641b94bbd89f6168248cc93912312ee65dc8bbb807e04525dcc07b02292ec62578b62975f084c10a86029703084430a49479702251a5d6c0c703f12ea61ad86388fff)) (q (ReplayFast.packedGroup 6 0xdce0738372873b03a413543858eee12421bacbb106510d5623583b913110d4e1dc83e081a7034c5984351879e146c15a434d869a230c21788c4869b10a421588c086870ee44b48c4d12190cfe214896b11ad0cde4388438866b10ac05840318062299c534430b86260d8c1c78c2b0ac2093c17cc56d06a10bce1aa80ab17b50b261b485d8856b076c11481f285472ff40fb427f86d21272139c37d12d109be0a985730a2e113a12ac20b0c69091e1ad837f1739091618982ab036a0cba0ffc36105f20e1454341d383a61b6c11386d883a708c41158704838f288415d8a1e8367227455a403180ce299c54f81b3154d00be012802f006227a20dbc25904ed06be06180bd1245068e1fe88ee833f16dc46b40af815e25d20bec40f105608820bcc4210b4903de1168592815b02b407b403b807601e20bac25904f5050e568818502fe27ca09fc3c9002504c600e801702d504be17f8438824309a4197411b98d2155208cc4230385041e12782b481d3007c00d80ca801b00345448a79034e2a12070c8870706225a06ac27107cd034e511828f145902d647981068167017c0d583da81630ee445f40a3862611c42d6832f06b201be1308b2080cb076c11b8153119206640db810303e5018613082990ac501360cc81dd04560882025c261187100de11587e880270aac2a7400f8846304a006c00d160a06bc56c400d836606ac56a4007883615ba002c00d000a29740038a59006e26fc147819e801b00340028a5d000e296401b89bf001e292409180b0801f001452e800714b200dc4df8343027d0036529800514ba00340038a5914aa294401b89bf0306151c48083d5051e2d8452b4005800e296401b89bf14aa29440c18547000a0f545b08a570056003c27f8544801f001c52c800507aa09e4122801314b62994529840b14c600344768273056e150c18540058026296c532804b14a6102c5288143001a295401b89bf0306001409784f90a02071c0368495034610cc21a830b056e0a8c1b680e9001d012e0068a5514a200dc4df81830a8e1d6452a8a510a8e004c52d8065006e26fc023800d000e29640c183d516c2295c015826e8027001c52c8255001a00dc4df8a5514a2151c52982770b860f54030835314ae0a4452f8343095a29240918a60801b001c52c8a6505de296c29c81d0800f0014003808d0019001e002800703fe13f4051800794a22a8452e8013006e26fc52a818302f212e4261850109de012c2a3828b14be00140298007193e0134526833301ba292409187cb14c1012e002800d80961534006401387be2992006c01314aa29442a3800d14c9012e52a8a51006e012a030c04914322c92024c2c9061500de5318a5514ca01845248037149a035453082f51362293c08d80490a8e2944100892701fa32745ec406180c20ccc4d88a4f14ca01bc52f8343179a296452a817d14ad01be06a8a6100de26c45278037149a0e7452a8187016613cc25d84dc8167151c098406f806e293408e80d514c1018600280dc809701bc4df400f81f2292a002c00514b2003c009c2f314c9003e0098a51000a29640078a6507be29545298c9b03a604bc52e850109de1f041238a5b055e295a007ca650096292c0078a6106ea296c1b6801314a2001452c83df0126102c52940138026151c52a4013800a29640098a49066a297c199800f14c2018408d87cb149901860098a4914a20804199800f14c2012c525806100ca296c1ba839880c329545288013149201245ec80fd14ca001452c83df193605e2007ca5114aa29942a380131492048c0028a59066e00361ef8c9b001a003c026404b94ca29440098a49023e01840028a5907be0bcc52a804b016626fa002c00514a102ce52a8a530a8e060c4804005802629241008004814708045284005802e29ac52a8547003e09e41ea827701462de40028a508163298419f813e8147004c52480a30666034a009ca6514aa294400b801302f6060c0ba40138a8e048453082f50025012e2a383df11f62f4452740138232012c0588a4b00c22f645eb84d90f8e02cc52c83df123a034400981ff009a0ccc07040b3816a02cc00f88ed16ee298a090c01f02420bcc4888a588243012c2a381190162292c03080b50166007c26c87c714a6050c48e827f14b104660588a4b016a02cc00f8121023229845268037137e09fc52c828905160a141d38a5d14be295c18483410592134213fc8ed069a298c5ba827e92230d3413b48eb83ca2cdc437413f8526297a06ac0d514b2298c4d88a4f14aa061c5288a5514ca26c45278037149a04fc48e80fd0a1e137626e8a5281ab035400d805681ab035452847599202294a06ac277069a00dc5268a49023603522a3c09f0136293401b89be89bb069c2a3419f8176295a0bac055137d00de5318a5102ea296401b8a6482eb294c4d88a4f00ba295409f817b09ba05d427c81c7033e29942058a5b179a24440e844dd83fe294410084dd1491074e21b80a114a2294c64c8c9b149e04bc5be81d286a7018c0a188fb192e0d4a29cca6505e60bd452c8a61067e167a27ec0db149113461bb839881ab0ccc06a8a63136224b452740d589fa2de410080d4874f0a241458a5d074e297a1c8c2510eb104c61208130806f295402b8bcd14ae0e4401b8a4f02fb29440be824707be14e43e388ea8723) (q (ReplayFast.packedGroup 6 0x2e84179836103421f3c4598835009a215a0bec17d09af077c24482030aaa135c0ef8489040625ac08d8489124e248c0eec27512f505f63fb8471174a0d7c331864f0c421a5c34d81dd033210a41dd817c8fef1fdc179c48706c60c4443184f306520304179827518422fca3fbc94f06c2189435887f70d59258e3f582670fc9250e0f0833b0242306a44ecb0d071a2c0a41fc20d0cfd176e2e485da8ec3119418b831517e51d163a282290ec11cee11582350fe11c9e39d8235045e1c9a3f7c2350f7308a430d47b3925607e238ac7150e1608cc41f47998f661fc41158798837f108c0df4715844e08b438a43b3885214e2084c10907651e2e32d820f0c251ba606f8c61062e0caa0dfc15f037d1b5e3c586d704561ba2259c22d09651ede4a187ee8f5f1ee411882270f5d1eb63d687b690b711cc51840e181c20e044b147d18fa2216c02688b68bbf08dc11a86c8816f02dc2ef81f88fd71e7c0b1815b0f391e7e0fb81fd0186306a3cac9cb0fd608ac3ca479d983622740fc478d8f1a08c4113879c8f1b2054115879e8a0332542808c2d0f19237e46f864c8f1708e4116878a91cf07744734a3188ea11dc4124a2d871e0dd20e0c1c1037d1e5e4da879694570df44964a27931216b2511c86301d224ea510cc730cb5287e301820d0bfd28762ff82090bf9286660d89f3867607e24f4c20d0cf51eb611382310f59279e0e18bcb032d272e11482350f5926fe5a783288f2f1e5c11587ec936b08d411487ae8f6708d411487b29363085c2f24841891630ca0e0c99303810e861c183a08f6f1edc115883e8f731ee4115884092a7084c32041d383a6254c3d3c22d04721e9a4d5c021003605aa392c6b90d4603fc34547218e4208d41148724931f16ac63a892493130c4c0da47218e7208ac39043b1876218fa3c8c01b0f2125d6101896b83be037405581f892bb0d7c303433b81920cea261c46109860caa4a9c23303a524ee279893a92a331fc195493b84d6155a496c2990b1924a6189892886e70c3c1c483728dbb127c36e433b8182008a066c389061e080c066833a9253128454a853c8d9b02fc366492783be16e44b0891c89bb13745e9491f87061c7248ec80b0aa924460608be686370c6c5f34903969e22fa40cc429025d041643180b902090dd618883748f8f0d8c2ab437590c60d8c1ba410592720412296c22b187d135606388f306550ae63e38075057102d60958069016910462358818857b0eec295852d0a3a022426a82a112760af42084901808a2d3a47cc57109622f5215fc31117cd0ae62d6832b062e23ea0e3c1c711f20ae415f89ca91f703e408a47c78b5a0cac1988317062a03e43e348d9818e21bc198832b008a236247bcc6f04d51f1e3e3826a8b7716ec2c648f3818e2e4a476c4231679239e0cc817c831321840c4857a907b08ac41e48c9853616fa462c31f1896008a461c09908cd22fe1338328913b030c60e41c7838e271a443c28515ed21c61df895c90770ee44c7437185720dc22c5c0c71076162a437c0c70b1611941954373845a0dca425c0c7065d20ee232832e9057031c198411980ea04623f2c0c718491f8e1dc8271079a1c7c48647e18302279a3e5c01308c216723e3c04317751f0623589708f5315c42bd81a10a0e142403246d58daa28f45948b348ab701142ad475584562dca381c26518a11b5647b8a2714611b4617d83011095040e3ff810310090626283818885d30ba417a82ef16711b365a7832e86432a9c558840b15550c7e190831f00450146119822d102a01443aa42e585ca1b3437e820f0e311b3610582170e050b9636686d5041a1b420d9c89d036629bc15f8aba85c70b9417482e3165d1dde1328bc28df308b411486f88eb30d7c34e46818d02084c32243c7982e29120d5c15f03f9040e1c48800814b2cb4584840b164501ae1e382ad05e100b6016809503560294081806a80c7018c5ec470f88ca0c5418b880b0b151c2622c846307dd0b7616e891f05b11c161558006872b0d6c187837f07291bde17f843c8dbb306401183c911b91b6e18089528db3240c33844bb8976239a1d5c15902c2008a048c09110a50aee1d586d8809f0aec171804e8db30c445b183288bef2d443d4456d8ada19ea25cc6810c26084432242f9871e0be218cc4b90d610be618c82f90db915b630682110c7d0d061a0856d0db9170e64186bc8b271bdc11482370e1d15a61b087e08ac71c243778709045a1fa219cc30f07120ce22a6c2290979151e2388b2084ab081c12a453988f626aa298c2a71919146e04a8c7c8a2f108c2d24501834a1f9202cc0ef00b113fe20f87e287e7121c1f944fd8842070a27cc10f007513de08480ac80bf017c53944f386223202277c4691369138e5d3883a89bb079c60f44d98902256a26bc01709c510ee6018c04859f07944374257849a095c19741ad887606b2148c041172d0a3606580430bb100fe01f824f059e09aa141c4571251034e0698a2305160a1c1418a2081a7034c26b8291051a28aa26bcb1b05262872069c0d3163913461b483ae8987031405f8922897317dc33f44ad88d207345d2851d089214ba24ac36110fe159c2b4857309ee2544297444f89ae2d22219c3830a610f9e2418bde852f14bc132829687bf10ac19b43db883e1692159c42b056625a21d3c3690655) (ReplayFast.packedGroup 6 0x28a204ac869147e285428d89dd05ea025425d440b914e10021f8c90f13b100ae0138871005506de02c81b68303009c0c0887114222c4c1408a0e8007000c0fb81fd08be07065aa824309f206f2052c8950815000e0d580a50786000c21084a712ce114c49b840480070f0c052816502ba05240d5823f03d6100c13f80e516aa14d43c38267000622744b586e88007100c3c38243075a0704201800303a21b52133c95d0c290706130840304fe0d6419385b90c2a1e2c42d84910b5e314426587710f062d1c3b54003848630944df8c4108061e1c1d483ad0b1a184427b80028377127438688b2814b02941e181bb02f210844d98442837705940ae8a19049e2d3c194836905e6156c61440a582ba02942108243026e129c22f81c103f206ec27f40a582ca06ac0528267084609ac12685770f662da420383f08f670da419384070f6515de052826703560594211826b049a0c1c2bb8b69080e0f422bbc0a504ce108c0b2826b049a0bcc4bf836a85b30bec180868e84cf0574253845f01de07e42bb81bb84ce0cea052c16502ba06ac16c81bb048604dc4df8c2504860da41d483ad080e163427b8c410f0e1844001c817014a15d41478aff158e000c55e42d98786129c121845d065207041d682d88e1b2e4438648ff94060a3c57c405384022632015c21d086213240c28053012200aa479c41d0385233e0e882f090a7280453e857510a52216512891b145d00ae015820114d9209e4f88adf05122b721e3c65d0bd62d6c30c438d902e277c1e38201104d0a2e020853e830b06141c68219086213240488a81051e2a0a129c25314020a1c4fe425385160a4c57d418395362bbc5628a7f005a2ba204dc09b0306094c0ea4027804e2212353c69b07121a9a459c27d18691f3e25382d10f9d22a62648090809b123c200804d080d22765608b0304022272453c1df091225d20dbc3eb036d22960c6818b030a2b32451c3ad0485102e4f689f508162792442c885140122560c5818515a62b2c2058ace910f28fc5808ac9157e15d4001488593f60a044fe48779436102c5044871830a009e013828f05122bd2013c88715f5009653e828f14f500160138025000921a64e389cd05022722142cae311462baa04ec9f713fd014e10e84310992014c048809d151e0a145454843851e0a1455c483f808601140fe48219382271405389c28a372504589851b1399207651f8a350816282a40bca37141a102c52348159472285c2ae8a428fef0c042b0453b8aea024429d80048fd7241447f47cf81760f423ddc895071222a23c6cbd100ae03240fe47638ec20cbc06480768e1f0c9c07bc26701ed1c3635a835b0d3d1c063b083290656099c060878d17e50f0e09b824285e7118c1e182f28c970bf414b458b85f622122b0cbbd0879156e0d58406871f12140ef897486170d7c34b410990c61f1c2b08c2b071e0c2c59281088ab315cc2c388d70ab22fe2097c305156d04b613088ce823b0bfc0978907127e10f4633811d0259135618587c688eb083c3b1432d8852228207bc78d03f101be0378659107e01be23a864b00de0d6432a855b09aa17ac11980f70b161f1a07bc5eb046611a4329812b133209842ec832d0ca202e407b86488b1709844cc455b88ea304403744d589aa25122a3c22f0462185a23ac20d0cf611d42a387c704c2235c2b8820f04122d44301863500e6261c33e447588ea01ba2a3c4d700dd11d61b0867888770d7c342404b80961602037c06f0876300c325443b80de123c21d847488ef1604063855b0fc911d6107860280df01bc32c894500e601bc23a8bab0cad11d60378477128a11d42d48469097a08cc386870088eb01cc410847308ea2e9223bc06f128a1c3c13085470ca901be41f8945041a1eec23b89e900de162c5d2406f80de1c3a3ddc073091e057c3dd81928e1b16a42b988d704c21c3c38647bb98ca10023d8c30110ed1c3e387884a8f4f18dc14d863a8beb17d44be867a8f1b11944a1433988f60ce2137c23504dd0ace23c82b28167025405946fd88d2269a1dec47f10e1098e13183bd0799013602681ab018e1f3c0fc845f0eb22fc206fcc611876037a026c04d03561bf411c822b0bd91bf62f3822d0c3501ce02680730fee1bf41ac877b03a51c4e19d859e8dfb1fdc02686fd0f62316c06388f30f1a0cbc23b826116421eb237ec7f703a601322c5c7a70bdd11d640a822d0df901ce026807303a61ec42c5871308e9162e24481df0b72080c05e80dc88eb1eb423a81d316422d6413081490b151ec63d887bb0456210a3d8c231044e1ec238bc4d70e2b08c411985e68e270d6426a870d8e1a197c11685ee8e1b08cc11385ec88eb11d423b881d044e205a039c073037f057c2c0407382be1c340df807284db09b433f470d87f61faa039c04d00e60fd61af87130cc509b611982270e1901ce238804d0e2e1c544528c3d04da01cc434426d88c6116413282fd07ea09b41fb48a592ae1c5a039c233044e1c1a00dc01b00e6010c5bf41ab835603240af88a485630ac44c4404d809a22cc0d581bf114e13e412148b3809a1fde2c8823c8fd710844f347cf8e1e260c3f5404d809a1d661fd8bf689af0d7c33a43c58622218c279891085e70f144f9417d86c2194a025c04b0fc9013626b817d08e201343ac8ba4809b05f42388469174a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d84193837500560df45d385c90ae613a41e986550e4a1f4204ac3c30f8e000a048c003078606440fa886281030f0c0018367012202045aa815f080e090c0318363145a0aec04a83d0810302441e180030486018c04b81f908ca116423181e3019e02044d5827906ce1502040c00306ce202c13a8080812f0f0c12180630122000c0fa8041012e0d9c203816b028e0c441b18375145a0aec233834b07a1025e020824300c6000c1b3815b015e0204023c487008d02460fe81c1012102561b187c7049a24ea048c19103fa0f0c0018367048613c42038143001a17ea023c047019d023622f81f9098a0162045c07700b1021620380e4808f064402081f502b6011c1f48194810310040ca4079907e3082031c4af1876036a02fc3111095013e24f83c1008d013620c8446808f0c7418d8022808b127c1e08a06805b00b4017c2fb06021db2016c78105fa1da2002c61506c2182a001c003000a00b438787e4805b00b400283690006031c3f2858103f231c400c845f004a129c16b88fb072e1632016c00500060d3c1b54005800a000c01680c701ed00b600280030032031c43789010655001641580038f1a000c5798004804b20fc1278a18800b00940ca8004804b009441f8003011e31c404c8019184e0bc2015c02b043a147c28884df0a1e208440a88df04a6080455489dd0aba2782015c21d0a3e10c426f84c9012200b40158a70805b0a4c1448a908057214c0538a74804f0b6435982fd0d1100960028191004a001420584010ec20ca4002815b02c6286400f83d501be057c0bd8003047e07ac1b588a30ec6090c612808103ea231405681b700be05dc0138201030a21a4442809502460b9c04b80d0804b00140c8800502c6056c5a7824306520da409b400580062bcc00281fd0aaa037c001823f03d600ac471802d064e0092016c00503ee11941948005000600ac47181f708c60dac451802e8057101c0fb84630806233c231897e800b000c57980030056001404784ec805700b40158003093e01145ff81311356011c61280c906760264467804d027a0c942468144809b211403c8328808f0dac38681bb14820f044678904808b00b4001827f092e023c1838455005f233c36a402d880e100c5b48369078500ae00185b9071e101c015832717fe046c276816b114e106c09f83c917f60b4c15783d080570e3c20380051356229c13d802b00f20a9a015c36b037500165ff8003800a0644002855503fa07dc0018327054603240f08a19049a118c22c80df047e07ac56d80258286099c44e4003800a06441e1800503ee119419483690006155406f81fd0486157c1d483ad124a00b42aa81f708be152421a81fd048613c42af839b047e07ac09d802f0056011401281c6805f0234042808b0aa20ba4176802f15c22d0c5878b3f1632069c0274045912a011410d402d878600140fb84650652090c1d6800303fa13c40164045830e0292016c25f078600140fb846506520da4203402b809a1842002c003005608ec022816302b61d8450c807700b2011c0ca83ff07f6001419581f5091a0942002c02b008a058c00183c300ee016411d81950a860ffc06f815b1432011c1278549003e090c0bd8435047e07ac1ac83270752263c07983c700c602741008005139e27444ea89c1005a274a002c201000a1a9c04d8aae813b1a9c0c14063813a080419080630eb9027604e828500c715d414e853a808f0114015823b02b6000c3b08163078601dc02c8c2503ea0ca40ca83fb06d2011c12e8c0a808f0114015823b0ec20f0c194819507f60da424680fc804b028401282010366187c2f88687023e1982012c575008e075401280b301220a3c06b8aa315ca048c031411f8332039c54e40fd878630940fa800300560114121823b0ec20ca41d4858d09ee056c0b1807700b20eb40ca83fb06d2152450c817b01be10d40a4839b047e07ac12c802702ee08040c44045800600ac1e180fd008a13b403b811e81fb03f4194845708c20c5424c812f07de04f6459878704cd04be4ad840481fb00ac1e18003184a032411d80df11460c941b48359098a08fc02c828b02d604f4222840507d6009c0c080fd053204bc100817793ae210c1f8412f8e9a1c8c3a884ef0ea503f621a840507aa0fac013818102ee18442ff80fd0402143c19084e50eb9047e20f85a5025d02ce5528ac315ce2bb453e811f016506260c482e904fa0b8c443418986b206240e386a701d5075647f8afc838f0864050c81d038e086c05081d50a2a0c0a10dc8771425086610c8185086222a401241898d8a086c292843108a21324179881d038e21f4181884d0f8602840c442f3830a0244012407991461b52015c00300560114179838d0e0201e42128059094d0e3617984ed16da03943e742f3864e07e422f870f17e100ae0018c25098a00ac194831508ae118424c845d094e0a9c17983ef04f6037c2ec825f084a26041cc8905071a2812179c4070e021092153c32908ae118422e8c2503ea1372026c659041e1b12015c02b184a000c262804d04bf1b540e882db084a2ab2026c8a3078500ae1e18003184a13141b488a30816037c612832503ea032411f81eb080e1004026817b02b628641798243036e0ea402c84a704be109415384f700be00ac44287bb012a12ec1408a11086e28ca25dca0f086e) (ReplayFast.packedGroup 6 0x2fa4006825d04be09e45ff84690412096c32c42798412193430c826782a6066a12fc01f129e0d645118c0e84bb007c510425b897a0622118c2310de107f610481b682bf0824326400d801a13f4121803309f207f40c8807c801b056c006807d9296253450e400d803e2fa4004815f06b2061403e8a231766178c253837d075e10fc006415f803e23542d4857315e6057c4a74257865625441ce8328806f1eac01b410986c60422129c315117d050e0a1853c84a3054c15e417788f610ca0afc177125e057a127c5e9045a18ca11cc6ed186e1f9a0d9c23704521b3a03fc31300fe06ca118c23704521c2a10ec237045217b210dc573043324bc3214213926a024a101c42b1141024e1b0887f05f60994497838107060b04049829483d307a412d41f9842618f20facc491785078e4a9867c83c30d7c26b82130c71075600b80c511f5071e39082150c2d06ce0d985aa81d3218c279831106c603a442080ca83830d8431e41bf8c8608a43af4037806e1e4a0ddc2fd058d06de11b82290df505c60b88215041206da0b8c171041e15a20dbc3610e9506ce07482b083570d8441a41a786c2203a0c4c4710bb5061636b8237046a179a0c1c36102cf059c36f82350ddd059e11c816682ef190c11b817683030d8440241778dc6190a0b3c2370f25058e4d0864282bf057c37f86ec82bf08e411b878e82b7000c05b4147893e230a0a2c60d042e19ea0a1c01f0a7d04fe039862e82771aac14d8690825f0f04642411f980e041e6018c2e81fb23e443040f78aa60baa06dc72b10bd033e32a820f0c19032600f8476816f02dc10b8bc0816f007c50f40b5829e2f12059c0e70d55029e0cc87da814b2f8c305407386c21892029c60b06ba181a00fc05300e6007c0ef89a500121cd406c8bf280ef032415f4073803e229c029402b82461c641168846803f007c1c5802a80bf0da45cd402b80a600ac00f848501b5008e2b88b511215007e00f89630046017c01580730192014c2aa815b0916007c20f81df0b22080c03b80d70e1e002405982de80e700ac06480c100be041c029406388f2018a02fc023003e0f6c01580fd02c6056c09d80530b22008c00f841f00be0c1403b80cf05c1017e1b580f68047008c029859103be017c039834d0006074c20089bd1622237405383b7023d017e0398023069a000c029859103a610044dd834d11261f62011c02b003e0304064802302b603fa00fc01f18b6014a023c2fd0f61007e029805f090a011c25081df003e04bc015401f808e00ac0298313003e030448e409784e2029202fc04700e600ac06080c900be262414c80b680bf014c02f855480ff2dec6388c8a808f025c1c58053012e000c2c881d303be01cc2dc80b900fe011c05a409780a60e3c04b40db83be03045e94097800601cc09d80fd00a616440a481d3012e036c23584bd112615fc1328881110626a443a409781b611ac04b413b893e171409d413d871214ca09dc02b0192014c0608099093e077c07e815b169e119c029848508021e340ca40a7814e22f2097c2b104b6262205ac1390169025e5b88096816b1a0c31786910bf202d435a41238466089c3884073835601ca08fcc5917c1046e20f844281ef0324481833a808f122c0048046805716e40294023813200ac011407380a603dc03985550b72056c060848b03be046c004839082370c4454c410783be127c04c88dc81ef03f40b1815b029201cc001805318b61c5c5a78a9904c22dcc18540ad8182032401182510159017e0ad831f00be202a039c05303be000c07b848900e6127c1e0841681ff10040c940fd8aaa014a07bc00300a6077c0fb814901ee1eb45d284730d6d03de07b844908e61ebc5f040f789222e942d485730f5a1cac3d740f3876e153a06fc43905ee156206dc8bd10fa22ec07f889e81af0c4445f87128137261c4394095812a1ef404a809a81a30df43e540cf820e0b72063cbef0d8902de36289ad0d8502ce1a0834511c902b606489be814f21740cc87d2814b0ee41f0871f079d0286626890a813b0ff41f6409b84661b9204bc72b0ef2230204ac23904621c62048c3b90d8501e64bb86bc80c711ac4c2401f803e017e1568c8a80a7000c11e404b88f20f7a015c2a90a9d00961cb837880071e340018c5b0055000e015834f0056000c22f8bac8007012c47e802b00062e54015804b005a01e4012402d8f3e05740b2879c804b00ac031804b0006231c010840706660c1c02f80c7004a095c3c3802d168a2af457f8b3b00a62cd203cc1bf0055012e001802b172a00ac0488003012a07e422c81d708ca018c3f284770ef61524579807917721d641ac835701c60df402580eb117a1f4c45d816710b9012e025857116a2138a04ac0c7005502460158bad005611dc0ca802b0fca01e40018b9508c61164629408d90fa0cb445e402b8056117c0fb81f900060f0c1b3808d02be021407784db00750236046802a8103122c0ef804786c61f1c128893a805700ac001848b03be0f0c10180030aaa122c0ef80d906221f1c0a283908057020447e83c301021524023802b000613b43e340478786090c031800303ee119422c80cf00f21f1a015c3c30486018c0408549000606440a4899302be056c0b1809103f202bc0238bf70a860f0c0bd8063000608fc0f580b71856110c20c809504c2)) (q (ReplayFast.packedGroup 6 0x12541be85bb1705063e0c7811882db08ec0b641ab8846002425341a7988226920c4c41d025d05f65a7825682db007c0b140df8852037a0b1c1e10f6e253a0afc1f90cf1050600e81e517a502de0ac81610d9a0eaa051c003013f00fc1a780b7047e01f4051809f023b002447e410584a6305205bc03f069e02da079c23518f102de23580b715e6058c07981050ad2185c4368632820b028c05b8af302c603cc31b83bb133503ce104899d0c3102de051823f013f027c5108141007e03ec46a85a90b5e16c42b98513099612fc27d80b7042618da05bc20902be174c2e8811c814700fc05b834f014502de2a4800900f9028e0478a2102c6255c04fc3610281024e46a85af097e134c2d4857308e20ee42b28b6708560a041f0406d85b6043c197402188a6129a005c02102d9000649f89070dee161440c8381070e027c0e78bbf0a1a0004005806d099e0a9416140518fd2084c3f3403f807e02dc4a2803f800601440498209007e0702028c051012608243218471129e2d644ab814903fa164a049c0a302fa00fe0018093041200fc235863b0bd212cc3194093807e11ac0498651082a13ac2f5864906e6039c082864e80a3023c02840a388e2024c5d2403f80a200fc079806e807f06240288517003e06dc0288185041a06ac10481bb0c860c4c05181b5129e0d642ec8981034e0b3401f8c8883770144079c2ab01e506ae00f81b7037608641ac8a270bb206ac14c826106c2232c419420d803e06140db820d041206ec32184d50626028c0da8299129e0d6440185d904c2232a10cc185129d083600f818500a2253c1ac8c110a620be20ddc01f030a0144155894f06b2289a068c0d101d503ce51380f306b20f2a0dbc3db00a1066e24f854881e70aac122826101e60f32049c1b703750146049801f00a2000c1064051891e024c00f800d0292086417280510335083610d820d08e9086e3a3881a8433000c049418d8e5617dc2b841718f522182049c1710126057a0b8c0930c6d006600c8c5e8127024c0068149031a05c4321800d029221842b88b51178a15cc23885db130e190403e818504ba0fec4b3418d846e066a0b8c17117fe06120b8c00d0292066a049c5e9041217aa006c18d0019020624f8080801b003464180930aaa00343db818d02e1071633982170c0905c6006848f02e2324a0e1c9b10bdd05c60b8818d8aaa024a0b8c171001a11a40e6851d125e25ca0b8c093129e0d6424f800d02e212241e0841708ca095a0b8c35503c5059e0738c7a82b70f046114093801a041c006848f0067007c4a3400d82ce00340ad8555076100360b3817102b615540068033042a18da019c73d046e1b4a006c15b001a05c410c821b0aaa08540c2821d0b260bfc049822d038a00cc3f6409382e2056c2aa821b042a003410c8185043a164c17f81c50de600ce01985990b3616842b985130a4213ec04940338b260bfc40c86f70dea061c0c6841d0ade070c165803313dd07162388b670856071210ec5550ac5086e0ad817102ce06cc2aa86cb045a1ce210cc15b0aaa05c40fecc65030907160e2859a82e31bf40fe821502e21554006863c83fb059c00681710aaa086437e81fc843308641b084ac843300340b3860a83fb1fec10a876882e3000c0b3800d02e107161dc851d0a4e0f8c395417182e2253a0adc16702b601f20ddc7dd045a1b9a0dcc21d049d060e13286888303007c31e416782ce007c118800d038a059e0b38361001a1a240dc800d0be608dc0c1818108d212f42cc86b303220cb401988f30d6106e60c1818102ce0d8400f800d101e158c00f87fb08d2104c25e84e10b3206e4196806711e6190a0c1c167003e00340c1816706c200343448469039a147400681bb0b7a18920ddc181001a059c00f818306c2007c0068469082613843fd85f30f26203c03481b98ff609940dd418198ca059c00f800d0306059c1b08181001a1a220c0c16706c200340c08c8f06aa1f320c0c46907b212d42de801f001a06040dc87fa8303059c00f800d0302190c4cc826106b2007c2ab8ba2830310640068471003e11a42d28985030106e600f846907b212d410c800d003e07f41aa880c82cf253c0b3823704521c1c006894f02ce08dc2f988d50b6213ec2d784cb0b52144c2b9821282cf23542d4801f08d208e413388d50b6213ec2d38b510b5e12fc2d4851308e2253c00f817b001a08fc0b381a5043610240dc88f30ac6019c483893f0dee0bfc21682c3058e027c1c081cf04920a94036850c82cf23542d884fb0b5e132c2d485130ae6007c109816684cf31944a7801f030907f620c83fb088107164bb894e8373007c2c9400d801a15540fe8279037211a423881c5042a17943098237097a176c5ff895e838b00342aa827908e207f40dc84690c8a2ffc32185db049e12f20dcc3b1037208542ef85fb04ce18120dcc3b108d219140c286170bfa18dc2f48415038a053c0348507037109e612d800d0aaa061413c894e84fb0dcc311427986b2095c22b845d08c2119420b425f87722cca0fec00d18ca15540fe818504be0c2c4a7425f84be253c21d82671765097e607894e83fb00342aa81fc84b7064401981bc83fb0d8c511400d801a0626001807c801b007c5f4825b03fa096c00f800d04ba06145ff8643077606242148587081a01fc3d3425b803e) (q (ReplayFast.packedGroup 6 0x10a43628683169a0dec317410d8d6a131c34f4017803e0dac2448141002e2d3c194832b0156043406540ab83ce02ac4d2410d898606dc60a4017802e25442328bd2820b09944cc410182a605c207fc6f90fe608dc38840f381e61e6c11587f281e708d411487b481af0c0406b40f1860205da077c301175d024e24480928143028412f40df8532165206bc46b017710ac42840ad80461592054c4a304bd01ce0e880bb05bd01462db856480830c041c188cc802b0c0462b400d90f2162c45a4005800a000c0028015008201441ac834f025200340c2846b00e600c430d862104fa179a006c34f09420c4c2ec85ad144e2544146801d02de1e94006409982a62f3a028c8d50b52010423584bd0fde0142039c6330c7217a41b9863a802b0014001801480a3185c319822b129d005600a8051008201ca028c01503820d6411a803182a6276c40f8098802b005402080310c4620b43124031802a014446a80310b51014646a85a9091e03bc06f4015802a0104247813f002a0d642ec826113b6070200ac01511aa16a4189804100a2071c4a74051823a00c62968632802b010410c8051008202b424580f112520f6c00a862b12ae18b200ac3db11aa16a415b8313023a190c4ab85870b060c4c08e873b0fe217740cc83bb06da15cc2748587079e235c131840f0afa05540a5826105320bbc2ec85ab0b1a0f7414f80bf0a0a038c0868545006208940548014815b014402080ad11aa169c5a88625098e1882056c8d50b5215cc23883130b1e1284247836b1732041413082cf07a602b40a48af301fd014602088d50b5216bc2d885730a26132c27d894f006e01443dc82130f1d014646a85b109f616bc26585a90a2615cc11a822b00a102d60a9809988d626ba002c0b50132007c07980050082187430181d3029e035c0d887c681af010433a81d306be253a05ac09901e6001402082170e2a02d424581df003e0c4427988630f8e030413081471332184205ac217003e181c1af80410e2a253a029c61d0c06202433e40058132007c020805301e6001430e860303a602d4188814f093e2f841db88da816b187430181d3016a19fa002c01f0082123c10b8715000a253a029c099003e0104235805311aa16a42d884fb01e6070c06b8c870c39035e2358c8701ad03ce62d8099820202640798129891613cc43180cb03ce30c2079c09903c20104375894e813303cc02080990c3a04043e3826113b618d2079c09903c203ca08ec57304de2bc447840998082151c080846b023a122c27988630f8e02fc130899912e225cc0f186dd0132049e13a83f6823b01042a381e1129d03ce020861d01e618d2080c04102be140437e40f18622163c631892101e21b72077c57304de23c405c82611226167a06fcb8301d5035e10b87290e5a0e8436440ad892216a42b98b2111e2190a049c3fb189d02064b286428083024c06b878d01ca2d5404985550b7201040ae8b4f03be035c077878d01ca000c2388c5b003e070c0a481c50102037c1ac8329015a09842458b730466135a040c55502ba16e40208b4f18b60524040870300060d64194826107ea2dca077c0930006024c00f80ef083a12942aa815d029216e40ef8c5b01be0d64029848b015903be0498c5b0126007c2d1855502ba05242dc804103be035c50c80c101be0d64029848b0f1a039412c83910fd5037e2388b5904da139a05bc49f02b5024e11d80d7091e2c5407780b7012613cc06c4093816e03bc2478b1503c6047434084730f8e098421580930aca0cd42b8828709460d4a06cc3f30326306406c83aa816f02dc06b815f06c203bc24580de816f123c0f1815f06c22eac2d48573126a324c23983b9162a040408c814916b202dc1504101891e078c0af8361175616a42b989351926108c58a80d713ce123c0f1815f06c22eac2d48573126a324c0d28b1502f623a4080868108e605245ac819b12e504061b08bab0b6213ec2d784bf08e60c045c283a5087210f417a8127025604a409740ef81ae07842478b15032605240b180ef192611c45ac8c51016f25cc1308921016d03be06b848f162a064c0a481e108e21c0a06fc48f162a313c0c9897302922fd2038c07103a9035e06f81bb020205b401dc4210aaa05742dc878506c6129c06b803b01dd04060c788a70375037e0dd8003037a06ec0ef81f702ba16e406f848f03be07dc0a4804118b603040e18405009e1e3403b813918f6042c18c8101178906f60dd80030376077c0fb85b90082057450c80df091e014c0c7879106d61e340e4405380a6085c43541bb81be123c0dac23b1629063e24780df080905b606f848f080d037e08e80de81b303644d240df81be06445e581bc81bf037c0b0848f0802122c0c780d9124605b41d5418f8802122c4d28c47183205b613a8c52825f17542eb8bbe81bf05b40c7834f003e07840da842311aa16a406f83fb188a078a06fc01f091e07840da842311aa16bc25f85a908021a0424480df025e25ca0c7cb9102da06d40c7848f06d607245aa41b582da06d41a7801f091e324c00f826503c206ec1fd883b03c506ee00f848f04ca1004340848905fa0cfc0c48972836b06d4247836b02da06ec12182b911fa043c07741bb82da123c1b5840109120ae40628c41188e0a0c5cc826b036f09341fb41b5891e0dac00f8c9302be) (ReplayFast.packedGroup 6 0x51c36288610ae212d45a883d90246026a04ac0710b7202d4048c0710aaa0204007800518b600ac0a48090808b01c462d8081016e003c03881df000a028406d8149012a011404b40db8292003c002809500e2077c5e28be1076e0ee446e849f118102460488be0816f01c462d800f000a025461f85c9021901de0608076816b077c0d340a18aaa01c2040c00300e3002400781b480c308d405a400f890a24dc0074053867e01844b64029845e1782007c00f0b72077c242838b016d003e0078029001201741c5817907262e0c00888fc805312144ac800f0052002406d84b900e20e2c00484b901b6020402980f10fe9020610880f10ce901c6242895900120e2c23580dd014208bc0788764805302043598081001200a45cd835900e219140a880e1045219ba040c00900522e6c1ac838b00e2020407480f317fe03fc400864308f624c207fc2290ccd03ce5e28b730d62023c0c140e988d605240a88187031603a42b18bff0c860eec32581190ff503a61c5880108f612f42da85db05fa190c04787fa81030e2c004802917360d64038808101c203a400a8bff0c8503a6114801517fe19b2070c38b08d62f145b986e10d3609940478684810305440c38081083a190c18083bb085225b42b0829906fa163408140818b4a1ffc3fb4071871611ac03887810eea1d14370407181c201c43a1875b04522f145b9877f04ca023c3b44071871611ac038873f002a1b845ff81be80e311ac038841d01d200540df40718b4a0e4c040822903661d5c25380710706016c00840e1871611ac07087430ede1d6c23d893d0a9a13342ed877f083a023c1e0876904ca07d2070c38b01c103a6180891881c302040f780a181e21cfa040c9390141014e0e58c6d0fed003e007800903be12141c58bd3018204c40fd400f8476003c242849707f20e2c040800901b611ac02982110a8e1b8431c4053801219d402980d996ca15c2040c0090e4e036c1c5800901d1003e11d80810716002425c80db02d203cc07080d9001d03860e58301061a2b5a007c0090972036c31a861d046a0c04235867501c20e0c12388990cee003c33940f380121c9c00480db01d311ac06ec6e10c0d036e3058679042218f206cc35b0ce902060a48555010102de4b08bd2814311ac4b740998c16181c307811d0c090206004803680c7018c45287e113c5018e0c3817f031627e201bc0990bf6054430b402991de100c004c01f000a002401489950476018c11382290ff100a60148009003e2452014c009003e0014014803700be00a201bc34f01fd00a6004801f000a00dc05080290c8e002401b80a1005200140f7822910b2219400a8866805308fc00f89331736090c1ac81ab024a0c1c05b86430776036440787fd1026020423c82fb052e063458b802912a9036606c880d0ff60bf402540d986020e942b584bf010210e205bc1ef045202dc2bc84fb01b2215c36883a481b302dc2bc84fb188621544838848816f218406d40a197fe00de00480a11266007c3cb8799006e02ae23c842b06020cda050c01f000a03ca04bcbc50d89002611d8008804b0094244809707ed00962308c4718d6009204bc1d1072e0dbc60080dd050501ae00f806b10c613cc05580ca80d70d3c074401782a6025a004c0090716002424289370012005c0d1806a804712840118c6b004a1214230846509b9008e38489a4802f00244ca8017016e038423581a301b2008c2b282610bb20d640508949048225ba070c67f0cf2035c33a40d98d7e1abc34c80d787060c0423d8b86816f11ac34e86e10d65005e004838b0012121449b80090346005c035c99500d602dc35980a181421a5205bc3b9132a11ac05b80d70d3a12141ad839503ae033205bc46b0d521ccc349406b8d5e038423586990d820d6c5cf40178012068c4ca800f00d60d5400b406b88d61abc34683d9097a13342b382fb04ca0b0414c858d06fa0e7c1ad8698802f1a3c0508684801f0c4c1cb859c8013005c00f800500d602dc36281090d5603640048063003e0014361842f0f8e098407488c90b1216fc649819905320c14007862e8013218c188848b01560fec1f9819300120a4206cc005003e01ac00b80b70d8a13cc431836301b2001400f86c708520eec18880ab01963154649809300120b3a05bcaf3002e01ac3e38261000a1b1c05b80ad0d8502de035801709e60c4405b83c103b902ee2e585271351029e214819f095501ae002806b0d3e1b0c23f846b01761b1421780a7027a1aaa053c01f0d8a04bc21780630942029c09540bb8d3e1b0c23f80bb0d560e24579846b0d8e10ac29940bb803e2bcc361846b0d8e04a405d82fd192501ae002869f00d61b143ac812f88f611ac363842911c214cc14c837d07121634355406b800a1a7c235806b12f21aaa095c8fd0c5d04a6189859d06fa09c41a1406b87821224035895a81b311ac25e8599174212c41ec86c30d8e1f045f684270c5e23b464940638db2211a00bc005002e1b0c23c86b508d60364362842f00c614cc4708a2b0d55036606c801f000a005c36183550336324a08ec265089e24d206cc017000a1b1c35a846b060202ec361409384a6305413480c50661005e00b811d000a007c04980d90d8a11ac3388647049618ba06cc3fb191e058406c411d800a1b1c35a846b000a12f42cc830110a2)))) (q (q (ReplayFast.packedGroup 6 0x31b413082c880d7017c322863908f610a41dd8b8712da0df44968c0c800f01ac31c808d0c7a2ea4382800701be18ea046c481126d01ae035805f0c8a18dc132833f0b46190a035c05f0c8a00a4035863704ca0cfc3198643083a185c01b875480d7017c32280290836108c321803718ad00a602f864500d6023431e80290c82025c31c8c6d08f6027c3988643078202744908276812f01ac014864107fa0f9a014c06b0716017c322808d0c7a0c0431c8ba900510236035805f0c8a0da431f80790c82023422b8483065218e413087e2811b24dc035407989020ff424d405f812e18dc15b80790c7a18fc046803f0c82191c23c83b9126a0da41c585710c72128c138805f0f420f9431881730bf901e615b80790c7d027e31e8637007e191c17d838b013d01e631b803f0c8e0234320811d00f1023631b803f0c8e087c1b4863d05f6023204fc639175205da046c35906ca05dc31c403f891e00fa03cc38b0c7101ae323803f807e0162034c13b0d8901563488c770bf1014e3c487370e46054c3a64037806e0232026c4290846014a01ec0010cb9005e00c801700021ad40528b4b0301005e00c8055171a1abc034849709061a54237803d0d62013435989670c4a005c356404d921631341de403d807a015400c849709061a545c686af093a09c41ac8455040e182c02686b31216172c2e68523097e0ce410186a100261a22026c019009a027c1844069885610bc3598c5d0d61015602a80190c79015601e8019003e182c10580030cf100fe00080a317d100f601e8059000219740518654807b000400c865307ce193c1c1803d0cb60c044668b8d0cad00f6000803d15e6196201ec00107ce193c00c86530706125c24080550cad00e600080590146197200cc001007e006413f865c803300fc035801904fe17e200cc27f00b2000c00c803f0d2201f40d5803f00321a44323862f0d7a267404786c48033006413f803f12ce1b1c17e86bd04ca2ffc19f86c4803300fc00c827f0c5d006615b803f00d601e401e827f01421af403482b704ca006402b8bd1007229da00cc01f032e006454640a1803e00fc0044079807e01e4103827f007e0164001864680f309fc30a403f891e0164001806b000200fc03c407d800201f4595864680d709fc1a7805980d6016204bc41f000218c404b805904aa17f4010899e812f025c04f8097171e190400086310bfa05cc02e81130a91027e4cf83ff032a115c04dc057176a048204bc0010c8e027c31f4095847e0162049c01f010102461df842f11cd0236313863f029a1832029c3bb00ea322417b80528117076c0a98861033215c40d08220810b11f44c240818002033a03bc0010c9e181c03b820b000619d2035c01f00d501e60008be880ef181c103863880e7000411e407187fe259a037c82702ae0a4c14389ea80d7000408f405b814601ba02cc001128d01465e280478292046201dc05112d100ce0198c06806b11b411b83d8801f18bc0cc867080132acc3174005806a015a000c0090002007c00280030716003a004c0010012007c002838f001f051435e40098006000600080050012003a016cb27110a0a241478b1e801f0ec435e400180022654002823b0b850006000802d069e003c1b38046805b003c0008367008e0004035800e800300ec00286bb000a0164016817b034a123c356868b08e2170c11f80790922016c0ff85a90b5e16c407d8513097e13ec000405b84621bf202cc00508e2016435c8429091e1ab403c830107090166002848f0d5a11c403c8b85070203443514047800a170a01dc005001e1af41b28b9a801f016c01d800e804b0d6c38e402387060152007c00f000a008c02f85c28047003c0168005069e017c35d802304b605640b08025091206240be881104620d6425e894f0b320232012c34f00be001435d82310d7a016435b4023835600b2007c077000a003c3868023008e01c40758025170501c6456888d001a05da023c3070e1a0dac2008b41008e1aea011c02d118e01da007c00500461ab435d868b05fe0014356869706b61aec1c1800f03461ada011c005005a01dc356869706b6108c03a8073090a01c400286ad0d2e0d6c24283fd004624ac06686a280e301dc0a08093000a1adc00286970d5a0e0c35d802d00ee01d4038800f024a0bdc08b832711e901ee180800e80ef08ec00286ad0d2e17d41ad8071800a1a5c23d891f0d5900b6016805b800a08ec641405988d2178201dc995007500f65f5803d032d00b6016800500be1af2022c37f113100b601680050f2a1bf4022405588f602ec4dc404f88f21c72022c0090077001435e402d800a1ab2015cb9d145614a2014c383001f0e7c38d89688013001411d856d0346001411d80090d7618fc236867b00521ada004c005132a15b2002c00500e2003c00480910912025401585b9035e00ec093802c807716e40d780c3017a15540ef89ab02d6269401d805500b2150426d807a80771224148834911d500ae04a8091000a01c40078009005616e40ef83c507ae00ec042402b812a024400280710012077c43183c509e60f5c045400580e2077c04a80450aaa05940ae8097009e16e40a4800f010200240028c5b00ee04e402d802b02162f1418c409780e201142aa815d02ca16e404a80af09160524007808103be00142358c5b0182) (q (ReplayFast.packedGroup 6 0x5c34c403f81322da42d98229109e0d6c078402f88da222407f89790bb2225a00ec099006e2da45cd801d00c220dc1038782803b007424c846f16d200643be85b30ee600961c18243024a009200ec01901322da42d98b9b003a209441b88310f4605445ff883901b2218200ec2070131004e04c849d16d22e6c00e801307fe00fc24e801307fe098404c803716d22e6c11a802f01322e6c5b48037040e018441b403f8f46081c397402f8e9e1e0c0ec802e802700741308019013211b401b849908de11545b485b3173600fc0228043111622e41ad8383060222645c3824710f622dc009889a808b02645b489b4808711b402188f111ae1f5c3e287d506b60e0c1808899048e1efc00987c8808715c45a8804302a6131c3e240438af614242b88b5103e607645a9403f906222ac3e681d9046a00be0a98990803b126400e84570655007600e87a104c2006424c846f16d216cc5da8bff0322052401f802f116222ac49888ae807f222c44780a7112100be01780d907a500be01788b8803b127424c845311fa2db200cc09903d612642298457069e00645aa82568033126422b83a70652010c1a7809903d62da42d980cb003a317c5fd8257013600fc35b801902a601ba01fc49908ae0d3c04c81eb04ae0ca422982d1094d00de24c845701720caa014c029012600fa018c3a3173a04941ac81170662019c096402f81ae22da00bc35b175d002e0058021002e197c0018007000200da00bc0310017002c499802a801719ac0228661009e00bc337841f08f2005c1ac800b0cce01443328381095217242e784fb073e0bdc334855915e619b2028c0450cc219ac01783db0cdd013e02286610cd610bc336804f08f21304330866b085e19b4027801706b2002c333839f05ee19ac017866f02361982027c00b0cce0df41c087cb0cc90116335800b0cce19a408e8663002e0d94015402f801602ac33340178cd20144003801704c200bc33083290662117405c8b5500c2186a017c265002f002c333802f0cca0e0401580170cde00ec5b4866a805f0144003800b0cce176413089db0c36145c5ff8661005e19b200bc02b093a00ac028800707fe00845cd80368017005c32f800b008a245200bc02b06d2000c0158b9b0c9211f40058007037208d45c581330c362ffc17b837d0cda2e1c00b866e808b007c018c04f0041002e0288007008a00ac1b486690062002c01540458cc219a4132805b00a2001c022802b07b2276c30d8017083a0234337405b8cc219b4082866880a3007c00180210cbe013e000820b0c9101162358668805719c4000802b0c9100de1038648805f00bc33880370cde10a440c85990b2e15cc5a885390cc619a41dd83cd04c22dba01bc0070cd200bc338839b133a186c21085a50cca0e0414d89970cd623f41fc8bc7072626da017c03f0812007c000805b010100ae104820f000e007c010400b8032005c015802102a201741b381eb0846129c22d80e50222100c00584d8805706ac00cc02b00320d9c3104019802e18b41b480790c5202a42b8856504c2170200bc01700320ffc015c0210002081c30c4017873607ac0008017171e0d9c1ff802100ee081c32b805d04e2018c005827b033a23f2010c0210c2600ac1ac80370c0a013c306807d16d200bc307402b808a00ac3034045809e0e2c03e402b806e013c04f807d09022e3c49b80370c0a184c17e860d04ca0294235860b008a00ac3044037815e185402780a50c1a11ac0288037039a14741c586070e56183c5c78b690c260d641b480ef0c15014602885e50a2e182404280010bfd0216306846b09661802028c08f009e001c306861100a226742fd40518c1a18440528050809f00843098085012218340278611134601340d485fa8123013c05880910c160da446c40918162013c0488b950c0d0246052860d0042184c0428611187e17241d9408597fe0324027402181621834042848109060084307860701221802042c937010a2e3c04fc09f0c1d021630580a50c1a11ac20f85a50c12261404284790bfe234c307409f8c1a18140528354809f000c04f86150006180c2f2804f0c1a184c235838b0c0e0284305827f06d22daa050c35b0db5013e00186030c1a0e2c5c786070c1e02843058c9107060d6c02740b18c2a02be3068029800200a2052c0a50006180c1138600814b001c11486008133000c003402f886a029415b83d5066600bc1b48098805f184c1dc802f085602bc30485d904c20f34058857105ee2d4413983ae815f0c3c1c488cd12d217242b9850306e21592017c2b70c26182c01780af0c120dfc46640af8bb2098419a40a58716181a048c0a5084217ec20c861106660e3c04885fe814b10842fd84190c22066420f8605000e076c128883c8143179411980a106aa1812050c23f026a0c141b483b48053123c014409f8002041a019c001006502760008204812f00040d6409184560242046c4cd096a14bc13283b703e901ae17e826511a1017e114846d124a038c5d081a1044501660f9800103b21972014c0a300b1001e014807d0716017c322800700d60c0431e406b80be1914014863f000e0bdc1b484d1076a017417e863700d609841cc85c70626157c1bb8c630532232c321406b81a60ca42ec8346800f18fc01485fd00be19140358643000e19041598335181a) (ReplayFast.packedGroup 5 0x1b1435e83bb003a001c236831302f218bc004823517ba2c2c5c481ed00b1002e35e801d000e003c005822903b6107c00686c508da0eec00d8b5f039a2c2c58380470c5d006e00686c507760074003800b045211b42fc8035082a0224284850b00ca18bc0178149010d003e00686c5003a001c23686c7018e1af400785f9046e2674428899911c218bc17b8042801f1af400680c70d8e1b1400e804d0012003c07e4019803a003400d80190056009402a80690d221b1435e800907760b12012c00d003600ac03486ab0d2200642fc80250d8a1af41dd803308421b1c132854b0eed00ce25380f50016039c4c580ec8057007400c801b001a01fa00dc025001a1b1400e800700360464317823500661af200dc02b0072006c31785f90d7a0074003823708da054c022401b884600e42fc800d16aa169407a86ab01ce2424076801b00ad00e62fc800d0d8a007400380b90d7a002c080862f08462d5c5aa85a502421aac02b8166804b0094341803f008202e401d8049007200aa024c075181100e600e80070452076c01f803b16ae108c00686c50d7a0eec0a485f90b4a2c1c355852b01ce12dc01c403b804a1a0c006801d000e00ec2b881a100160d3c2fc822300fe02ca020c0410055011628c805880870a641308082808300740038149001a1b1435e83bb06a100ee35e800d0d8a052401d8778807f18bc35e800d0d8a00744ce80068077099434840338116002a006c6bd001a023c348403188fa00f2006c01d000e00cc20e862f15e61b1c236800d00d617e2006c00d003300941a78682801b00740038033083a18bc11a8009056e2bcc35a800d0032142402c80b9003a001c236803106fa1f7c02f800a806700740038033006f08a4015403395e61b1c00e800708da02341ec402f84522f82012c095003b000c019401988d6105200bc3690027000c00385c1093a005c0098b9b07fe1954103860c802f004c00b86ba8027005c0098b9b0cb6126422988fd0b662da424e8bfb17360ffc5db801303d61264229816900a6150c0374013893a081c00983ff0041004e00983b904c2005c01b8019054215ec28482b50cdd006600983b904c207bc20840178026170413080ad0b661a5c2e08017086a0df424c845707060e2435686a3075e01241b74017802e16cc34b4017802625a42e585270a460064215849908de03541388017121900662e082610026006400e803b066a0df417b83ae803b2e6c32a40198b82098400985b3173602b44118041105d005e100844d0679004e2d98b69093211bc04c8019002600743d0802f002e009444840178b662da404c8019002600bc236803f0602))) (q (ReplayFast.packedGroup 4 0x8c00984a50002124c1918003001205845aa88f68043157c121401f87120e0434a401b8716008a00cc36d01f1001e2508006802b16ac003400f924a001a005c3fd003900265498142800f002c33b8007001100364cf801c8017003400d400980120004007800b014620a2005c00b003e000405188068017005400580030e81003e00a80010012025c00f8766800f004c1b4801306ca1a4c00c80070d4200941c1801306b200540f8802112661a9403d86a900e21a8c0078622804b0e0c0098359002a008449986a500f61aa403886a300c2188a011c029001100760108015802a006e00c8006802b085400a4019800601ca00ac019002a0004103865500362e3c32b838b0c9e008c08e8659011e193200ac01d00260d6400d82070002196c012865502a2005432c838b0c9e0e0c1bd800f0c31009600d8001040e196c180804b0cad00760bd809c803705ec04e82070002005c3294019840e00f2007c23508da2ebc4ed8c3f17c20a0407b400d80022f22005c001042a08243a44009803a001c01b8009001a1b14063800b0532238435e400b801a002400e800708da031c005858d06fa00c4299400b80321ad400486c700161a4400686c509ea1aaa004c00b0d22006435a800d0d8a0074003846d00121aac3ef803716ba112c4c24009801a) (q (ReplayFast.packedGroup 3 0x74001800500ae2e045f240038046005c00d8003072e002400a8021001d000e01180130926267c00384a70016002400b801b122e007c0018465062e0c940ba800d005a0b5400c8114801b0c1c0138b268007008c004832f017e004c0018001000e124c00881e9001a008c00b80130926267c18640118046004c2498291032100360118009065e031400b80130036007c48b8493133e05ec00380fb04860644087806d0286009c0d28a3b0a6e2a5a003c0230012005c00d845d000e0cbc48b8bb5001900260118017003600242538007122e2f34006c01f0021002600e8bf70046004c249800d0046002c2018bcd0322) (ReplayFast.packedGroup 1 0x1047a090c0118003002e04da001c0230012000c24b8457065e2ed40ca801c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20435 : (runProg 6 (evenMask 217) (s20435,get4 s20435 0) p20435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h87 h93 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u95 (R u87 (R u71 Z1163 71) 87) 95)
  have u85 := (R u95 (R u87 (R u71 Z1169 71) 87) 95)
  have u83 := (R u95 (R u87 (R u71 Z1172 71) 87) 95)
  have u119 := (R u95 (R u87 (R u71 Z1175 71) 87) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5383,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z1349 28),(R Z6813 u83 83),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2713 u100 100) u114 114),(R (R (R Z4754 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z302 7),Z5745,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u36 Z1819 36),(R Z6974 u85 85),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z3046 121),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨Z655,Z6080,Z655,Z655⟩,⟨(R u36 Z2047 36),(R (R Z7626 u83 83) u119 119),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3506,(R Z4960 u114 114)⟩,⟨⟨(R u28 Z975 28),(R (R Z6488 u52 52) u85 85),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u63 Z2404 63),Z3787,Z5175⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5438,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6858,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u126 Z2813 126),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u7 Z344 7),Z5828,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1894,(R Z7204 u88 88),Z1894,Z1894⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z6212,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2128 121),(R Z7801 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3583,Z5057⟩,⟨⟨(R Z1047 u23 23),(R Z6648 u52 52),(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R (R Z2477 u46 46) u64 64),Z3831,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5516 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1623 28),(R Z6879 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R (R Z2926 u88 88) u119 119) u128 128),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u106 Z476 106),Z5864,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7288 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3341,(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z6288 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2222,(R Z7844 u52 52),Z2222,Z2222⟩,Z3658,Z5080⟩,⟨⟨(R (R (R Z1126 u85 85) u88 88) u94 94),Z6714,(R (R (R Z1126 u85 85) u88 88) u94 94),(R (R (R Z1126 u85 85) u88 88) u94 94)⟩,(R u121 Z2544 121),Z3878,Z5264⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5578 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,(R u121 Z2961 121),(R (R (R Z4815 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z6008,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1976 u110 110),(R Z7565 u119 119),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3425,Z4932⟩,⟨⟨Z902,(R (R Z6408 u83 83) u88 88),Z902,Z902⟩,(R u36 Z2259 36),Z3752,(R Z5112 u93 93)⟩,⟨⟨(R u121 Z1270 121),(R Z6763 u119 119),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2634 u52 52),Z4693,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5393,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u28 Z1398 28),(R (R Z6818 u85 85) u88 88),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2719,(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R u7 Z311 7),Z5797,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u36 Z1825 36),(R (R Z6990 u52 52) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z3059 121),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z679,Z6108,Z679,Z679⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z7665 u52 52) u85 85),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3534,(R Z4972 u93 93)⟩,⟨⟨Z982,(R Z6512 u88 88),Z982,Z982⟩,(R u63 Z2413 63),Z3805,Z5193⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5482 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u62 Z1507 62),(R Z6862 u119 119),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u63 Z2827 63),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u1 Z401 1),Z5835,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1903,(R Z7241 u88 88),Z1903,Z1903⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨Z773,(R Z6232 u119 119),Z773,Z773⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7810 u52 52),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3591,Z5064⟩,⟨⟨Z1078,Z6664,Z1078,Z1078⟩,Z2487,Z3859,(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5537 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2939 57),(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨(R u106 Z486 106),Z5926,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1951,(R Z7391 u119 119),Z1951,Z1951⟩,Z3355,Z4904⟩,⟨⟨Z864,(R Z6308 u88 88),Z864,Z864⟩,Z2230,Z3672,Z5094⟩,⟨⟨Z1198,Z6724,Z1198,Z1198⟩,(R u121 Z2551 121),Z3882,Z5287⟩⟩,⟨⟨⟨Z267,Z5604,Z267,Z267⟩,⟨(R u106 Z1756 106),(R Z6905 u85 85),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114)⟩,⟨⟨Z615,(R Z6024 u52 52),Z615,Z615⟩,⟨(R u7 Z1987 7),(R (R Z7575 u83 83) u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3446,(R Z4938 u93 93)⟩,⟨⟨(R Z912 u114 114),(R Z6432 u83 83),(R Z912 u114 114),(R Z912 u114 114)⟩,(R u106 Z2280 106),Z3760,Z5141⟩,⟨⟨(R Z1282 u93 93),Z6798,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2642,(R (R Z4735 u12 12) u76 76),(R Z5333 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5406 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1405 28),(R Z6832 u88 88),(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R u7 Z335 7),Z5808,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u36 Z1833 36),Z7018,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6168 u119 119),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z7687 u52 52) u85 85) u119 119),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3548,(R Z4977 u93 93)⟩,⟨⟨(R (R (R Z1017 u83 83) u88 88) u92 92),(R (R Z6528 u52 52) u88 88),(R (R (R Z1017 u83 83) u88 88) u92 92),(R (R (R Z1017 u83 83) u88 88) u92 92)⟩,(R (R Z2449 u79 79) u103 103),Z3821,Z5200⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5489,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 Z1515 62),(R Z6867 u52 52),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u63 Z2839 63),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),Z5844,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z7247 u88 88) u119 119),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3318,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z6248 u85 85),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7823,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3613,Z5069⟩,⟨⟨Z1087,(R Z6688 u119 119),Z1087,Z1087⟩,(R (R Z2503 u110 110) u128 128),Z3863,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5561 u93 93),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u65 Z1694 65),(R Z6888 u83 83),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),Z5964,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1962,(R (R Z7499 u52 52) u83 83),Z1962,Z1962⟩,Z3375,Z4908⟩,⟨⟨Z879,(R Z6352 u83 83),Z879,Z879⟩,Z2237,Z3696,Z5098⟩,⟨⟨(R Z1204 u23 23),Z6748,(R Z1204 u23 23),(R Z1204 u23 23)⟩,(R Z2585 u54 54),(R (R Z3989 u12 12) u76 76),(R Z5298 u114 114)⟩⟩,⟨⟨⟨Z290,Z5643,Z290,Z290⟩,⟨(R u36 Z1773 36),Z6912,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4824 u12 12) u76 76) u93 93)⟩,⟨⟨Z632,Z6040,Z632,Z632⟩,⟨(R u7 Z1995 7),(R (R (R Z7586 u52 52) u83 83) u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3472,(R Z4946 u114 114)⟩,⟨⟨(R Z916 u114 114),(R (R Z6448 u83 83) u119 119),(R Z916 u114 114),(R Z916 u114 114)⟩,(R (R Z2316 u46 46) u61 61),Z3775,(R Z5159 u114 114)⟩,⟨⟨(R u28 Z1302 28),Z6802,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2662 u83 83) u119 119),(R (R Z4740 u12 12) u76 76),(R Z5337 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5426 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z6837 u52 52) u88 88),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R u126 Z2800 126),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u7 Z339 7),Z5819,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1871,(R Z7030 u119 119),Z1871,Z1871⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6188 u85 85),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 Z2121 121),(R (R Z7731 u88 88) u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3566,Z4989⟩,⟨⟨Z1032,(R Z6628 u119 119),Z1032,Z1032⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3827,Z5205⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5499,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 Z1520 62),Z6874,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z440,(R Z5854 u114 114),Z440,Z440⟩,⟨Z1925,Z7273,Z1925,Z1925⟩,Z3324,(R (R (R Z4890 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z6272,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z2210,Z7834,Z2210,Z2210⟩,Z3649,(R Z5074 u93 93)⟩,⟨⟨(R Z1102 u54 54),(R Z6708 u119 119),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u57 Z2509 57),Z3874,Z5242⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5570 u93 93),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u65 Z1701 65),Z6894,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2957 121),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z535,(R Z5980 u83 83),Z535,Z535⟩,⟨(R Z1971 u110 110),(R (R Z7520 u52 52) u88 88),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3388,(R Z4923 u93 93)⟩,⟨⟨Z891,Z6380,Z891,Z891⟩,Z2242,Z3733,(R Z5107 u93 93)⟩,⟨⟨(R u57 Z1239 57),Z6757,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2626,Z4121,Z5305⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5736,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6957 u52 52),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z6052 u83 83),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u36 Z2035 36),(R Z7609 u83 83),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3500,Z4950⟩,⟨⟨(R Z942 u23 23),(R Z6472 u85 85),(R Z942 u23 23),(R Z942 u23 23)⟩,(R Z2344 u110 110),Z3782,Z5168⟩,⟨⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z6807 u83 83) u88 88),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2697,(R (R Z4749 u12 12) u76 76),Z5350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5387,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1391 u83 83) u92 92),(R Z6815 u83 83),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,(R (R Z2715 u100 100) u114 114),(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R u7 Z304 7),Z5748,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u36 Z1820 36),(R Z6977 u85 85),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u121 Z3047 121),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z657,Z6084,Z657,Z657⟩,⟨Z2054,(R (R Z7628 u52 52) u83 83),Z2054,Z2054⟩,Z3517,Z4964⟩,⟨⟨Z976,(R (R Z6492 u85 85) u119 119),Z976,Z976⟩,(R u63 Z2407 63),Z3789,(R Z5178 u114 114)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5475 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6859,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u126 Z2818 126),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z387,Z5829,Z387,Z387⟩,⟨Z1895,(R Z7219 u83 83),Z1895,Z1895⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨⟨(R u7 Z723 7),Z6216,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z2164 106),(R Z7806 u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3585,Z5058⟩,⟨⟨(R Z1049 u23 23),(R Z6652 u119 119),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R (R Z2478 u46 46) u64 64),Z3840,Z5217⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5517 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z6880 u119 119),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,(R (R (R Z2928 u88 88) u119 119) u128 128),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z483,Z5866,Z483,Z483⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7327 u83 83),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3351,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6292 u119 119),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2224,(R Z7847 u119 119),Z2224,Z2224⟩,Z3663,Z5081⟩,⟨⟨(R (R Z1128 u88 88) u94 94),Z6715,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u121 Z2547 121),Z3879,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5581 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u36 Z1715 36),(R Z6899 u52 52),(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u121 Z2962 121),(R (R (R Z4817 u12 12) u76 76) u93 93)⟩,⟨⟨Z599,Z6012,Z599,Z599⟩,⟨(R u7 Z1981 7),(R (R (R Z7567 u83 83) u85 85) u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3427,Z4933⟩,⟨⟨Z904,(R Z6420 u83 83),Z904,Z904⟩,(R u106 Z2269 106),Z3756,Z5116⟩,⟨⟨(R u121 Z1271 121),(R Z6793 u83 83),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2635 u52 52),Z4709,(R Z5321 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5395,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z1399 28),(R Z6824 u85 85),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2735,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R u7 Z313 7),(R Z5802 u114 114),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u36 Z1827 36),Z7011,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z3060 121),(R (R (R Z4853 u12 12) u76 76) u114 114)⟩,⟨⟨Z680,(R Z6120 u83 83),Z680,Z680⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z7668 u85 85),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3545,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R u28 Z984 28),(R Z6516 u88 88),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u63 Z2417 63),Z3806,(R Z5194 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 Z1509 62),Z6864,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2830 63),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5838 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1905,(R Z7242 u88 88),Z1905,Z1905⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z774,Z6236,Z774,Z774⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7813 u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3593,Z5065⟩,⟨⟨Z1079,(R Z6668 u52 52),Z1079,Z1079⟩,Z2489,Z3860,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5539 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2940 57),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5942,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1954,(R (R Z7489 u83 83) u85 85),Z1954,Z1954⟩,Z3357,Z4905⟩,⟨⟨Z871,Z6324,Z871,Z871⟩,Z2232,Z3674,Z5095⟩,⟨⟨Z1200,Z6725,Z1200,Z1200⟩,(R Z2556 u114 114),Z3883,Z5288⟩⟩,⟨⟨⟨Z268,Z5618,Z268,Z268⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6906 u88 88),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4821 u12 12) u76 76) u93 93)⟩,⟨⟨Z620,(R Z6028 u119 119),Z620,Z620⟩,⟨(R u7 Z1990 7),(R (R Z7582 u83 83) u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3458,Z4939⟩,⟨⟨(R Z913 u114 114),(R Z6436 u83 83),(R Z913 u114 114),(R Z913 u114 114)⟩,(R (R Z2293 u76 76) u100 100),Z3761,(R Z5142 u114 114)⟩,⟨⟨Z1288,Z6799,Z1288,Z1288⟩,Z2647,(R (R Z4736 u12 12) u76 76),(R (R Z5334 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5409,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z1407 28),(R Z6833 u88 88),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2766 u119 119),(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R u7 Z336 7),Z5809,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u36 Z1836 36),Z7022,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z3105,(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6172,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7707 u88 88),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3550,Z4982⟩,⟨⟨(R (R (R Z1018 u83 83) u88 88) u92 92),(R (R Z6532 u88 88) u119 119),(R (R (R Z1018 u83 83) u88 88) u92 92),(R (R (R Z1018 u83 83) u88 88) u92 92)⟩,(R (R Z2450 u79 79) u127 127),Z3823,Z5201⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 Z1516 62),(R Z6868 u119 119),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2848 u23 23),(R (R (R Z4785 u12 12) u76 76) u93 93)⟩,⟨⟨(R u65 Z427 65),Z5847,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z7265,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3320,(R (R Z4886 u12 12) u76 76)⟩,⟨⟨Z800,(R Z6252 u88 88),Z800,Z800⟩,⟨Z2189,Z7824,Z2189,Z2189⟩,Z3620,Z5070⟩,⟨⟨Z1088,Z6692,Z1088,Z1088⟩,(R Z2505 u128 128),Z3866,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5562 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u65 Z1695 65),(R Z6889 u85 85),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2954 121),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R Z517 u12 12),Z5968,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1963,(R (R Z7500 u83 83) u119 119),Z1963,Z1963⟩,Z3382,Z4910⟩,⟨⟨Z882,(R Z6356 u85 85),Z882,Z882⟩,Z2238,Z3718,Z5100⟩,⟨⟨(R Z1205 u23 23),(R Z6752 u85 85),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R (R Z2586 u52 52) u54 54),(R (R Z3991 u12 12) u76 76),(R Z5301 u114 114)⟩⟩,⟨⟨⟨Z292,Z5645,Z292,Z292⟩,⟨Z1791,(R Z6920 u85 85),Z1791,Z1791⟩,(R u57 Z3020 57),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z6041,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1996 7),(R (R (R Z7587 u83 83) u88 88) u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3473,Z4947⟩,⟨⟨Z926,(R (R Z6452 u85 85) u88 88),Z926,Z926⟩,(R (R Z2318 u46 46) u61 61),Z3776,Z5160⟩,⟨⟨Z1313,(R Z6804 u52 52),Z1313,Z1313⟩,(R Z2663 u83 83),(R (R Z4744 u12 12) u76 76),(R Z5338 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1416 28),(R (R Z6838 u88 88) u119 119),(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u126 Z2806 126),(R (R (R Z4770 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z5823 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1879,(R Z7104 u83 83),Z1879,Z1879⟩,(R (R Z3121 u92 92) u122 122),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6192 u88 88),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z2123 121),Z7798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3568,Z5031⟩,⟨⟨Z1041,Z6632,Z1041,Z1041⟩,Z2454,Z3828,Z5206⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u95 (R u87 Z1584 87) 95),Z6875,(R u95 (R u87 Z1584 87) 95),(R u95 (R u87 Z1584 87) 95)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R Z461 u12 12),(R Z5855 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1928,Z7278,Z1928,Z1928⟩,Z3326,(R (R (R Z4891 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z6276,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z2212,(R Z7835 u52 52),Z2212,Z2212⟩,Z3651,Z5075⟩,⟨⟨Z1121,(R (R Z6709 u52 52) u119 119),Z1121,Z1121⟩,(R u57 Z2512 57),Z3875,Z5243⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z5572 u93 93) u114 114),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2958 121),(R (R Z4810 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5984 u85 85),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1972 u110 110),Z7547,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3413,Z4924⟩,⟨⟨Z892,Z6392,Z892,Z892⟩,(R u36 Z2247 36),Z3735,(R Z5108 u93 93)⟩,⟨⟨(R u57 Z1242 57),Z6758,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2630,Z4123,Z5307⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5738 u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6963 u83 83),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨Z652,(R Z6056 u85 85),Z652,Z652⟩,⟨(R u36 Z2041 36),(R Z7613 u83 83),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3501,(R Z4952 u93 93)⟩,⟨⟨Z970,(R Z6476 u85 85),Z970,Z970⟩,(R Z2346 u110 110),Z3783,Z5169⟩,⟨⟨(R (R Z1339 u94 94) u122 122),(R Z6810 u83 83),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2699,(R (R Z4751 u12 12) u76 76),Z5366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1395 28),(R (R Z6816 u52 52) u83 83),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R Z2716 u100 100) u114 114),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R u7 Z306 7),Z5750,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u36 Z1822 36),(R (R Z6980 u52 52) u85 85),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z3048 121),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R Z675 u46 46),Z6092,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2070,(R (R (R Z7641 u52 52) u85 85) u88 88),Z2070,Z2070⟩,Z3519,(R Z4966 u93 93)⟩,⟨⟨(R u28 Z978 28),(R Z6504 u88 88),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u63 Z2409 63),Z3801,Z5184⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5476,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1472 u61 61),Z6860,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2821 u114 114),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z5832,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1897,(R Z7222 u83 83),Z1897,Z1897⟩,(R u126 Z3197 126),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨Z758,Z6224,Z758,Z758⟩,⟨(R u106 Z2166 106),Z7808,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3587,(R Z5059 u93 93)⟩,⟨⟨Z1076,Z6656,Z1076,Z1076⟩,(R (R Z2480 u46 46) u64 64),Z3854,Z5218⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5518 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1659,(R Z6881 u52 52),Z1659,Z1659⟩,(R (R (R Z2929 u88 88) u119 119) u128 128),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u106 Z484 106),Z5869,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7329 u83 83),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3352,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6300 u83 83),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2225,(R (R Z7848 u52 52) u119 119),Z2225,Z2225⟩,Z3665,Z5085⟩,⟨⟨Z1195,(R Z6718 u83 83),Z1195,Z1195⟩,(R u121 Z2548 121),Z3880,Z5280⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5582 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u36 Z1724 36),(R Z6900 u119 119),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u121 Z2963 121),(R (R (R Z4818 u12 12) u76 76) u93 93)⟩,⟨⟨Z602,Z6016,Z602,Z602⟩,⟨(R u7 Z1984 7),(R (R Z7570 u83 83) u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3428,Z4935⟩,⟨⟨Z907,(R Z6424 u83 83),Z907,Z907⟩,(R u106 Z2271 106),Z3758,Z5118⟩,⟨⟨(R u121 Z1276 121),(R Z6794 u85 85),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2637 u52 52),(R (R Z4733 u12 12) u76 76),(R Z5327 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5398,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z1401 28),(R (R Z6827 u52 52) u85 85),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨(R u7 Z315 7),(R Z5805 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u36 Z1829 36),(R Z7014 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z3069 u127 127),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z683,(R Z6124 u85 85),Z683,Z683⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z7683 u52 52) u85 85),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3546,(R Z4975 u93 93)⟩,⟨⟨(R u28 Z987 28),(R Z6520 u88 88),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2423,Z3818,Z5195⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5486,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u62 Z1510 62),Z6865,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2833 63),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5841 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1914,(R Z7244 u88 88),Z1914,Z1914⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z4883 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z779 u12 12),Z6240,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7817 u52 52) u119 119),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3594,Z5066⟩,⟨⟨Z1081,(R Z6672 u119 119),Z1081,Z1081⟩,Z2498,Z3861,(R (R Z5229 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5540 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2945 57),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z493,(R Z5950 u119 119),Z493,Z493⟩,⟨Z1956,(R (R Z7490 u83 83) u88 88),Z1956,Z1956⟩,Z3372,Z4906⟩,⟨⟨Z875,Z6328,Z875,Z875⟩,Z2233,Z3675,(R Z5096 u114 114)⟩,⟨⟨Z1202,Z6726,Z1202,Z1202⟩,(R (R Z2581 u52 52) u54 54),Z3884,Z5293⟩⟩,⟨⟨⟨Z269,Z5628,Z269,Z269⟩,⟨Z1765,Z6909,Z1765,Z1765⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4822 u12 12) u76 76) u93 93)⟩,⟨⟨Z621,Z6032,Z621,Z621⟩,⟨(R u7 Z1992 7),(R (R Z7583 u83 83) u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3469,Z4941⟩,⟨⟨(R Z914 u114 114),(R Z6440 u83 83),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2295,Z3762,Z5145⟩,⟨⟨(R u28 Z1291 28),Z6800,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2660 u119 119),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z5335 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5418 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1409 28),(R Z6834 u88 88),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2767 u85 85) u119 119),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R u7 Z337 7),Z5814,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z7026 u119 119),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R Z3118 u122 122) u128 128),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6180,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7713 u88 88),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3551,(R Z4985 u114 114)⟩,⟨⟨(R (R (R Z1021 u83 83) u88 88) u92 92),Z6608,(R (R (R Z1021 u83 83) u88 88) u92 92),(R (R (R Z1021 u83 83) u88 88) u92 92)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3825,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 Z1518 62),Z6869,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2878,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),Z5850,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7266,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3321,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z6264,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z2198,(R Z7825 u52 52),Z2198,Z2198⟩,Z3644,Z5071⟩,⟨⟨(R Z1098 u54 54),(R Z6700 u119 119),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R (R Z2506 u110 110) u128 128),Z3868,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z5567 u93 93),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u65 Z1698 65),(R Z6890 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2955 121),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z518 u12 12),Z5972,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1966,(R (R Z7510 u52 52) u85 85),Z1966,Z1966⟩,Z3384,Z4919⟩,⟨⟨Z883,(R Z6360 u88 88),Z883,Z883⟩,Z2239,Z3719,(R Z5102 u93 93)⟩,⟨⟨(R Z1207 u23 23),(R Z6753 u88 88),(R Z1207 u23 23),(R Z1207 u23 23)⟩,Z2613,(R (R Z3997 u12 12) u76 76),Z5303⟩⟩,⟨⟨⟨Z293,Z5723,Z293,Z293⟩,⟨Z1805,Z6927,Z1805,Z1805⟩,(R u57 Z3021 57),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z6044,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1997 7),(R Z7605 u83 83),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3489,Z4948⟩,⟨⟨(R Z938 u23 23),(R Z6464 u85 85),(R Z938 u23 23),(R Z938 u23 23)⟩,Z2336,Z3778,Z5162⟩,⟨⟨Z1322,(R Z6805 u119 119),Z1322,Z1322⟩,(R (R Z2664 u83 83) u119 119),(R (R (R Z4745 u12 12) u76 76) u114 114),Z5343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6856,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R u126 Z2807 126),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),(R Z5824 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1885,(R Z7176 u85 85),Z1885,Z1885⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z6204,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2125 121),Z7799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3570,Z5047⟩,⟨⟨(R Z1044 u23 23),Z6636,(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z2461,Z3829,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u95 (R (R Z1602 u79 79) u93 93) 95) u127 127),(R Z6876 u52 52),(R (R u95 (R (R Z1602 u79 79) u93 93) 95) u127 127),(R (R u95 (R (R Z1602 u79 79) u93 93) 95) u127 127)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z472,(R Z5858 u114 114),Z472,Z472⟩,⟨Z1931,(R Z7285 u52 52),Z1931,Z1931⟩,Z3331,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩,⟨⟨Z811,Z6280,Z811,Z811⟩,⟨Z2215,(R Z7836 u119 119),Z2215,Z2215⟩,Z3654,Z5077⟩,⟨⟨(R (R (R Z1123 u85 85) u88 88) u94 94),(R (R Z6712 u52 52) u119 119),(R (R (R Z1123 u85 85) u88 88) u94 94),(R (R (R Z1123 u85 85) u88 88) u94 94)⟩,(R u57 Z2515 57),Z3876,Z5245⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z5575 u93 93) u114 114),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u65 Z1704 65),Z6896,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2959 121),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5988 u88 88),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1974 u110 110),Z7548,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3415,Z4929⟩,⟨⟨Z895,(R Z6400 u119 119),Z895,Z895⟩,Z2248,Z3738,(R Z5110 u93 93)⟩,⟨⟨(R u57 Z1248 57),Z6759,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2631,Z4301,(R Z5313 u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5741 u114 114),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6966 u83 83),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z653,(R Z6060 u88 88),Z653,Z653⟩,⟨(R u36 Z2042 36),(R Z7624 u83 83),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3503,Z4953⟩,⟨⟨Z971,(R Z6480 u85 85),Z971,Z971⟩,Z2401,Z3784,Z5173⟩,⟨⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6811 u83 83),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2701,(R (R Z4752 u12 12) u76 76),Z5370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5391 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z1396 28),(R (R Z6817 u83 83) u119 119),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2718 u100 100) u114 114),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R u7 Z308 7),Z5791,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u36 Z1823 36),(R Z6987 u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z3058 121),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R Z678 u46 46),(R Z6100 u119 119),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7662 u85 85),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3531,(R Z4968 u93 93)⟩,⟨⟨(R u28 Z981 28),(R Z6508 u88 88),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u63 Z2411 63),Z3803,Z5187⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5477,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u62 Z1504 62),(R Z6861 u52 52),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2826,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨(R u1 Z398 1),Z5833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1902,(R (R Z7227 u85 85) u88 88),Z1902,Z1902⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R Z4879 u12 12) u76 76)⟩,⟨⟨Z762,(R Z6228 u52 52),Z762,Z762⟩,⟨(R u106 Z2177 106),Z7809,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3589,Z5060⟩,⟨⟨Z1077,Z6660,Z1077,Z1077⟩,Z2485,Z3858,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5519 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1663 1),(R (R Z6883 u52 52) u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2930 u88 88) u128 128),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u106 Z485 106),(R Z5902 u83 83),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7390 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3353,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6304 u85 85),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2226,Z3666,Z5091⟩,⟨⟨Z1197,Z6723,Z1197,Z1197⟩,(R u121 Z2550 121),Z3881,Z5281⟩⟩,⟨⟨⟨Z247,(R Z5584 u93 93),Z247,Z247⟩,⟨(R u106 Z1743 106),Z6903,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z4819 u12 12) u76 76) u93 93)⟩,⟨⟨Z609,Z6020,Z609,Z609⟩,⟨(R u7 Z1986 7),(R (R Z7573 u83 83) u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3443,Z4937⟩,⟨⟨Z911,(R Z6428 u83 83),Z911,Z911⟩,Z2274,Z3759,Z5119⟩,⟨⟨(R u121 Z1277 121),(R Z6795 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2638 u52 52),(R (R Z4734 u12 12) u76 76),(R Z5329 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5400,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z1403 28),(R Z6831 u88 88),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4763 u12 12) u76 76)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5807,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u36 Z1831 36),Z7017,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3071,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z689,Z6148,Z689,Z689⟩,⟨(R u57 Z2095 57),(R (R Z7686 u85 85) u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3547,(R Z4976 u93 93)⟩,⟨⟨Z1012,(R Z6524 u88 88),Z1012,Z1012⟩,Z2428,Z3820,Z5197⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5488 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 Z1513 62),Z6866,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u63 Z2836 63),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z5843,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7245 u88 88),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z782,(R Z6244 u83 83),Z782,Z782⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7822 u119 119),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3596,Z5068⟩,⟨⟨Z1082,Z6680,Z1082,Z1082⟩,(R (R Z2501 u110 110) u128 128),Z3862,(R Z5230 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5554 u93 93),Z141,Z141⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2946 57),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),Z5956,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1957,(R Z7495 u83 83),Z1957,Z1957⟩,Z3373,(R Z4907 u93 93)⟩,⟨⟨Z877,(R Z6348 u119 119),Z877,Z877⟩,Z2236,Z3677,Z5097⟩,⟨⟨(R Z1203 u23 23),Z6731,(R Z1203 u23 23),(R Z1203 u23 23)⟩,(R (R Z2582 u52 52) u54 54),Z3885,Z5295⟩⟩,⟨⟨⟨Z270,Z5630,Z270,Z270⟩,⟨(R u36 Z1771 36),Z6911,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z3018,(R (R (R Z4823 u12 12) u76 76) u93 93)⟩,⟨⟨Z624,Z6036,Z624,Z624⟩,⟨(R u7 Z1993 7),(R (R Z7585 u83 83) u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3471,Z4945⟩,⟨⟨(R Z915 u114 114),(R (R Z6444 u52 52) u83 83),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2310,Z3763,Z5158⟩,⟨⟨(R u28 Z1299 28),Z6801,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2661 u83 83) u119 119),(R (R Z4738 u12 12) u76 76),(R Z5336 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5422 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1412 28),(R Z6835 u88 88),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R Z2771 u85 85) u119 119),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),Z5818,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z7028,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z4870 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6184 u83 83),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7726 u88 88) u119 119),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3564,Z4988⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z6620,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3826,Z5203⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5494 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 Z1519 62),(R Z6872 u52 52),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2888,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z5853 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1924,Z7267,Z1924,Z1924⟩,Z3322,(R (R (R Z4889 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z6268,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z2207,(R Z7828 u52 52),Z2207,Z2207⟩,Z3645,Z5073⟩,⟨⟨(R Z1101 u54 54),(R Z6704 u52 52),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2507,Z3873,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z5569 u93 93),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u65 Z1700 65),Z6893,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2956 121),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨Z519,Z5976,Z519,Z519⟩,⟨Z1969,(R Z7517 u88 88),Z1969,Z1969⟩,Z3385,Z4921⟩,⟨⟨Z885,Z6376,Z885,Z885⟩,Z2241,Z3722,(R Z5106 u93 93)⟩,⟨⟨Z1235,Z6756,Z1235,Z1235⟩,Z2625,(R (R Z3999 u12 12) u76 76),Z5304⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5732 u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6951,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u57 Z3022 57),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6048,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z2030,(R Z7607 u83 83),Z2030,Z2030⟩,Z3498,Z4949⟩,⟨⟨(R Z940 u23 23),(R Z6468 u85 85),(R Z940 u23 23),(R Z940 u23 23)⟩,(R Z2342 u110 110),Z3780,Z5167⟩,⟨⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z6806 u83 83) u85 85),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2665 u83 83) u119 119),(R (R Z4747 u12 12) u76 76),Z5344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5435,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1455,Z6857,Z1455,Z1455⟩,(R u126 Z2812 126),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z5826 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1893,(R Z7203 u85 85),Z1893,Z1893⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2126 121),Z7800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3581,Z5048⟩,⟨⟨(R Z1046 u23 23),Z6644,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R (R Z2475 u46 46) u64 64),Z3830,Z5209⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5515 u93 93) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1606,(R Z6877 u119 119),Z1606,Z1606⟩,Z2916,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨(R u106 Z473 106),Z5863,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1937,(R Z7286 u119 119),Z1937,Z1937⟩,Z3335,(R (R Z4894 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z6284,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2220,(R Z7841 u119 119),Z2220,Z2220⟩,Z3656,Z5079⟩,⟨⟨(R (R (R Z1124 u85 85) u88 88) u94 94),Z6713,(R (R (R Z1124 u85 85) u88 88) u94 94),(R (R (R Z1124 u85 85) u88 88) u94 94)⟩,(R u57 Z2518 57),Z3877,Z5263⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5577 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1706,Z6897,Z1706,Z1706⟩,(R u121 Z2960 121),(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6004,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1975 u110 110),Z7557,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3422,Z4930⟩,⟨⟨Z901,(R (R Z6404 u83 83) u85 85),Z901,Z901⟩,(R u36 Z2250 36),Z3739,(R Z5111 u93 93)⟩,⟨⟨(R u121 Z1265 121),(R Z6762 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2632,Z4633,Z5319⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5743,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6968 u83 83),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u57 Z3032 57),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z654,Z6076,Z654,Z654⟩,⟨Z2044,(R (R Z7625 u52 52) u83 83),Z2044,Z2044⟩,Z3505,Z4955⟩,⟨⟨(R u28 Z972 28),(R Z6484 u85 85),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2402,Z3786,Z5174⟩,⟨⟨Z1341,(R Z6812 u83 83),Z1341,Z1341⟩,Z2710,(R (R Z4753 u12 12) u76 76),Z5382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20435 ok20435)
