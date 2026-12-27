import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23126 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130493675550572552) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1044926382142177288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1008921229322158224) (lf 3490133)) (node (node (lf 352267) (lf 1103478675795738646) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 855765297221861396) (lf 12550824083) (lf 12550824083)) (lf 141302345490641) (lf 123154362794036)) (node (node (lf 1812127763) (lf 1130496976098770982) (lf 1812127763) (lf 1812127763)) (node (lf 140750240579760) (lf 828753601907441700) (lf 140750240579760) (lf 140750240579760)) (lf 2023651) (lf 102265050841116)) (node (node (lf 8043618172539877081226) (lf 134703328460868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12101460473106039078920) (lf 1044949475913236548) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3244301) (lf 1026922981836144694))) (node (node (node (lf 1204359) (lf 1130517864806744072) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 891787498916200456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 48933972254741) (lf 3457383)) (node (node (lf 112711552835717) (lf 1130500273828397082) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 693636808134836246) (lf 101717107859607) (lf 101717107859607)) (lf 128108474425509) (lf 12214255623)) (node (node (lf 14295408787) (lf 134705745018918) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 792724799788285990) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 136349911810076)) (node (node (lf 2214846491) (lf 138004280197194) (lf 2214846491) (lf 2214846491)) (lf 12175256455500754599946) (lf 3195163) (lf 13691732026))) (node (node (node (lf 2483134469) (lf 1130500272888872972) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 6051225687487578062860) (lf 846771849111306380) (lf 846771849111306380)) (lf 135254830006422) (lf 3383707)) (node (node (lf 1433745) (lf 16443179040) (lf 1433745) (lf 1433745)) (node (lf 105015911211163) (lf 130857454190614) (lf 105015911211163) (lf 105015911211163)) (lf 127008828350631) (lf 1117002667811340360)) (node (node (lf 1499287) (lf 1103490772168654896) (lf 1499287) (lf 1499287)) (node (lf 125908377182341) (lf 1044943976341749798) (lf 125908377182341) (lf 125908377182341)) (lf 1121531563521933496) (lf 1008926174841929818)) (node (node (lf 999903581552459926) (lf 5682227753418909384712) (lf 999903581552459926) (lf 999903581552459926)) (lf 114362968211596) (lf 3473717) (lf 14631403610))) (node (node (node (lf 73735) (lf 1130496974890811412) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 855785093665898508) (lf 12819226791) (lf 12819226791)) (lf 1126021967331803290) (lf 100067101990966)) (node (node (lf 5435957261) (lf 1130496975964553252) (lf 5435957261) (lf 5435957261)) (node (lf 11732412989545260630046) (lf 101165405241370) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407076245678) (lf 16643981323)) (node (node (lf 50031738724379) (lf 134704134553680) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486173379) (lf 130857454403632) (lf 127007486173379) (lf 127007486173379)) (lf 3195139) (lf 1117002666804314164)) (node (node (lf 15235080355) (lf 693629115311538184) (lf 15235080355) (lf 15235080355)) (lf 16040714439) (lf 3342661) (lf 136354072559706)))) (node (node (node (node (lf 155659) (lf 1103478674856214536) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 7305703361494888349704) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5704933443) (lf 3227993)) (node (node (lf 1400971) (lf 1130511268676403222) (lf 1400971) (lf 1400971)) (node (lf 1387137825643986964) (lf 1044928581970771988) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 140752589668560) (lf 136348502523956)) (node (node (lf 14161191059) (lf 138001058676774) (lf 14161191059) (lf 14161191059)) (node (lf 4765294659) (lf 7305703376888051138596) (lf 4765294659) (lf 4765294659)) (lf 2056403) (lf 13691486236)) (node (node (lf 15944730714125) (lf 134706147917892) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035271) (lf 127556637098054) (lf 128107132035271) (lf 128107132035271)) (lf 3211535) (lf 981896881167351862))) (node (node (node (lf 1335435) (lf 138004279656456) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1044949471886704648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1531272257522401300) (lf 3252619)) (node (node (lf 7527046280383705464964) (lf 1130512368456482842) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925158) (lf 7305604289999667413014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1099005867797004452) (lf 954865384644313146)) (node (node (lf 14295408773) (lf 1130511270018580522) (lf 14295408773) (lf 14295408773)) (node (lf 125907571876035) (lf 891813892429758502) (lf 125907571876035) (lf 125907571876035)) (lf 16712130791) (lf 12215222326)) (node (node (lf 2080595991) (lf 134705745363024) (lf 2080595991) (lf 2080595991)) (lf 8043708269824413548682) (lf 3178785) (lf 1026940574290886714))) (node (node (node (lf 4630814725) (lf 1130514566540247052) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 7010456379322219577356) (lf 3288719399) (lf 3288719399)) (lf 66526426865737) (lf 11543830539)) (node (node (lf 1695883) (lf 138001863180320) (lf 1695883) (lf 1695883)) (node (lf 9224227824150619963546) (lf 101165404782618) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076870068535266394278) (lf 136353133158520)) (node (node (lf 10134659209) (lf 1103496269726875696) (lf 10134659209) (lf 10134659209)) (node (lf 8412670170696942895236) (lf 1071971071664193574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056381) (lf 15033794656)) (node (node (lf 1297089471455674396) (lf 6493884492663606050824) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 6376005711) (lf 3424567) (lf 15436709990))) (node (node (node (lf 1122439) (lf 1130507970007253012) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 127552744783884) (lf 1450033) (lf 1450033)) (lf 12913153249393756454942) (lf 119858311290970)) (node (node (lf 3288604689) (lf 138001058660388) (lf 3288604689) (lf 3288604689)) (node (lf 12819292319) (lf 101166210138144) (lf 12819292319) (lf 12819292319)) (lf 663601) (lf 11544002588)) (node (node (lf 85232590831888008332066826) (lf 16443572408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646665) (lf 108863999901766) (lf 1646665) (lf 1646665)) (lf 3350935) (lf 14227767348)) (node (node (lf 1351717) (lf 792708304429383688) (lf 1351717) (lf 1351717)) (lf 6510223433) (lf 3260743) (lf 16644866168)))) (node (node (node (node (lf 548899) (lf 1130507969201946632) (lf 548899) (lf 548899)) (node (lf 3288653833) (lf 891813890416492552) (lf 3288653833) (lf 3288653833)) (lf 14295916739) (lf 3440987)) (node (node (lf 9887580933094851559428) (lf 137998776336406) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34638307581975) (lf 127555698065428) (lf 34638307581975) (lf 34638307581975)) (lf 6913024035) (lf 112162400952374)) (node (node (lf 7748434236364146507923) (lf 1103490771497566246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 7674737337554715590692) (lf 13624713411) (lf 13624713411)) (lf 1728691) (lf 1026940572277620764)) (node (node (lf 86322065875085) (lf 134703462678598) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455598217) (lf 127557308186704) (lf 114912455598217) (lf 114912455598217)) (lf 3178773) (lf 1026940574022451254))) (node (node (node (lf 1597603) (lf 1130485979237498892) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 5534689831825006821388) (lf 837765199679471754) (lf 837765199679471754)) (lf 1098995421161226388) (lf 3449251)) (node (node (lf 647185) (lf 138004279803930) (lf 647185) (lf 647185)) (node (lf 9076653868811560468630) (lf 747680007421476886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1612353544697692198) (lf 1008908580441292858)) (node (node (lf 10256632915856606773254) (lf 138000118513706) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747322053) (lf 999900283486847014) (lf 117111747322053) (lf 117111747322053)) (lf 2023607) (lf 1117002670294368328)) (node (node (lf 6375596055) (lf 134705073340504) (lf 6375596055) (lf 6375596055)) (lf 981897982089117834) (lf 3227943) (lf 136351925076026))) (node (node (node (lf 13221568645) (lf 134706147459084) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 747674506507845644) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 837755301926486044)) (node (node (lf 1433759) (lf 16442392608) (lf 1433759) (lf 1433759)) (node (lf 12685107373) (lf 6125057707475405668378) (lf 12685107373) (lf 12685107373)) (lf 128108608659657) (lf 14228217940)) (node (node (lf 101165137297544) (lf 134705745100848) (lf 101165137297544) (lf 101165137297544)) (node (lf 12027628456416746422278) (lf 127555698245674) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 140754267570364) (lf 15436447846)) (node (node (lf 2885984291) (lf 6124994647185017716744) (lf 2885984291) (lf 2885984291)) (lf 14027448523) (lf 3440955) (lf 1026943874570649684))) (node (node (node (lf 1122313) (lf 138004682407956) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1044917586854330388) (lf 3691421747) (lf 3691421747)) (lf 14967070927) (lf 100064618266676)) (node (node (lf 11879456909) (lf 1103490771363348516) (lf 11879456909) (lf 11879456909)) (node (lf 12819308721) (lf 127555160375328) (lf 12819308721) (lf 12819308721)) (lf 679987) (lf 6863008536317934354460)) (node (node (lf 120407060603027) (lf 1130512370872401982) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852103) (lf 15570763864) (lf 48933703852103) (lf 48933703852103)) (lf 3383707) (lf 125359358738484)) (node (node (lf 125905692565637) (lf 7305649318299359805448) (lf 125905692565637) (lf 125905692565637)) (lf 123709085556937) (lf 3162443) (lf 1103463281693196296)))) (node (node (node (node (lf 1204357) (lf 1130512367248523272) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7453367386077380771848) (lf 1400875) (lf 1400875)) (lf 1728659) (lf 3440993)) (node (node (lf 112710479126669) (lf 138004682424342) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957927) (lf 7674737328758622568468) (lf 101717107957927) (lf 101717107957927)) (lf 15504007363) (lf 1008906381149601846)) (node (node (lf 46732801187861) (lf 1103496269055787046) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161600707) (lf 130857454305316) (lf 14161600707) (lf 14161600707)) (lf 2007253) (lf 9150593952646429409308)) (node (node (lf 103364630364300) (lf 134706147934278) (lf 103364630364300) (lf 103364630364300)) (lf 8560226109437932765320) (lf 3227927) (lf 1117018064128245814))) (node (node (node (lf 1409359877) (lf 1103473177566429196) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 7010429357724455305228) (lf 97318390243469) (lf 97318390243469)) (lf 135254830104774) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 137999849668640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 1044943975268007958) (lf 1531963) (lf 1531963)) (lf 135805324288199) (lf 1116994971498381370)) (node (node (lf 12282159251) (lf 134702523875376) (lf 12282159251) (lf 12282159251)) (node (lf 125907571875973) (lf 882796792335859750) (lf 125907571875973) (lf 125907571875973)) (lf 206716307161176) (lf 1008922876307046484)) (node (node (lf 14966579355) (lf 138004280361054) (lf 14966579355) (lf 14966579355)) (lf 114912724033677) (lf 3244331) (lf 123158724870216))) (node (node (node (lf 11074183301) (lf 1130488178797658132) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 828753600296828940) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 125354795687964)) (node (node (lf 1187857) (lf 16443572256) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 1044928582373425178) (lf 12684992669) (lf 12684992669)) (lf 136355080093896) (lf 1117015861950873696)) (node (node (lf 12349259912) (lf 138001461477438) (lf 12349259912) (lf 12349259912)) (node (lf 12027736546106338197510) (lf 882802289893998640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17249018081) (lf 12482723892)) (node (node (lf 12013838499) (lf 6125012661583527231496) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 3547567) (lf 126458065109076))) (node (node (node (lf 900799099506311300) (lf 1130493676490096662) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550856883) (lf 7010456383720266088468) (lf 12550856883) (lf 12550856883)) (lf 53332690018337) (lf 109960223064116)) (node (node (lf 14027202705) (lf 1130525563267301412) (lf 14027202705) (lf 14027202705)) (node (lf 17248493745) (lf 127556502716448) (lf 17248493745) (lf 17248493745)) (lf 2007267) (lf 7379535384781250838556)) (node (node (lf 6862900449933387776138) (lf 1130525565012131902) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535120437257) (lf 1044943977952362558) (lf 44535120437257) (lf 44535120437257)) (lf 3260681) (lf 136354743648308)) (node (node (lf 125355869642884) (lf 6494001586253917896712) (lf 125355869642884) (lf 125355869642884)) (lf 1008921229322191048) (lf 3260753) (lf 1130488177992351752))))) (node (node (node (node (node (lf 286725) (lf 1103473177297993736) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 1071947979906400264) (lf 127005875298467) (lf 127005875298467)) (lf 1008921229187940496) (lf 3539285)) (node (node (lf 614411) (lf 1130500273559961622) (lf 614411) (lf 614411)) (node (lf 837769598262853778) (lf 7674584206371291693076) (lf 837769598262853778) (lf 837769598262853778)) (lf 140752589668560) (lf 126453166161972)) (node (node (lf 10134659219) (lf 1103478676869480486) (lf 10134659219) (lf 10134659219)) (node (lf 140750240546992) (lf 7305658340891777351716) (lf 140750240546992) (lf 140750240546992)) (lf 2023635) (lf 8265042150715703230492)) (node (node (lf 1286173) (lf 138001863344196) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 127556502880324) (lf 114912455614661) (lf 114912455614661)) (lf 3260685) (lf 102266795671606))) (node (node (node (lf 1335431) (lf 134699301928968) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 1044943974328483848) (lf 96218878664867) (lf 96218878664867)) (lf 1531272257522516036) (lf 3285391)) (node (node (lf 112711552966797) (lf 138001058578458) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 6051225692985136201750) (lf 135802102669479) (lf 135802102669479)) (lf 125909316706469) (lf 12214951990)) (node (node (lf 117108525670547) (lf 138004682555430) (lf 117108525670547) (lf 117108525670547)) (node (lf 11953868501719538221060) (lf 1071953479477887014) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 974951) (lf 119858310889524)) (node (node (lf 2214846487) (lf 138004682850378) (lf 2214846487) (lf 2214846487)) (lf 113813212455107) (lf 3244315) (lf 1026937275755954234))) (node (node (node (lf 4630618117) (lf 1130507969470382092) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 6125012663782550487052) (lf 846773498580074636) (lf 846773498580074636)) (lf 1108007568218308758) (lf 3408255)) (node (node (lf 1695889) (lf 16845832224) (lf 1695889) (lf 1695889)) (node (lf 102816351084699) (lf 738675003700281370) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941383) (lf 119860458774618)) (node (node (lf 10671546515) (lf 1130512369932877872) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172896167502018) (lf 1071965574105972774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056411) (lf 125358956707930)) (node (node (lf 53328528777233) (lf 630578716770140168) (lf 53328528777233) (lf 53328528777233)) (lf 1695823) (lf 3522869) (lf 15034056800))) (node (node (node (lf 188423) (lf 1103478675661520916) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 127555697999884) (lf 16040452263) (lf 16040452263)) (lf 1126020317460381850) (lf 102266125246522)) (node (node (lf 2214731785) (lf 1103478676735262756) (lf 2214731785) (lf 2214731785)) (node (lf 12819325111) (lf 127555698114586) (lf 12819325111) (lf 12819325111)) (lf 16040706222) (lf 16644137080)) (node (node (lf 50031738740763) (lf 138002669437008) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503777987) (lf 104465953390654) (lf 15503777987) (lf 15503777987)) (lf 3227907) (lf 119860458373172)) (node (node (lf 12013887651) (lf 1044919785072312328) (lf 12013887651) (lf 12013887651)) (lf 16040845519) (lf 3162439) (lf 15302656096)))) (node (node (node (node (lf 548875) (lf 1130500272620437512) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 7453277314084833198088) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5704933395) (lf 3277145)) (node (node (lf 1663115) (lf 1130512368188047382) (lf 1663115) (lf 1663115)) (node (lf 169328347742228) (lf 1044931880505704468) (lf 169328347742228) (lf 169328347742228)) (lf 17181712592) (lf 837769595577647158)) (node (node (lf 10403111059) (lf 1130507971215212582) (lf 10403111059) (lf 10403111059)) (node (lf 5033730115) (lf 792723700276658212) (lf 5033730115) (lf 5033730115)) (lf 2056371) (lf 1026937273742688284)) (node (node (lf 18143888187405) (lf 138004682801220) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912455614601) (lf 130857454583878) (lf 114912455614601) (lf 114912455614601)) (lf 3244303) (lf 13691699254))) (node (node (node (lf 1597579) (lf 134706147426312) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 1071971069650927624) (lf 783720904639398026) (lf 783720904639398026)) (lf 117112149942421) (lf 3375481)) (node (node (lf 7527046286980775231620) (lf 1130514567479771162) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925142) (lf 693636811892932630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1099004218327990436) (lf 954865384912748602)) (node (node (lf 117108525670533) (lf 1130512369530224682) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 909828290939273254) (lf 117111747289283) (lf 117111747289283)) (lf 2040055) (lf 12483657786)) (node (node (lf 4228112411) (lf 138004280246352) (lf 4228112411) (lf 4228112411)) (lf 927853687049044106) (lf 3211553) (lf 119859250413626))) (node (node (node (lf 9463472261) (lf 1130517865075179532) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 693631314334793740) (lf 4228259887) (lf 4228259887)) (lf 66526963769417) (lf 94568470110236)) (node (node (lf 1302663) (lf 138002265882656) (lf 1302663) (lf 1302663)) (node (lf 9224218816401005428890) (lf 855768595756744730) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076843046387410583718) (lf 1008922873824018516)) (node (node (lf 12416376981) (lf 1130517867491098672) (lf 12416376981) (lf 12416376981)) (node (lf 8412670172895966150788) (lf 127554489614374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2105589) (lf 1117015864433901664)) (node (node (lf 1297089471455674384) (lf 1044912088490803208) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 5302214727) (lf 3522871) (lf 16644669560))) (node (node (node (lf 1237127) (lf 1130514567077117972) (lf 1237127) (lf 1237127)) (node (lf 11879702701) (lf 130857454108684) (lf 11879702701) (lf 11879702701)) (lf 15101321435) (lf 123156846174304)) (node (node (lf 5436088337) (lf 1103486373316771876) (lf 5436088337) (lf 5436088337)) (node (lf 860289795624386718) (lf 91265370996768) (lf 860289795624386718) (lf 860289795624386718)) (lf 974931) (lf 1008892084880834588)) (node (node (lf 85232590957989897410068490) (lf 16443621560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453701) (lf 127556637884486) (lf 44535120453701) (lf 44535120453701)) (lf 3449251) (lf 1117009263874179124)) (node (node (lf 3557072931) (lf 882780298318970888) (lf 3557072931) (lf 3557072931)) (lf 12396644407632502259728) (lf 3342663) (lf 136354877866086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103489669972656136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 127555697967112) (lf 3288637449) (lf 3288637449)) (lf 14295916691) (lf 3211615)) (node (node (lf 1206973497100812292) (lf 1130525562327777302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512784544503578662) (lf 1044939577087213588) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504023779) (lf 112162400985142)) (node (node (lf 1220629) (lf 1130512369261789222) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 891802892078989348) (lf 14161584323) (lf 14161584323)) (lf 9224480056518695862450) (lf 119857237147676)) (node (node (lf 103914386186389) (lf 1130525565549002822) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595131529) (lf 130857454665808) (lf 128106595131529) (lf 128106595131529)) (lf 3195157) (lf 1026943872557383734))) (node (node (node (lf 7158066364012550996100) (lf 1130488178260787212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 666609712812425228) (lf 97318390292645) (lf 97318390292645)) (lf 134154714382484) (lf 3473785)) (node (node (lf 385031) (lf 138004682457114) (lf 385031) (lf 385031)) (node (lf 1515703) (lf 1044931880639922198) (lf 1515703) (lf 1515703)) (lf 128108608643271) (lf 1035930177937129530)) (node (node (lf 1252017190627065862) (lf 1130525563669954602) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125907840344261) (lf 127555698212902) (lf 125907840344261) (lf 125907840344261)) (lf 2039929) (lf 119860459044954)) (node (node (lf 6375858207) (lf 16443572312) (lf 6375858207) (lf 6375858207)) (lf 114912724082885) (lf 3260711) (lf 13691846728))) (node (node (node (lf 10000375941) (lf 138004682342412) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 765688905285763084) (lf 11879702699) (lf 11879702699)) (lf 1558297154224275530) (lf 954848892238331932)) (node (node (lf 1695903) (lf 16845045792) (lf 1695903) (lf 1695903)) (node (lf 12685107357) (lf 6494001596149522546714) (lf 12685107357) (lf 12685107357)) (lf 136904835899593) (lf 1117009264881107028)) (node (node (lf 10067542152) (lf 138004279984176) (lf 10067542152) (lf 10067542152)) (node (lf 98531217785703672605851654) (lf 1071961176327831594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 25636552798) (lf 16644407416)) (node (node (lf 2886000675) (lf 6493929528659879837704) (lf 2886000675) (lf 2886000675)) (lf 14027448519) (lf 3244351) (lf 123159530176596))) (node (node (node (lf 9740205138888510980100) (lf 1130488178931875862) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 6125012668180596998164) (lf 3959857203) (lf 3959857203)) (lf 1008928926708908190) (lf 100064886702132)) (node (node (lf 14026940557) (lf 1130512369127571492) (lf 14026940557) (lf 14026940557)) (node (lf 17248542905) (lf 104465953177632) (lf 17248542905) (lf 17248542905)) (lf 1666396739890462770) (lf 918834390011133980)) (node (node (lf 120409073885339) (lf 1130514569895690302) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120453641) (lf 127558248497246) (lf 44535120453641) (lf 44535120453641)) (lf 3178761) (lf 15033172020)) (node (node (lf 94569074278532) (lf 7453223270889304653832) (lf 94569074278532) (lf 94569074278532)) (lf 114912724066449) (lf 3195211) (lf 1103464381204840456)))) (node (node (node (node (lf 1335429) (lf 1103492968507588616) (lf 1335429) (lf 1335429)) (node (lf 32438747488291) (lf 882780299661443080) (lf 32438747488291) (lf 32438747488291)) (lf 14698569923) (lf 3490145)) (node (node (lf 112711552868493) (lf 137999044313114) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957911) (lf 1044949472692011028) (lf 101717107957911) (lf 101717107957911)) (lf 15504007331) (lf 1008906381418037302)) (node (node (lf 46732801122309) (lf 1130517866820010022) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235342531) (lf 828755801064947750) (lf 15235342531) (lf 15235342531)) (lf 2023543) (lf 15302098972)) (node (node (lf 846763051944411276) (lf 138004682817606) (lf 846763051944411276) (lf 846763051944411276)) (lf 1044945627757707400) (lf 3277079) (lf 136351656640566))) (node (node (node (lf 2483101701) (lf 1130494775330652172) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 5682272791614206427148) (lf 103915460010125) (lf 103915460010125)) (lf 122059885166742) (lf 3219847)) (node (node (lf 1187979) (lf 138000118136864) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 1044946174291296278) (lf 34638576050203) (lf 34638576050203)) (lf 128108608413863) (lf 112163608911944)) (node (node (lf 1237139) (lf 1130507971886301232) (lf 1237139) (lf 1237139)) (node (lf 125908377247941) (lf 1071964474594328614) (lf 125908377247941) (lf 125908377247941)) (lf 25233924184) (lf 125358554054740)) (node (node (lf 12819095703) (lf 138004683014238) (lf 12819095703) (lf 12819095703)) (lf 114362968260804) (lf 3375413) (lf 15302459464))) (node (node (node (lf 13221666949) (lf 137998641659924) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 7453232280287582666764) (lf 11745452199) (lf 11745452199)) (lf 120410684874907) (lf 10469212171)) (node (node (lf 1140957193) (lf 16846274592) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 1044931880908357658) (lf 1564735) (lf 1564735)) (lf 136355080077512) (lf 1867787)) (node (node (lf 12349243528) (lf 134703329247300) (lf 12349243528) (lf 12349243528)) (node (lf 13490512067) (lf 891809489148756016) (lf 13490512067) (lf 13490512067)) (lf 2105593) (lf 954873077803057204)) (node (node (lf 15235063971) (lf 6493947543058389352456) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 3178821) (lf 136353669906516))) (node (node (node (lf 1138699) (lf 1103473178237517846) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 693635712381304852) (lf 12282388643) (lf 12282388643)) (lf 53332689952801) (lf 13691314228)) (node (node (lf 1204243) (lf 134705745002532) (lf 1204243) (lf 1204243)) (node (lf 104466222612656) (lf 127556636950560) (lf 104466222612656) (lf 104466222612656)) (lf 2007251) (lf 918836589034422300)) (node (node (lf 8043492070650799079562) (lf 138004280098878) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933166948361) (lf 891820484265033796) (lf 48933166948361) (lf 48933166948361)) (lf 3326217) (lf 16643981364)) (node (node (lf 1368103) (lf 828753600028393480) (lf 1368103) (lf 1368103)) (lf 8265082710607389065360) (lf 3342673) (lf 134699301470216))))) (node (node (node (node (node (lf 548869) (lf 1130494775062216712) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 828759097586614280) (lf 819750800901554310) (lf 819750800901554310)) (lf 1728595) (lf 3178841)) (node (node (lf 1155211) (lf 138001058545686) (lf 1155211) (lf 1155211)) (node (lf 169328347856932) (lf 828753600833699860) (lf 169328347856932) (lf 169328347856932)) (lf 15101313232) (lf 1105972)) (node (node (lf 10403094675) (lf 1130500274633703462) (lf 10403094675) (lf 10403094675)) (node (lf 140750106329264) (lf 747687704002871332) (lf 140750106329264) (lf 140750106329264)) (lf 2023603) (lf 109961632350236)) (node (node (lf 18143888236565) (lf 134705745264708) (lf 18143888236565) (lf 18143888236565)) (node (lf 128106595147973) (lf 936857580050448454) (lf 128106595147973) (lf 128106595147973)) (lf 3326221) (lf 8265042165009354391606))) (node (node (node (lf 1597575) (lf 1130525561388253192) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 1044946173351772168) (lf 102816082665643) (lf 102816082665643)) (lf 1531272257522515988) (lf 3482023)) (node (node (lf 6346382602072256233604) (lf 1130507970409906202) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642742935) (lf 828747003898052630) (lf 105015642742935) (lf 105015642742935)) (lf 128108474179749) (lf 1116992772206690358)) (node (node (lf 10537312389) (lf 1130500274902138922) (lf 10537312389) (lf 10537312389)) (node (lf 1459205866317692932) (lf 855785095410728998) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 974903) (lf 1409076)) (node (node (lf 4228128799) (lf 1103503968455868496) (lf 4228128799) (lf 4228128799)) (lf 120410416455883) (lf 3391773) (lf 116560715481146))) (node (node (node (lf 2483200005) (lf 1130511268005314572) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 6272586616372495335436) (lf 1433647) (lf 1433647)) (lf 53332287332425) (lf 3441023)) (node (node (lf 1302667) (lf 138001460477984) (lf 1302667) (lf 1302667)) (node (lf 9224227824150620029098) (lf 747682203089240090) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131407143297191) (lf 126457528508518)) (node (node (lf 12282159251) (lf 1103492971191943216) (lf 12282159251) (lf 12282159251)) (node (lf 7822338331541218279556) (lf 936839987864404006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056379) (lf 14631141466)) (node (node (lf 1297054836638056464) (lf 6051162634893771505672) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 5436465227) (lf 3359031) (lf 1867980))) (node (node (node (lf 319495) (lf 134702523645972) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 1044942875085275148) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 13691617419)) (node (node (lf 3288473609) (lf 1130500274499485732) (lf 3288473609) (lf 3288473609)) (node (lf 12819325103) (lf 1044943975536443418) (lf 12819325103) (lf 12819325103)) (lf 131407076245678) (lf 981879287236476956)) (node (node (lf 50031738707987) (lf 16443179096) (lf 50031738707987) (lf 50031738707987)) (node (lf 15503843527) (lf 127556101013566) (lf 15503843527) (lf 15503843527)) (lf 3252619) (lf 1671220)) (node (node (lf 15235113123) (lf 738665108095631368) (lf 15235113123) (lf 15235113123)) (lf 8781650092566125297862) (lf 3211591) (lf 136354475212896)))) (node (node (node (node (lf 286739) (lf 134702523547656) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 792708307113869320) (lf 3288653861) (lf 3288653861)) (lf 1745107) (lf 3359067)) (node (node (lf 1155085) (lf 1130514567211335702) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 936849887495585812) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 900819990092513334)) (node (node (lf 14161207443) (lf 1103489671985922086) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 127555698196516) (lf 5033746499) (lf 5033746499)) (lf 1859795) (lf 116558702215196)) (node (node (lf 1279039888305635348) (lf 1130514570432561222) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 128106595147913) (lf 1044949476315889738) (lf 128106595147913) (lf 128106595147913)) (lf 3260687) (lf 1026937275487518774))) (node (node (node (lf 1335443) (lf 138004682309640) (lf 1335443) (lf 1335443)) (node (lf 837765199746654346) (lf 127552476348424) (lf 837765199746654346) (lf 837765199746654346)) (lf 134154714497220) (lf 3408249)) (node (node (lf 253969) (lf 1130517866014703642) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 1044919786011836438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1099005867796758692) (lf 981886982408585274)) (node (node (lf 954848892909928580) (lf 1130514568553513002) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311491) (lf 936849888703545382) (lf 125907840311491) (lf 125907840311491)) (lf 2023655) (lf 954873083708735560)) (node (node (lf 6375596059) (lf 134706148016208) (lf 6375596059) (lf 6375596059)) (lf 981897982156300426) (lf 3244321) (lf 123157785346106))) (node (node (node (lf 10000343173) (lf 1130525561656688652) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1044919785340747788) (lf 3154468903) (lf 3154468903)) (lf 1549291054346960968) (lf 85771235524636)) (node (node (lf 1433735) (lf 134704133701664) (lf 1433735) (lf 1433735)) (node (lf 9224227823600260169882) (lf 84668301180954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870067985174806694) (lf 1035944471588290644)) (node (node (lf 12416376969) (lf 134701986283568) (lf 12416376969) (lf 12416376969)) (node (lf 8412670172896167501956) (lf 130857454321702) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2105533) (lf 1867948)) (node (node (lf 1297089471455658000) (lf 5682272789415183171592) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 6375989323) (lf 3359035) (lf 1026940576035717204))) (node (node (node (lf 1368199) (lf 134705744871444) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 5682272796012252938260) (lf 11879686289) (lf 11879686289)) (lf 15101321423) (lf 1409035)) (node (node (lf 5436219409) (lf 1130507971080994852) (lf 5436219409) (lf 5436219409)) (node (lf 12819341497) (lf 127554489204768) (lf 12819341497) (lf 12819341497)) (lf 974899) (lf 10469408796)) (node (node (lf 102815008792731) (lf 16846274744) (lf 102815008792731) (lf 102815008792731)) (node (lf 48933166964805) (lf 127556906319946) (lf 48933166964805) (lf 48933166964805)) (lf 3514795) (lf 125358956036148)) (node (node (lf 3557072901) (lf 127552475889672) (lf 3557072901) (lf 3557072901)) (lf 123709085573325) (lf 3457353) (lf 1103458883646619656)))) (node (node (node (node (lf 1106053) (lf 1130511267736879112) (lf 1106053) (lf 1106053)) (node (lf 162730942447652) (lf 1044939576281907208) (lf 162730942447652) (lf 162730942447652)) (lf 1794259) (lf 3277151)) (node (node (lf 1206980094371930122) (lf 134705744887830) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11437512784544503578646) (lf 7674728321559367811092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789635) (lf 954863185889493046)) (node (node (lf 29139004465171) (lf 1103492970520854566) (lf 29139004465171) (lf 29139004465171)) (node (lf 15235326147) (lf 1044943976207532068) (lf 15235326147) (lf 15235326147)) (lf 2040053) (lf 1026943870812553244)) (node (node (lf 86321998758028) (lf 134705745281094) (lf 86321998758028) (lf 86321998758028)) (node (lf 128107132035209) (lf 15973810264) (lf 128107132035209) (lf 128107132035209)) (lf 3227925) (lf 123157516910646))) (node (node (node (lf 1089541) (lf 137998104789004) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 6272559594774731063308) (lf 97318390292621) (lf 97318390292621)) (lf 14161600663) (lf 3506553)) (node (node (lf 647199) (lf 134701180551200) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 127555698081814) (lf 16711622839) (lf 16711622839)) (lf 131407277777095) (lf 12483354682)) (node (node (lf 1252030385236402182) (lf 138004279935018) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 125908377215173) (lf 130854233096230) (lf 125908377215173) (lf 125908377215173)) (lf 206716307161176) (lf 1671340)) (node (node (lf 10671579287) (lf 16846274648) (lf 10671579287) (lf 10671579287)) (lf 114912724082829) (lf 3457321) (lf 8265096218100487585864))) (node (node (node (lf 11074117765) (lf 1103464382010146836) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 855760899175350284) (lf 11879702695) (lf 11879702695)) (lf 1558297154224275482) (lf 981870490002604060)) (node (node (lf 1695919) (lf 134705073340448) (lf 1695919) (lf 1695919)) (node (lf 1548461) (lf 828753601236353050) (lf 1548461) (lf 1548461)) (lf 136355080093924) (lf 1008926172627337306)) (node (node (lf 12349259924) (lf 134706147754032) (lf 12349259924) (lf 12349259924)) (node (lf 12027736542807803314182) (lf 127555698294832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 25636552766) (lf 837769590141796404)) (node (node (lf 11208532131) (lf 1044917586049024008) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 3277119) (lf 15302557780))) (node (node (node (lf 13490004101) (lf 137998775877654) (lf 13490004101) (lf 13490004101)) (node (lf 3557187603) (lf 6272586620770541846548) (lf 3557187603) (lf 3557187603)) (lf 1843297) (lf 102263641554996)) (node (node (lf 11879456905) (lf 1130514568150859812) (lf 11879456905) (lf 11879456905)) (node (lf 17248542897) (lf 15570763808) (lf 17248542897) (lf 17248542897)) (lf 2023669) (lf 1026920781068025884)) (node (node (lf 120409073901723) (lf 1130517868430622782) (lf 120409073901723) (lf 120409073901723)) (node (lf 48933166964745) (lf 130856783380574) (lf 48933166964745) (lf 48933166964745)) (lf 3211529) (lf 1117015860944044084)) (node (node (lf 125355869642914) (lf 738665111585325064) (lf 125355869642914) (lf 125355869642914)) (lf 123709085556881) (lf 3178833) (lf 1130485978969063432)))) (node (node (node (node (lf 1597573) (lf 1130514566271811592) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1044942874816839688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14698569875) (lf 3514795)) (node (node (lf 95118293049477) (lf 1130494776270176282) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 127553281654804) (lf 105015777091751) (lf 105015777091751)) (lf 1035953273856082082) (lf 1035927978913873974)) (node (node (lf 10182981046450943836164) (lf 134701315194918) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235375299) (lf 828759099599880230) (lf 15235375299) (lf 15235375299)) (lf 991351) (lf 1117018062383415324)) (node (node (lf 103364630315148) (lf 1130517869235929162) (lf 103364630315148) (lf 103364630315148)) (lf 1044949476249747592) (lf 3326231) (lf 8043681238323460374586))) (node (node (node (lf 4630585349) (lf 1130496974353940492) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123812) (lf 675616912067182604) (lf 846773498580123812) (lf 846773498580123812)) (lf 135254830104726) (lf 3416479)) (node (node (lf 1187975) (lf 134701985955872) (lf 1187975) (lf 1187975)) (node (lf 1414164371814629402) (lf 1044949472826228758) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407143526599) (lf 125357748445256)) (node (node (lf 12282224791) (lf 1103489672657010736) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289221) (lf 7674737338654227218470) (lf 117111747289221) (lf 117111747289221)) (lf 1153058410315284712) (lf 14228488276)) (node (node (lf 14966579351) (lf 16443621608) (lf 14966579351) (lf 14966579351)) (lf 114362968260748) (lf 3391797) (lf 136352864600136))) (node (node (node (lf 13221798021) (lf 1103473178103300116) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 1044926382410612748) (lf 12819226795) (lf 12819226795)) (lf 1126021967331868874) (lf 1116978478823964700)) (node (node (lf 2214731789) (lf 1103473179177041956) (lf 2214731789) (lf 2214731789)) (node (lf 4228341815) (lf 855785094605422618) (lf 4228341815) (lf 4228341815)) (lf 16040902862) (lf 1117019160485757030)) (node (node (lf 1269787) (lf 138001998348358) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 1044949474571059248) (lf 13893181639) (lf 13893181639)) (lf 2105569) (lf 1008916274136809524)) (node (node (lf 11476983971) (lf 828747002958528520) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 3195205) (lf 123159932829786))) (node (node (node (lf 106507) (lf 1130494776001740822) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 765693303332274196) (lf 12282388627) (lf 12282388627)) (lf 53332287299617) (lf 116557292929076)) (node (node (lf 1543675923) (lf 134706147655716) (lf 1543675923) (lf 1543675923)) (node (lf 1153025970829459632) (lf 15569977376) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 2007219) (lf 8043618171436002656284)) (node (node (lf 8043618172539944263818) (lf 138004682752062) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 48933703852041) (lf 1044943978355015748) (lf 48933703852041) (lf 48933703852041)) (lf 3178765) (lf 7822257256844736544822)) (node (node (lf 6912663591) (lf 7305658325498614562824) (lf 6912663591) (lf 6912663591)) (lf 941365585509941392) (lf 3391829) (lf 137997836353544))))) (node (node (node (node (node (lf 155655) (lf 1130496974085505032) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 7010555456314998652936) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107603027) (lf 3211609)) (node (node (lf 1269899) (lf 1130507970141470742) (lf 1269899) (lf 1269899)) (node (lf 169328347856916) (lf 7674593213570546450452) (lf 169328347856916) (lf 169328347856916)) (lf 17181712606) (lf 1138740)) (node (node (lf 12013707411) (lf 134702523793446) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 828759099465662500) (lf 1597507) (lf 1597507)) (lf 2056419) (lf 9150485866255372320796)) (node (node (lf 18143888236557) (lf 138004280148036) (lf 18143888236557) (lf 18143888236557)) (node (lf 110514274869385) (lf 1044949476047454278) (lf 110514274869385) (lf 110514274869385)) (lf 3162383) (lf 109963377180726))) (node (node (node (lf 1204363) (lf 134705744773128) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 936823495189987336) (lf 102815948431523) (lf 102815948431523)) (lf 1531270608053633044) (lf 3391859)) (node (node (lf 7526974222789667537028) (lf 1130511268944838682) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010591510958326464662) (lf 7010456384819777716246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1099005867797004484) (lf 1116992772475125814)) (node (node (lf 14295474325) (lf 1130507971483648042) (lf 14295474325) (lf 14295474325)) (node (lf 1459212463588810756) (lf 882806693175001126) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 7986798647) (lf 981884785868357686)) (node (node (lf 6375612447) (lf 1130525566220091472) (lf 6375612447) (lf 6375612447)) (lf 120410282221763) (lf 3440925) (lf 8265123232001670463546))) (node (node (node (lf 4630683653) (lf 1130512367516958732) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 828747003226963980) (lf 3288719403) (lf 3288719403)) (lf 66526963769429) (lf 3539327)) (node (node (lf 1433739) (lf 134703328296992) (lf 1433739) (lf 1433739)) (node (lf 9224227824150620029082) (lf 765696601867157530) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9076870068535266394310) (lf 1671179)) (node (node (lf 12282224791) (lf 1130514568956166192) (lf 12282224791) (lf 12282224791)) (node (lf 8412634141899923931268) (lf 1044949473899970598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2105595) (lf 125359359361120)) (node (node (lf 10625756950164884652048) (lf 6124949611188743929864) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436465223) (lf 3408183) (lf 136354744336504))) (node (node (node (lf 581639) (lf 138001058529300) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 1044943974596919308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510338139) (lf 116559776407636)) (node (node (lf 5435957257) (lf 134702523777060) (lf 5435957257) (lf 5435957257)) (node (lf 12819325087) (lf 127553684307994) (lf 12819325087) (lf 12819325087)) (lf 131407076245678) (lf 125355869569052)) (node (node (lf 85231410240267290920763402) (lf 138003608961118) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486430125394151096454) (lf 127556503666756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3260675) (lf 1008922871206674484)) (node (node (lf 8338730055520019054755) (lf 747672307484590088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 3227975) (lf 15436906598)))) (node (node (node (node (lf 548883) (lf 138001058430984) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 1044931879700398088) (lf 2617548809) (lf 2617548809)) (lf 14698586323) (lf 3391835)) (node (node (lf 9887580933094851559428) (lf 1130517865746268182) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34638307680279) (lf 101165002588180) (lf 34638307680279) (lf 34638307680279)) (lf 6913024067) (lf 900819990360948790)) (node (node (lf 14161240211) (lf 1130511269750145062) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1044942876695887908) (lf 13356277955) (lf 13356277955)) (lf 1859763) (lf 8265123215508996046876)) (node (node (lf 1279038238836817932) (lf 1130517868967493702) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035269) (lf 130857454616650) (lf 128107132035269) (lf 128107132035269)) (lf 3326223) (lf 116560447045686))) (node (node (node (lf 1597587) (lf 1130484879725854732) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 130857454075912) (lf 837764100167843978) (lf 837764100167843978)) (lf 134154714497172) (lf 3424633)) (node (node (lf 385041) (lf 1130525562596212762) (lf 385041) (lf 385041)) (node (lf 9076653869361651826838) (lf 828753600967917590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 981886982677020730)) (node (node (lf 1237015) (lf 1130517867088445482) (lf 1237015) (lf 1237015)) (node (lf 125908377182403) (lf 101166210547750) (lf 125908377182403) (lf 125908377182403)) (lf 16577781943) (lf 13423181896)) (node (node (lf 4228112407) (lf 138004682899536) (lf 4228112407) (lf 4228112407)) (lf 981896882577490058) (lf 3277089) (lf 15302344762))) (node (node (node (lf 11074084997) (lf 134705744805900) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 738667307118886924) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 819740903416971292)) (node (node (lf 1695879) (lf 138002668584992) (lf 1695879) (lf 1695879)) (node (lf 1548475) (lf 127553683849242) (lf 1548475) (lf 1548475)) (lf 136904835916005) (lf 14227767307)) (node (node (lf 12416360585) (lf 1130525564072607792) (lf 12416360585) (lf 12416360585)) (node (lf 1630279) (lf 101166478983210) (lf 1630279) (lf 1630279)) (lf 2007229) (lf 136354744074360)) (node (node (lf 1335331) (lf 6051207670890045292552) (lf 1335331) (lf 1335331)) (lf 6375989319) (lf 3391803) (lf 119860995244116))) (node (node (node (lf 1630343) (lf 138004279754772) (lf 1630343) (lf 1630343)) (node (lf 97318457409680) (lf 675621310113693716) (lf 97318457409680) (lf 97318457409680)) (lf 15101321375) (lf 136350985707640)) (node (node (lf 9731940489) (lf 1103489671851704356) (lf 9731940489) (lf 9731940489)) (node (lf 12819341489) (lf 130853024088096) (lf 12819341489) (lf 12819341489)) (lf 811059) (lf 1116978477548339228)) (node (node (lf 102814874558611) (lf 1130511271360757822) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 127557308973136) (lf 40136939708425) (lf 40136939708425)) (lf 3547567) (lf 14630469684)) (node (node (lf 125905692565667) (lf 828752500516749320) (lf 125905692565667) (lf 125905692565667)) (lf 123709085573321) (lf 3490121) (lf 1130480481410842632)))) (node (node (node (node (lf 1138821) (lf 1103490769484300296) (lf 1138821) (lf 1138821)) (node (lf 162730942431240) (lf 7305793433487435923464) (lf 162730942431240) (lf 162730942431240)) (lf 1728707) (lf 3408225)) (node (node (lf 95118293082253) (lf 138004279771158) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512780695877238806) (lf 1044942875622146068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369789603) (lf 981884783653765174)) (node (node (lf 46732801122323) (lf 1130514568285077542) (lf 46732801122323) (lf 46732801122323)) (node (lf 13624729795) (lf 936838888352776228) (lf 13624729795) (lf 13624729795)) (lf 2007269) (lf 123155772080156)) (node (node (lf 103364630364308) (lf 138004280164422) (lf 103364630364308) (lf 103364630364308)) (lf 936859236700815496) (lf 3162391) (lf 15302311990))) (node (node (node (lf 872488965) (lf 1103472078054785036) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 828743704692031500) (lf 95119232770189) (lf 95119232770189)) (lf 14966907031) (lf 3539321)) (node (node (lf 647215) (lf 137999715434528) (lf 647215) (lf 647215)) (node (lf 2039993) (lf 1044942875756363798) (lf 2039993) (lf 2039993)) (lf 131407277777063) (lf 12483387450)) (node (node (lf 10256632915856606773254) (lf 138004682588202) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111478853765) (lf 7305793449980110340134) (lf 117111478853765) (lf 117111478853765)) (lf 25233924214) (lf 981901278542774356)) (node (node (lf 12819095707) (lf 134705745477726) (lf 12819095707) (lf 12819095707)) (lf 112713566560397) (lf 3195179) (lf 116561655005256))) (node (node (node (lf 13221601413) (lf 1130485979774369812) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 127552744325132) (lf 12819243183) (lf 12819243183)) (lf 1558295504352788506) (lf 1008892087766876188)) (node (node (lf 7600842271574581133446) (lf 138003608223776) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1548445) (lf 1044926383350136858) (lf 1548445) (lf 1548445)) (lf 128108541542600) (lf 15033491552)) (node (node (lf 101165137297544) (lf 138004682637360) (lf 101165137297544) (lf 101165137297544)) (node (lf 12027736546106405347334) (lf 7305793455477668479024) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 210014640521278) (lf 12214255668)) (node (node (lf 11476967587) (lf 693629111553441800) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 3350935) (lf 1117018066141511764))) (node (node (node (lf 13490069641) (lf 1103472078725873686) (lf 13490069641) (lf 13490069641)) (node (lf 3959873587) (lf 828747003763834900) (lf 3959873587) (lf 3959873587)) (lf 53332690018385) (lf 102263909990452)) (node (node (lf 14026940553) (lf 1103496268921569316) (lf 14026940553) (lf 14026940553)) (node (lf 12685090993) (lf 127556100014112) (lf 12685090993) (lf 12685090993)) (lf 2056437) (lf 100066027552796)) (node (node (lf 120409073868947) (lf 138001460691006) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933703852101) (lf 15973810360) (lf 48933703852101) (lf 48933703852101)) (lf 3227913) (lf 1867828)) (node (node (lf 125355399856260) (lf 6272640657369000624136) (lf 125355399856260) (lf 125355399856260)) (lf 123709085524113) (lf 3244369) (lf 1103466580228128776)))) (node (node (node (node (lf 1138823) (lf 1103496267042521096) (lf 1138823) (lf 1138823)) (node (lf 1342104577880973322) (lf 7674737322161552801800) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 1744981) (lf 3359079)) (node (node (lf 112710479093893) (lf 1130496975293464602) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 130857454174228) (lf 105015777091735) (lf 105015777091735)) (lf 128108474425541) (lf 1035927979182309430)) (node (node (lf 10537312403) (lf 1130525563401519142) (lf 10537312403) (lf 10537312403)) (node (lf 8338874188302428700867) (lf 7305703377987562766374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121147495) (lf 126454307012636)) (node (node (lf 1302559) (lf 1130525565817438282) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 3162395) (lf 109963645616186))) (node (node (node (lf 1409392645) (lf 1103478675124649996) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123788) (lf 1044917586317459468) (lf 846773498580123788) (lf 846773498580123788)) (lf 135254024700054) (lf 3359103)) (node (node (lf 1302673) (lf 138000520839200) (lf 1302673) (lf 1302673)) (node (lf 1414162721943142426) (lf 127553415872534) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407143526567) (lf 1035937874518523976)) (node (node (lf 1302679) (lf 1130511270421233712) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 891803991590617126) (lf 125907840311429) (lf 125907840311429)) (lf 1153058410315284664) (lf 1117009267364134996)) (node (node (lf 14966841503) (lf 16846274792) (lf 14966841503) (lf 14966841503)) (lf 112713499443340) (lf 3424565) (lf 14228750420))) (node (node (node (lf 1105927) (lf 1130494775867523092) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1044931879968833548) (lf 16040452267) (lf 16040452267)) (lf 1126021967331868826) (lf 11543863348)) (node (node (lf 3288473613) (lf 1130494776941264932) (lf 3288473613) (lf 3288473613)) (node (lf 4228309039) (lf 891813891624452122) (lf 4228309039) (lf 4228309039)) (lf 16040902830) (lf 1117019160754192486)) (node (node (lf 50029725442067) (lf 138002266783818) (lf 50029725442067) (lf 50029725442067)) (node (lf 15503794375) (lf 127555160703024) (lf 15503794375) (lf 15503794375)) (lf 3187075) (lf 13422362676)) (node (node (lf 12013854883) (lf 7010456377123196321800) (lf 12013854883) (lf 12013854883)) (lf 14966972615) (lf 3227973) (lf 15302606938))) (node (node (node (lf 221195) (lf 1130496975025029142) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 101165002129428) (lf 12550824099) (lf 12550824099)) (lf 1585320401457315920) (lf 119856096297012)) (node (node (lf 1812111379) (lf 138004682539044) (lf 1812111379) (lf 1812111379)) (node (lf 140750240579768) (lf 15973810208) (lf 140750240579768) (lf 140750240579768)) (lf 2056439) (lf 1026922980091314204)) (node (node (lf 8043618171440365453450) (lf 1103490773510832196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101460473106039095364) (lf 936856480538820676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3195149) (lf 8043618185729653817398)) (node (node (lf 30239724199971) (lf 747672310840082440) (lf 30239724199971) (lf 30239724199971)) (lf 1008921229322190992) (lf 3424597) (lf 1103472077786349576))))))
set_option maxRecDepth 524288 in
private def p23126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf265ac26519670f5c27145938b2618ec2ba4bb5976a1fe2658c3e309c532be64f82690abd32b61eb80d69957091c1248900994332841754ca9898a110a653c54503760a7c1754ca58426237a651c26509c530a60828c3a906702fc0628c28905f328c652882f030a20ca652c18b030e2162651c85b1136062441a4c9f856a09942a28c1f193d328606984e2993f0acc175463f8c7e21cc0d08874993b150c4968be11255326e01b8090993304c443f4c97841a08444004c958b5a15de31485769927018c0994c9180c6318a647c6410b99323606982ea991703a407287fc99130a14643cbf70a6d18fe0d181a9113515c631d857e8aaf15c431f8556990b01540524c838c7616da640c1a1030e31fe05c80910b0e18e42be4c378a9205240cb458f87a230da2b4c5eb017215a42c745658aca31f62c580b898f718a42f34c7980ca019c4894c37810a150c61b4c77861a0d6263ac02d046131ce4a38be1128507e604381f898e32f844c94c6f809e2f12636c08b07a2035a635cc67017131a6314859898cf1664314858a98c702e42c581378aca166409b4c5f835206b44494c5b80fe020444f4c478c72165a61cc0b9185f30bc2b94c1b84c201b414e82048abf15242a38304856b15242a282b518b602142af8c1b04c230e411e81dd046131160e8808107720ed44c589a300920c2c0094c1b8abe23fc62d8c1b0a1213fc491820f105a25b44df8069009601e41c68c01829a10fa2afcc5b056a08dc11c893712ae0204123855f033e06fc0dd81b71376226445988db184e018c0748c448abf157c0c18c4b1166316c15a823912ae30044918211105a25b40a788db030a21c2600c06d04c207546008204986706a40984c0b84c20ab22afc55f11b5302626881f68abf316c15a823912ae150c61980e918be0354130892300ca311c146896d053e22644da8c0b0262165c2af85a9038e11d423c8c08988f317c130892318c620b40328c5b056a08e44ab80e91866311c0a681c5113216a46058c658abe165c0994c6398b60ad462f8261124608e4630c21112ad317e62d82b5047215242a3854505d60acc1824c5d8c76168262dc2b5187231662a48545047e090c044825d187d306e15a85490a8a02ec060826d183608fc62bc243187f075c1184c1b856a09b44ab8c1b0a92151c0778305187e20b25dfc54317c20edc1da899b131626bc03383c706120dac62989bb07b611cc23a8bbe98ab18e42f14c53878e019c0d68c518172162c2b285e706a1313e2d481c6982315242a38c10989b02e461785a8989715142a18c49810e05f2615cc2b030e02144294c478a92151c2a282eb04ae0c12622c101188702e42c58c418aca16640994c3f853a30f61088922987706dc6034c358b5630b631d8592856b25b41788957185a0ad42a281f511fe08344918c35053a0baa61ac2b504c2095c4918957041a07d447f4c2d8a86142427f81bf037606dc4dd8c2d186930e6178896c986f0ed41d64c0b81f604046054bcd81162f3261ac9a318632f8422141f98a8a150c61841f583ea006c0fc4c33833e15142a181a1034622cc44c8c23810e30c2604c47313750ad615a8c23181130c60858180985f18e42c34c2d9166150c22887449857060c0c2818710e2214c614c0530149309e2a183cf079a30964cd8be11345308e2a280cb019a0baa604c2b518360b6c611826104ae248c4ab8211105a303c03c8ba11811308e15a854518430bac60fc1bf0376307628484409837151460cc0bf01820baa60bc06d04c230560ea8204982701b413081d5040d304607a8304981f141c27b804f00a212aa5cfcb9f0a690ad660182b50ea5303600e803103e52ec60288bb09817301c4594c099812134c3a94c098a8e13fc27b853d0ea5301e2a28543180b021c0c04c0385b62e8628e8ba098030a744b64bff8a1213fc21f42b58a8e13fc27b82b48b97112c1f484028adf1464198842c83c315bc2e541df83be07842894bed85ae2fb22b6c56d0c692ff60a082ac813302641e04bfb8c5615c431f8bf98a3a155a5fbc62d0b7b18f42de42b5856a14fa5fac5250aad171632085c497e714642068127085d2fc62ad8bef8a2a14ac15b853e8bff18c42ff460d8c8218322b5c56b0b920a522d3c5a70b7f18c42df4bed813206625f5c2d70aa12fa612d822a97cf0cec1dd44038a6a11fc31786310c310fe61fc80c308052f9600c802f06892f8e0ec81d717bd2eee18b8bba97c3022c1ec831707610b2e2a282d105952f7e2a282ca97bb02fc061847297b70b542a84bd986e2288a5ebc06f0a5a0d9a5eac5e917a7188c2cd4bd180de0f6425cc367096612e42894bcf8192033c01941db83b2076c2894bcd87b60ec25e5c52b0a792f261f180d6978f1404286843c978b01a41ca8078978701a407a8078978301a41c98078977f0d441f585e30c7217d25dec25909c92eee04583d90751110627f843c88771104281843a9773151c2454bb7890215425dac81d08a220925d5c08b06222eaa5d9c3d300de0e0c187836697530f4c5d44bb180d203dc5d7c39100f12eb603483d307160d9a5d5c3b307a20ea25d4c38b08012e9e16c8550974b142427d855097470fbc1fb80d6974314dc2aa8b9f8c562e76320863e9737143428184cb098e098c1024b998a4214e2209c411082600ca5cbc1fd0429) (ReplayFast.packedGroup 6 0x40403f80e3033e034c05f80610266165c31c857d0b5221a40e3847507f60ee464d884290d302fc0628185030e21a4421805318630ee405349b982ce25ee62085a2926b12bc27348a3926e336447f45cd92f606e40fc80d301a2336c4dc88a3126a1732451c54309fe14240408083186224b22e6c1b903f2173466d80d301a213fc28488a3126d20d61278247127517360dc81b703f2067c06980d100c213fc2848c770b9a02e412788a312f9173641a85cd033e0184679858a98ef034c0688c7699e718a42cc8134937306e406980d109c626ea45bc0d301a20f2c4c989bb10af1314273483590ae06e441a891f137222dc4dd485790ae25ee41a80d301a2138c491485781a6034442b893589c6309a42bc1b710ae25f445b897a90af336c42b8935116e24da42bc8570bce18a42c5819f01a603440308081049e02e463bc0e319ed215e63b828d037207e406980d1019603142a184ff0a12081410580310762215c4d04c77851a03440658061041612bc63b8997133633c625d89be932f131445b8996991712bc10348b781a6034425b84e6906b17340388835116e038c64588be916f20d467a81b9033e034c06880610422083c4728cf10c46166c0cf8061026920d6107883501a6034467988b709c623fa45bccd901a603442718936910b22ec66c88b6906b02fc06880e301b622dc442883499e733d40dc819f01a603440308cf10c46166c2d78cf319ef138c46d4cf3833e031403085430a8a04c40e280fb19e533d60db80d301a2173414884e312f9173606885cc99e7060c0bf488392760a444414cf1849a074c040858d0b6602e410084af09ce33be61389ba987f151412b8cba91cb15144728925011230fa676cced116533660eb8cd899db0aec49b45df8c52177a675c1d7047d33a62eb85ea99cf02142a282350459339612c84e299c7015411b8ce183ae07ca66fc5890171337649282bb1275336e044844099b315140448233045d306e0ea8c1a99af0aec0b3408f80c2036c047807319ab15dc2c04ccd820204c2654c06d0b8d327e040821c990b301c082819c985f094c11844418a8a110260ac11302a52ebe0fc850b09fe054461482aa914732a427345cf8c7a173a448c06101c6068c0e28131111331a42d648598bf61a862eb85848a7b05f415988a28a7302140788239190911060ee825b04610a3e44e8211114105f6147853d05ba152429c817d032e216427b85090dee1d5c08c842f0f1d05f644881b9180e03ec04385430a8a05f40c1853d051e14e4220888905ba1a840fc81a509fe142409885970c7216a40e4847511a711cc1ef843e912307e460e488985ba150c04385470a920b6c18085450e5209ac2e6817d033a028c3c545cd83f21732442c23904dd21ce12a820490b7071462085ac8b8317042dac6250b69215e25d8442888314f414782dd088120be27f850908711ff605c8c2f00e5110629c853d05b615242a382ff113607e441787fd10b613dc2a38509056e1e6c21788d30f1e1084223844911921e542208786905f14e403881528a7314e40fc8cd68a73044c45182b7051e14e43ab879b0f3f09cc35acbaf050d14e614782dd0a790a3e29e82db051e14e443986b50a92151c0a582fe8d6b14e442c85450f3e1ad43d2479f8a9215140cb870102321d6235ac4f70a1210ba307c259196514e614785450d6e150c0fc85390c0205f229cc1f9051e14e40828c070c0303442e6c0d309c6226229ccbf303f20a3c42b85450a8e1e9444282b70f62224422384490842054c3d6879f111211061c8848a851f15143c185250a861eac29e82db0a1204bc1488601056e1ec414786b517e61e9420384410a7218b431e860f0b9a115235ac5450d6e150c2848cd502f90a3e2a385490a7a0b6c14785450d6e1e0c180875905221ad427b8509113a21640cb82550e0208144178119003603c43d287af014e0cec21846018a92151c17f428f8a8a14f416d85490a8e0a3c3d882b705fd0a3e29e85450f060a3c3008baf8b86176431b8cd28883151435a86b70a9213fc2a38509088e11243d6879f0882122c21f846f08da0c041af8ba3177a095449146018226151414387588adb15b430045c784aa305229ec5c7193e333445285430a8a1adc0978cd710d233640c0801902fa1ad42a484f70a8e14244bb842f0f4a10844b7853d0f5a06740a9848b01de2eba29ec4f709fe151c2a28509088e11143d8879f0a7a0e1421f4cd9825e142466a4cd78a1204146038cd58372110264fc5450b8e1d6464f8cd5036e33241754cd58a8a152427b850910b2065c3808119085e1e9264fcc29193e228a2e6c4650881171e66a85c70b9a332613282b48b9b13fc2a28509194e0bac0df843c8b8f171c3ab85c704e60af42e686410c56334c664879a99ab25642e387570b8e09cc15e85cd0c8218ac66982b70f35334e28e853699a331042dc4ccf8c7a183a2e3cccf19a2171a667c2770a4a0a540978ccf17ea190c668c63d0b9e32da667c4ff0a12119421e462f8c6218ba666c8a503f2221a665c2b305fd221644281f9114517f631e85fc999313dc27f85470a7d331e1398286998b09cc15e4cc385e2228a660c4c909960f842714cbf895e137265ec273050932ee0db82ea83f306d40fc4cb9810e150c2a280370072210c4348105032205fa65bc27705ba)) (q (ReplayFast.packedGroup 6 0x215c67b4845857605aa0afcc41108a06fc0af85430a8a21e44be888385761eaa43ccc410ba6218666d8936908b174c4228c4101a2034c00182b509ed211662085d3000621e40af85cd19b6316c0cf806101720ad42c4863b0b6e168462d819f126e21144be421f91261144446415f8006174c0cf80d301a221840df81bd02be16e410f885712fa0aec44c80611105087e0de81bf000617342e98cdb18b6067c030888b043e04044bd45b999b624ac42b893689ef13dc127897110ae25f227bccdb124e24ac42b88c8843f222c49589710202335a0afc4f71882236c2e98cdb000624dc4bb85cd18b602fc0308187016e057c0b08545038230ac42983c5047226bc3d0821f11fe31142dc88a78c52158a27bc861037e174c66d88a709ee1586464897c89ef218445385cd0ba6336c62d819f00c202e42c4858b0c7618a42db859911b6057c0b08183037a25dc2e685d319b6316c0cf81870ac220c429c84f6914f000c2e980d301a2265c273487981a603442a184e3184e264c45b89b890c3000c620884d937611440e0c5431849059e2a1897112f22f842288972801b327422889328007000c0df800303763342001c003188225f2001c003188233da001c5cd0ba6336c62d8c71033e018462088c90172161c31c85a90006003467a88ba801b000c2e685d319b6316c638819f00c2310446480b90b1218ec2db85a1057600340b34003800617342e98cdb18b631c40cf80611882232405c85890c7616dc2d081c1108b0aec170c16b001b003410e41c1830621842e685d319b6316c638819f00c2310446480b90b0e18e42b98977125e22ec1b98187107a14e4470803b00e5000e2e685d319b6316c638819f00c2310446480b90b1a188c2ea85890c7616dc0b082e10382000c01d821d11c107062e98cdb0b9a316c62088c918e2067c03080b90b1218ec2db81610b1618a42c686230baa0b840af8599038206f42e685d319b6316c0cf856109ef21fc27b88788ac3018409944f783a208720e0cc4118e217342e98cdb18b6067c03088c9017205840af81830b1218ec2db856105b6034c06580c509ee150c28481c1114e06140c38871020621144268c31085a0cac1d88033039e004c186821d125930c6081812c909b034c05f80c50a860eb4053884908a22132422c5d319b631044648c710b9a316c0cf80d10196016c0298cfb1089229e62088da85c3174c66d88c9033e034406581d505c121862e685d319b6316c638819f00c2310446480b90b0e18e42d488a719ee33f449688bb193633d418685870c72176c4bb85d319b6060c0c2853910c22384029803b186224a41b7832499fb310467b85cd0ba6336c62d8c71033e018446480b90b1218ec2db82bb043a310467b82bb0b9a174c66d8c5b18e2067c03088c90172163431185d501a2032c0e78cdb11920b86170820499f7018405c858d0c4617542c586290bce0dbc184835319f312bc10582e1851a0b8267bc5cd116530c605f80c5186133d60cf81c49937174c66d88bb0b9a227c0cf883d030e0712464c24f126d229e62085d319b6034c0628543075a0ec41d9858f126e31c42e685d319b6316c0cf80d10196018412780b91936229c422803719022322679c46519a30d3c661c4ff0a12110a64dc58b0c52179c183803100c20dbc645835298e331041a785d319b617340cf8061079e0f1c4b788b3126e0ad44dd89af0b1e25f40de88530576236c44c81871105307e1d8892c983b15dc2fb46f9830e1be2110c24f0576004411049b997c2267a4bbc0d301a2138c15a8c6492df266c1e589a292a7161c05c48f98b1e25ca2e9c0d301a2138c2e948ed92a612d44a148e585761e9a300c543079a0f3c4b98be112e1174e30081bb0ba6237e491825112f9174e31386010376174c06880c50a8a248c4be89bb11be24dc11881d7041e23fa46fc5cd116601fc0cf8061184e02e42c4863b0b6e0aec0e9821c914331c44cf488583ae083c47c4833841e2392313c0e311b5180660e85d38ba606f430045d39066228431385cd1136083c108829104a2067c06980d100c222fc44281d305760b842e986290b62080449a88da8c4f20cc46288331142084446182f1117d13ce31e862709e5228645c8833983e20ca434c4e30569217e080813290b7330c450483381c617340cf806110b620cc108885f114a24ec0808ccd1122165c0c181870c7221a4421857300e614e401d88ec90bf20cc42d85cd01a6034442f84e31165217e0cf8251041e034c06880610a92151c66685990c52174c18082e109c60aec451483390b617340cf80d100c222744858101199a25bc44885991076060c0c2862910be174c41989771202093c15d82e090b717340cf80d100c2216c44e890b00fe04044b7883b1372060c0c2885f106625dc480824f0576319429c88df03a2334410e4c658a92151c1804c4181a60344271497799ce08dc4bb49b992de20ec2e6889d033e034406280610a8a220c15d89010462339c0eb8977994a24124b7c5cd113a01fc071819f030e07142d786230b06326a441c10100fe26e242dc5cd01c6067c0308291114a0404441818310b5220e148812f10d225bc01b803b108623b429c8211110525be2e688a50202038c0cf806100e631942b9486986d231044ba886912de0dec4bb4c4186fa25da434c5cd114a) (q (ReplayFast.packedGroup 6 0x93c03f81ab00c202e42c586290bce162431d85b70442267c131894e89cf265c4a3824f00fe06ac03080b90b1618a42f385890c7616dc10c82db001a08844bd897d09ce099c65f8358933f251c127807f0356018405c858b0c52179c2c4863b0b6e0034110897b09cd265e4a3824f00fe06ac03080b90b1618a42f385890c7616dc006822112f6139c12c894f929e0d42273c06112fa0d441ac8375095e139c4da497d87aa0f8c4d7497b80c225ea4a3c00d0a8615144a3808b07b60ec4018897d05b615242a38937132e264e12c830092fb11044dc823104a622da498ccdb061a01841a88375126125ee1b9835090fb0184489843710be21f24b3c5430a8e0f7c23980d701f2122a4a3c00d123e0b6c28584ff0a8a24dc4d180890882248c4a3896f086e0ac444c81010522236c3c181611121251e49b80890882248c16d88df035601fc03080b90b1618a42f38947133610dc4708898928f0c344a3894f86ea26d24a3c06106a124fe49b80890882248c10788a2923f0f8c48f892984c6138a48fc3e311fe25dc300490f8496094448248ff87c63392470c10110830a44648401184a6339a006c0111376003400888410b9a06b403f88ff184e093c03080b90b0e18e42fa857d0a862f844cd88e1110a210a47cc08b0a8623e247fc0db01ce210a47cc3d101f223d647a83b091c30dcc23383ea90f30bac152844290c3242c108893a801b004400685cd856a25f2006c8410116004461381ad00fe01842a1886101aa09141d88307062221e466d8255001a24a449288f9007a03942e688cb8172161c31c857d012521e6430887904a6004445bcc61124521e6008893690c3210400888b710c221e245bc08b0006151406c80e501b6039c2e682310046035c1e8894b19ce212a43cc01105b6237c4208c27035a01fc03080b90b0e18e42be8878910b00dc0494879811601fc00185430a8a24dc118803103ae0ebc47f8bbf0076024c4294841802211444d1421b8422257c17889468023004410d8841132d086e00888411966004410d884184b2098c2d8c94f0422247a10dc21b09c5087e1e28061061a087a2b2c061043f0dcc1a9421b8022267c4d380c907c2264c2d88979043624cc10f888518bd087e2a2800305d60dcc008899f061a0f140308565051a267c1e280e700fe01842f385e90c52188c2c5859b0172093448f82a5199a087a2d8c01107c2264c1b9830d01920f14073807f00c206ac10d8933049e02e42c586290bce15961a9855f895e137a10dc5450882157a008c5b10022098c12c824501aa031c22881ad00fe150c0b18be1075a163c1d983b1060e210426e84af043601841e7856510f1210607280db108121e603085e706a60dbc4878211127d180649285d3842224020b1c26304b2058a2d8c01104c6096412280d5018e11442a1816317c20ec418385b1123608444a545b191f2086e48981658422250a0b1c9470422245a008c4e30022114427f850907c20f744bd8442802332cc4cb8165049e174c22881ad02c601fc030821f133a039c1e480b90b12162c31d86290b6e179c2d8801109ce12bc300898d10ae245c14881d3040100464ce83c9019e00420b2c4510a86059410d808b07ba00941d845d3996601ac0b1821b049e265c22881ad00fe01844ce80e7079202e42c586290bce174c27384af0c02263425a89a08c030f24030837306ad174e03f8451133a039c0d68061079202e42c586290bce162431d85b700d600461f0898d06e6004410e457f801e0d42008c061039e00440e983531916245a10dc45102ca26e44708c9c82cb15144968089088222da0b1c16102ca086c0b185d304ca15fc4bc45d39126000c2a2857f12f20bac146889111ad058e0b0816300fe018443c88cb07ce259c12282650ba6180406d803718fd23d601280d6919721e403f85431196022c1ee83ad07620c1c18883c1011a259c12282650ba623d40b34967932e232e43c8451043605940b080030a8a087c4b9826505d60a3444888ca90f311442a18545057621e4011801f004a03340678231183d086e10d857f12f20994442cca712cd15fe2a282bb12660224220825f0abf08c4442891e843701ac43c821b02ce0994612421b80d621e4228816502c2058c03f80610a860f3c2af8c2b07ce0f5c65a85d312e6036c01b808b07620c1c04885810afe18a431d85630b12004c10d80b89857114403588790a8625ec04583dd075a0ec4183831107820234612824504ca23e42e94c2588a225ec4cbc3dd09c525ee4b98265132d157e2af83d712f6328c493455f80d6000c2a18c2501160f741d689b90762249c1888265194e0f0406b80f10abd3096496897304ba265e653895e90f311442a282bb132e0034044844104be08c40eb887913731514044825f046200c42a183dd076121e643c8916932f0aec1e7807f00c223841f383d712f622ec2e680e3006e320412284e292f70f5c4bbc25f09c5238622880030a861514461808b07ba0eb41d88031060e0c441e0808d11c223e42e6825f046123e603f88f581ce0dcc62948e18a8a091412580d7046203c449248c38a8a24b4044844104be22de118891703ae21e610788f49087214c2c789ae8ba725e44ba884308a223e22e6c933107a24bc228858f1259057e17888c2800731dc2e985cd01a60344001815f1152) (ReplayFast.packedGroup 6 0x336c00684f7108e173227bc5430a8a0f5c4ba8883125d05ae1ac8255000605ac0d5863e82d713dc1ac825505b605ac2f5458d88f61b5227bc16b06b2095403f80610b1a13dc05c858b0c5216643ce892910be26ea2c6c16b06b2336c03f806106e616342b080b90b9a162c31485e70b1218ec2d08359001a01fc0018061133e0d44498800f10891e763ce85cd08ca23923cec16b0b1b265c1ac416b82d60bc42c682b50bab0f844ae458d82d60ad4284816b06b2000c12a854505d60a9427f834f04430f8c221416b82d608840d5895f07be25c2110c79d0b9a0d6466d879d0ac201fc03080b9044205ae3ce816b0acb06ac2e6416b8f3a17341ac8cdb0f3a158403f80610172163431185d50b1618a42f385890c7616844ac825500da00344c182bb02d6003c67c85649307336c49983db1263162c31485e719b624c4496495986e61e741ac807f00c202e42c586290bce2684679898312b1268603f80610172162431d85a10b0e18e42b98373001a326a4c1c25500da0a8410584af06ad1e761ac8cdb001a150c2a283e307c2257c3ce896392e2220c495495f835606b44bc486987ce151c23d848910d11e761ee83e306b2336c03f806112be1e7405c88c5049e22ea4afc3e706b2336c006807f00c2151c244879d017221a423d8979049e24ca434c5430fb91e761ac82550abe0eb62c586290bce162431d85a1043e1594640897286b30d641d683c30d410eb61d683590d43095c43445eb89c617321d6c3ad056a0d621d6c35905e20f5c4b1835907c20bc44ae835907ba095c178855f12be0c3410f800d00fe1a821acc359188a17ac1ac897507ae17321acc5eb0006150c0d58359078633342398ce508ea26842a183c3000611cc006815d0a8a0d3c4b789af01160eb447c8bab07e2094c4c18ced0f39333667783c319c90d661ac8ce5108d32fe07c8bbe86b30d644234c2593360f4c4d74847801a150c2a28883127d0d6606a81ab0bd601fc03083dd07ae0f844ce891b131e0c3412880b90b1618a42f3855f06b117ae42385eb184a31122f9c63b0be5211e42383c3078e0f1467281c0908f17ac1f380030a86151c4238ca7891611ca5dfc08904a6035a479c08b0759230e03083731185211e0d585eb00fe01841ef83e307b6237c05c858b0c52179c4238913177e245a423c84706e625ea423c07f0356018405c85890c7617cc2db83e307be0f6c0068847131a23cc1d0484780fe06ac03080b90b1618a42f385890c761684006893f057615fe2bf816a8bd717ac42388a1194e3112450c54307920f144504ca7908e339446f807f0356018405c8ca706fa26d2653c5890c7616842c386390ae606ac006807f00c2326e49f82bb02d6000403948478bd6211c4b883e10b99211e2f58061001a211c1e1807f0356237c05c82218b1218ec2db807f127e08842c4863b0be60f0c006807f07420702423c1ab078601fc1ee83e1131a244c12880b90b0e162431c863b0afa16dc2f983a1000a088449580110126211a479c07f044224ac1078cd911e517ae03f8061078e0dcc2f58ce511be329c4bc81ad1935329e2f58ce511be0dcc1e3807f00c206ac64dc0b90b1618a42f388c291cb0f9c2a38489001a150c2a289bb11b624fc23d88e491870d44183830d1856268a2f5c5eb0b9a03541e3800d00fe0f744b9830d0d42157c10f46a18bca18ec2f983a08bd70f1c03f8061035617ac46f80b90b1618a42f385870c7215cc1b983c702c701840b145eb87ba06ac1b983c700fe018464580b9049e09444618901061a00441a8883b0bd61a844424c8b80c216242c5863b0c5216842f38351190306ac006807f001e0c340b582bb118531fe001850b09fe151412b82eb05e22ff2629cca30b99058e039800506a10036006816318a624a42e64c5398a600340b185cd18ef138c13288608c7f05742a281a10c7e2314638c2a505d53186078894698a700340b18c4599ca1732615c5430763022c1d8400d82c60034612c3e30b99307e108891a977f0dcc030816490fb02e42c586290bce0dcc0b2c30d06a1058e0b180e301ca22fc0b2887c928f01b412a80d690fb339446d48439096004449744e7926e0044429416582c6039c4be800c82c70034001816307b6139c0b2899f10f91be649481c082cb150c00683db17c2244c37c8ce502c91be61cf81c089cf139c0068163128e0aec12783c70df20f6c16d85490a8e339418046f98116150c00683db07620c440018473075a01fc0ae85490a8a262c5df8843135e0dbc1f888db03321be24d3c37907d5267e045854307620c4401283ad04aa23e406b80f10781260e1ba836f1305215e131885682c700344a384e702c6150c00183c308e611d415d81ab133e24a44d0c85f0b2e18e446d85a90395267e2a283c305b6142c27f887d19ca25bc4cf8923086e0a44158878290fb0b6c6324163869e0f2c1e3896f133a058c65944e789ce251c127807f0356018405c858b0c521664006897b10be24a443e485f80c2217c4cf499784aa138a43ec00d12f6251c127807f0356018405c858b0c52166415d887d11c2267c4cb88ed89ba0844476499784b2265a4cfc99b086e2262470c1ab00fe23824cbc97b05b6000c28584ff0a8a138c4cd806f086e259c158889905221a2a4bdc3df07c6266a4a7c0c301aa09ba273c4e7128e)))) (q (q (ReplayFast.packedGroup 6 0x150c2a280e702be25ec0d983ad19b6232410d81f9030200b407d82070ac20e7c5f08c9d1116020405c88730b160a3409b456187ce33c41f243ad801a057c4bd81b30266237c07383c301aa032400180610a86151410d81f9030200b407d823104420e7c5f08c9d1226222c040829118c508861e180610ac20f0c06a80c900c20884480887f01060a4405c8c671931057e06a80cf019204cc00185430a8a086c0fc8181005a041411888c90ad2081c25783ad07b616841b980e707860354064806102be0884435808100721ff21d6c133075a086a2b4c54501aa03242a18003030200b411880fb03f215a42d0c1af113115a646480e70786018449b8561810202e42c586290b32157e491806111320a4409843ad83f2334210dc00d116504ce00680030a92150c2a282590c1e15a409988a512ea021c625818100420414220800d114a32e403083c307ba0f844b98971061a0eb2099c25909c6183c00684ff0a120f8c1f0821b026605960b288ac843700341f181b307c20f0c06780c90c1e15a412c800300c2150c2a2821b1152020412781f9030202e444580fb0b1618a42cc81310ac20a444894133801a0f8c1f083dd09fe142409988ab02cb07e422141338abe336c00683e303660f0c06780c90c1e15a412c800300c2150c2a2816503f2060401680fb040e12bc10f815f0bd2093c311887f0b3604ca0b2c55f19b600341f181b30786183c2b48259113e093c0b2455f801a0f8c0d983dd07860324307856904b2000c2a185450b42245c11088ab04a202042af45a1801a0f8c0d983c30192096400185430a8a16840c0802d046216c412785d384a224022d8c30d01060dcc307856900c231422d0c00d07c606cc1e1860f0ad2096444e825102c915fe0438c4b0302008408284418882035a2b4c0e301ce233a2b0c00d000601842a18545115207e40c0888b005a03ec098828d10e5157e0fc8181111a03ec420444181e206721d6c3730bc601ca1accc550ae5086e00680030a861514454821b1255088600680030a861514455892d043731d40c041b3835e06cc44981f9115d05962af815f80c2020c2b4821e801b059407180e5117e00340b280e302bd0036006862702c9003600683d719ca05940e0c0e501c622fa006c16501ce036c07280d9001a000c2a18545129625d4425884304b20aec04286ad01ae05ae1f183e1105d05960b582b502d605941e18ca282cb05ac15a816b04ca0594001854505d607041108247043632cc146807f12360a94447810103523242110c1c102ca05ac65a892f0112110460f416b82d6319210dc211038305ac4ab81c105b605940b5894b07ae314a0e0c16b12ae05940b5894b07ae00342a1854512ee33743d5416582d600342a1850b09fe15140b283c3078e0f1445081c10df2328c10d822117c210dc4b9891706b2247a110c3c704410d66158888d05c30aec148877e8437150c639416582ca0ad40b2821b19b6158403f80610b9a06ac05c85890c7616dc2d0815d05c1086e0b28c3d04350b8649b8ced05c1086e0b5895702cb0594001854504360994175835912520a742ea435982d60eb41ac8ca2875b250c1f08ca28437059400685430a8a086c66d892907c2258a10dc165043606ac0d4895f12e210dc443421b82ca086c1ac816b075a23b448543ad80fe01840b2821b049602e42c4863b0b6e16841d682bb05c10eb60b2821b06b2138c12f85d286b30f84110c2111225086e0b5894307c2215c476890482cb086c15a821b0aca086c0b28cdb06b1059610d816500fe018446f82210aca02e2110c58b0c52179c461421b82ca328c0b581651252086c0d58c7684370dcc0b5807f00c2086c41a80b90b1218ec2d085b704420b8415d82111215088603f806102d620d405c858b0c52179c2c4863b0b4208640068cdd0afd086e0b5821b0442243c124890a8443086c0b2807f00c202e42e989b904be24d41d6421b82d624ec49289b9044105960b285650436336c0b282b506b3158403f80610172162431d85a10b6e24dc17082bb0b990b86006807f05c1059610d80d5000615141f1816512be31c462f416587c6086c06a834f000613fc2a2850910f20f740b5807f00c20d6441a80b90b1618a42f3837300c2322c0b2897286b30f7410d8cdb06e60d6210dc16b116e05ac1f1821b035a16c210dc16b0bd6086410d85b999560934482421b8b720f74300821b122d180603f806110f917ae2a280d5019205ac03f86010462075c35085eb049232922f5c0d502d617aa2f1c5730c72178c1a846a181aa0f7403080b90b1618a42f386a109be12bc108821f122d1a8606a85eb906624122dcc3dd02d62184110c37302d601fc030890f04410d660b5807f00c22494493824b0443322c05c416b80060d64036825502d60f0c11085b909c61734613800d0006150c2a289bb0576266c3578966844308841e18255069e0f2c2f588f919ca25ba2f5c99f133908861e183c7078a070442b899f131905ae110816b06b2095466d806d001a000c27b84e30b9a24dc2a185450bd513de61283d707c2263a110c4f70d4213dc1ac800304aa151417582a504420ad231fc0b90be61622110c34f09fe142411044f786b2095427b84e30b9a0d6412a816b09ee138c036800d0006150c2a2893f0bd70aec35780d701f226ba27bc16b06b2) (q (ReplayFast.packedGroup 6 0x21c0bf417d873e05f20e9c08903a513de0278bc289cf03dc63744d7800620921f2c00310410f0e001881c875b000c40c43038006205217dc00310150b860018804851f000c3fc422d800620a2110c26519590876239841508c507e6181854d05f505f600682570a8a308428584ff17fa0bc400640b98c72167a006c5470a920c042a4854705fe05f4036800d03f213fc28482b310e600b405c8c068437021c0dc818083a7151461741c18006203a0bec00d03f2142c27f82b102ba05f205cc1b90879003600680b91166098c26f84b7116106ce12a84b709bd02e62a3854901720c020cfc149087d05ae0ea81f682bf06f421f40b9801a02e40b280f504aa336c036854909fe151c284826f05fe057c120804b00f20acc0a6820b02cf0d7c21f40b98172003412a8cb0817302e44b9897908a217344bc88c50c1e21a44ba40b9801a02e40b389a2817300340b5816501ea095466d85490a8e0bfc0af80b9033e0904137419f81ea0954036850709fe012c03c82b3072a0e2c263820a817326ec05c893682d700340b3c82f07c2215a0afc06d0566171a09bc069009e01e2099c0890a92151462b822c8023000c64b8804801b31940068011188222ca008c011033e1732008c545001a034406280110462067c0b58165026626fa008c00d0a1613fc0af82b1033e05ac05f80cb02ca00441c581370a1613fc1588549033224dc15d85451246236c42988990522061c378401182ca02fc0658167009600444df40b988a202e20cfcc410019059e2a48545077a06640d982bb02ce070414888b9033e20ea0e0c54510ea067c41841b39176240441e887f030e0a44379419f830e1bea0b5c00d01a633942e6816b001a034c67280bf019613fc28384cd00060704416416b801a034c67288df033e057c4b7807f124622644d788db052204040758c9082bf00340698ce50a92151c0b2814d05fd00360b588b302d617340b5800d02c904ce07a8023003600461c68078801b0034044854504a608c40118011003603d406b835d00f100460d5807f02d6237c2a2800d0112094c1188023002225bc09981b30302057c48b888d133a212407088e082bf02241298545046231e40e7821900fe22644d784e71146266c080815e836701fc0d584ff0a12110c099c16b12de31e42a2800d0112094c1188023002233644178181026605344b6418181f20f5406b416b801a05ac12984e282bf0c3402080e10126004c45385808267000c402882110021fbc128804101c2232a006c00d0266159445941338266229447f81b2826723fc4af400d801a04cc459815f0b9a142c27f82b10302248c148889883030aec0b3c5450f05057e0998936826f012c03c41338a7a183c00685430a8e04dc099806f069e0f84653860f04b2150c0af80f501ae02141de818102ce1b0a0c0c54505761ada0afc50b09fe0ac400185430a8a20143fa8811176a0b8209bc2590a1613fc1588003100e249c480887f00d203d4148813307c21a8c06b413389fe142447f8442801b04cc0af88b3001a06040b285cd11660aec21b834f0a86151446d884d01720e2c61b81370dfa061c42940b99376151c05c418182ca17344d184ff0a0e133407a806b0a86151c0c084730382122a0c0c4ff0a0e133407a8547137611444df81810173122411089ae801b057c62d806b0266059410d843707aa00342e689af057631e41e1892311b6074c07580b90b1218ec2db821c8437086c1a783d31346151c24489bb08a213dc2e682218a86151415d87a708f6236a10dc0c30a0e13fc26683e5038326fc0c0c39509ae303c03c4165800620b20afc16b19c904ce0998936826f012c07a806b00f104ce307892f04b2000c40380f5113e24b403585430a8e22ec0b588ff01ae122449984510b190036006824f049a242a006c5d3124d000e099813702ca04cc15a81330006151413282eb051a32c42a18545010e000c0c080fb1896060c0fc800d02be22440d888d682bf21d40d38892801b04cc00681378006151413082eb054a0a742a28137000604cc1758071175d04de10d84e309fe14241f18136801b04cc28584ff02be00340fc81c1187e0bc4156400d81c6003444d415f8266000c2a1850b09fe1514110824505d60a34147808703f2312c0c082ad030600b407d82f1046216e40af428f8266003444e824910b5088609982b504420f0c6518132844304cc0b28cc90a8615140438003030203ec0168c4b030607e4099806105d608c4146815f010202e42c3858b0c7218a42d48599038a04c443a416582ca31fc099420187ba24a2099c13318c90596006828e826f0f842214133826617340998003026e080412a816504350806110813311be04dc00185430a8a086c04381f9189606040b28183004200bc07d810504a6018444c8871126e248c4cd81af052200e40e9855f136a165c2cd86390c4616442d9811d04021084257898b06ce0e144df4221869e04cc27f8509043607e421f41658a92150c2a2857e826f04dc0678133043607e42a185450192000c0c0802d01f6312c0c18873051a226444888da82bf21fc44888ba826f04dc4be84f709fe0d3c09b80d5001a000c284815f11f205920afc00d036604cc46f80d50192000c2a18545043607e40c0802d01f608c43138220826f0f0c06a80cf019204cc006800300c2) (ReplayFast.packedGroup 6 0x1abc355812f0c9a1574245848708ca193c290827705ba2fe42b5c56b0c89194e4578aca8c9f193c34a81610ca6112434783f10d2519362f188490d5e1aac326864f0d360584329464d9092193409782dd1191194e04280870d6229ea326c52104ee195c329864d080e111c5cc862d0b7a17f42798cbd084612340f4832109561962464c52104ee058415e856b0ba11ac6566818b1495178e06280c705d6178a33fc027002e04b22f1c113117e1aac09786b10d2e178c33f46b191921aac357864f02c21abc46280270292052c355801700520a0c096840d0d6123260a586af0d5604bc4648161010e0b7456e48bb88020ef2358c08b001a032401580870d6222ec4ee836906ea2b8c25c8ade9193044c2f1864c918b009c00b85190259230e2338454917f022c043841508c5178e16e85e2917702140438ac9148e277406e85d5806e01cc66a85d491730b5c0cc45e38a4209dc14385e305291ae616b82fe8d371a54223869a8d6302240438ae1169e0aec5b146af85ae021404381988d571aac3288085010e066435582d70ca106560428087032914fe295853e8d571aac35c80c9018e031404580870a8e157410e84e30d621184357846716e91ae634586ab116e1ae4290812f11720b6c29b862b0b8a0a54138867691731aac17f82d50cc522de29588838ab614fa355c6ab056e1ae2355c68b0a4219dc138814b029a031c00b8029010e081445b88b9116204640c486ab13ae2b14219820f1586220c56748b98cee021400b80291466270c5288119041e1aac5278a57110610ca45bc677116e061445848b78cee021400b8029010e22c408c818b0d56290c4e08433041e29044418a4c9163321c14348af94f2062c52448ad830a061c51c48a994c2061c57948a784b6077410348a584aa228a054c0570151228e0ea82068eff0c3c3bf48a181060f342db489d81be03a44e1489b836e0b040bc4899880e1152449c06b11250d6618683cb06ea0d641a8489380de10ea448c4510741223e1e288848c3b011c30e488d8112097406b488b84c20812443c4750899164e1bd842100e6164c08e488580c6310a441c4a503ed21fe02e803290fb1264297851290f303540618207003601e243ac1a318d604d2439c0f1015121c61718279058921ae051819c90d30c140c0848a90c304140bc434d881e10b21a1c343003a0d3242fc55b0aa1216e02b83b706220d1242bc2b70a7d214e207842e909b103c218484b8a620aaa424c40d085d211e19d84aa8b7f17442df8cc6908b14c40a082aa908714c40a0843c908305cc22f4611892e00ca2ffc4070c2217fc21246198a2e154230bc6170c3217f4317842509d614d241ec497092a00ca41dc173106b105422f483385a21542418c127085d20be08c818e857f09cc15f482d84ba0b0465d4829803207ca412cbed05ae035c04281988d5b1ab40e2482180ae029a40ec8f307620c441e0481980b207da40ac5710bc920460c58090901f145c0fb480b807a0dbc1a9835986b201ca403c80516b60dec5ab480586de0dd45ac48018096029a3fec471082a11723fcc1b5021605e23fac0c30182138a3f7c0f50f5701445e047a781c2010c04944c3897a130c289479d893a144a18dc31b0632144a3c1c40d08591dfe1c283668dfb0f242db46fb85ee154237cc07319aa0242173c2e701ad060612b81bf03011bce0df86a08adf10342b746d588fa0faa110c30906a106ee0dd806b04411b0e0e386ad81221a8e2b885aa8d4309945e446418b2a160231ec0f7178918ee2b98c470c1118e601881f68c6316a40e2462988fa071a313cbd3002518961e983fa847708ec2a8462380620d1a310c8891925187e2db8c4e8c3b108408e461b97c607ca30ac3e1061e0d9a305c30906a518260d48101192518061878385069117ee2fa83ea8be312941a445ef85e615422f6c1a10b06161c0e245eb81e60ee405445e7861e0d2218ac3150626144a2f1c5c50b750abe29882b0854f0a9c28282ae8bc301f446544b980de12e22eec31717a1176607389a68baf0944470408f80fa023a2eac07d1109174e02c81f28b930df45ec407380c201ca049c07d012505a603f816886ab019c1aa435380ce0d4a1a8c06706a10d5e0338356826b018c09a413180c604c21d0c0830741024603e8090812b01f404a45c78a2a2f2a2e1c6310b91169631e85a48ac718a42b145b98c5218222cac6290b2916de31c89528b6718e42f845b18bb2170a2d7c61d0c35168630e85ee8b3f1894310459b8c4a17b22ccc6410c3d165e2eb85fa8b1b175c2f0458b8c4618522c4c6230c15161e31185ae8acf18ec2ee40138ace004a2b1c563002515fe0808063186515a603688728acb02245f4456180ba2f022afc0f717510ea604583a88157021405540a9810a02a2254c5170951081603682048757022c1d543af81160eba104c06d0411081e0368206841701b41054231811208c2114c089045108ae044822a845f022411742c78a8a0b1a217c519085d117e2a1845e88c3150c23044638a86118a22ec54308b90d9e0378366814f021405340a5810a0292253c517094d12b628b84ac8957145c25544338a3210ca216c519085910c628c843080f301a403c45418a2a150229fc5150a7d0b362a282cc8593151416442c58a8a0b120bdc08702f505e6043817882ff))) (q (ReplayFast.packedGroup 6 0x17c01182290c921b2c36c887113e2273c4f289f3034620941e58c4c90e301b403580690082024c2c18587041a279c4e888258346072a36cc06d00d2092412389f68d9701a403689c5041a271a34ccc8711b5009601280150a32145c1a44681819e01b40348025185605f60be83c28be31a0434c86ab104a1b641b480cf017a01a436584490be221c450d836b123521c635588250db21b2c2248321125214ea2f8c6ab104a1b6436584490d320da406780bd06e621c448580cf017a01b42f8840112262d12438c36f06e60da406780bd08022dfa34cc6ab104a1b641b480cf017a01bc03486990d021b2c2248a2116f60de448b46998d56199434c868107ce209436c806f00d2008c3658449125e235a34cc665019e02f41b4840112591a0635588250db221c4340853119a61a6431685bd11b524b6037806d00d2008c59e892d143d24be510892d92561ff4107892c91af01bc0368b3f11ae2cf2496cb1306fa2c42495cb8706fa2e22494c62d0bfa10a2493c5e918f62f4c63e800919251aae23a86aa9237100451346ab8d560da406780bd0802246a492c4930951248e2868501087d16862d0863492370fa441280cf019a01a4513891b09ca28aa48fc4db09b2243e24984aa8da7116423946ab8da60dd41b7890f0d560fa41b480cf017a01b40118401168a2dfc3fe8913841e2c5a3fec4a510311b4e41289130896111436988710d12146c29886a511b61ff42dd491387d20da4489491b88961114369852d10e1244e06780bd00de245a487c3e9121e244a48bc4011709244e1b480cf017a01bc2008b86921f0dd41f48369019e02f4485c40117211aae1f48369019e02f4355840115351aae1f48369019e02f403786ab08022a62355c3e906d20dbc3558a951216209426d490b80da2a1c252820f150517c601280150be119060c58640920b14742a9490181460f0247fc33b09b523e631685bd050919060488641023923b601e8073064a159c2ba48e583fa1a32470c57318aa0d4240ac8150121202e184880a91bf01bc036806913fa2c0c1098b1e91af01bc036806906e20df44fe48c580de01ac21f486b819e032c037806b10d5220e295887180de01ac206843e90d710fc20a8472904b224c06780cb00de01ac239852b082a10fa3fecb9d0aa51b7e16c886a8d6f03f444246b18422083c58346ab819e02f4200468f8a9e1a3a0b1c5790bd20dcc0b146a785a20b1a34fc30906da0d42345c3e106cd1a0e578821115d919fe1db8311075119de0ef82048ce70b4c2a843a5874a1ff2335c0ef00f1064e0c988608907120c4498ba28cd30b640cc819d020a3012333c2cf10e11996035806902a5198e2a282cf0aa11986206865f8a62144a32ec55d17b513b6298843c89d713ac27686aa8c9f124c327465988ce114a32bc2d9014608fa32ac329067200ca2dac9fb164e0dbc59444e1842a1384441852b09c3031c35b827705aa085406480850112138411f824104d207a40638029040a16d436f86a703fa2cd22dac69f0a6e18b431985bd0b6a32f43398b970d05171e2ad85c68c6f124c1af84ca84ef198c13b86370cdd193e26884a68c97022c04384608c6f085445b45d187e2122a2d8c161196d09de10a82770cce1abc3258085004e005c043865f025a046453f8a77030e28da13bc215018e021401480870d3619a410285b10cc209dc29085e3010e05845528ad5052217422d8c64b05ae235a15dc6210395085645685e3056e1b8c10a864f0cc209dc06380170052021c10286550d5e192c2d882ed03e6197c15d8113029e19fc143869b0b7619a46478161057a197432c8ad3042627622d8c2770b6219ac2ae808b010a00ac00b85510cca146428b83bf077a0fc41a445b18a42032405d808b010a11d433283bf077a0cc433384470b610cc619884008b63197c08c82870b6218dc29a4655818e00a4102864f0cc20324062801f010e0be417882f70caa192c41286648cab060c15d88c50aa1193e32782d5010a005c044802903ee0902327c67705f20b5430c42bb8caa193c15d86568cef0b54328c085011208fa10ac6630cee178c15b86e30d161abc32882d50a42031c04280890052021c10285370c6616d446f81e9047e09a417882150c9e195c14886b1030a062451e48df85aa1a4a33bc2b70dc61a2c08988cf0c5a16f433b88db84e20a1a46bc1270335233e290853682cf14b40b348cb84e23222464c2dd1741195e04280870cae193a2e8c5d105791a7e290851f0d3d22be31685bd197917462e8862f0a6d19560448655115e061c0c48a7c915f19540428089146a061452948ad818e031404582eb001922a620384248d37022c043869a8d6329b4518818714dd1aae21282870c0716c4301469b881e118a34bc0170d2b00a40f94693810a0224120465d95a20a445514659852227341078aa28caf19641488a6d1542062c51d45e3818e031435785e30cae0bac34988b70cba021404388a915b91a4e15b865d0296193a32cc085010e2b14539818b1485195e2f186ab0cb2156c32b46598d56178c32c468f901e090232ccbef0caf0b743534655810a02240438a45158e062c53a46538926144a326c017005207da2f1c0c5117e1abc35580c70bc6193432a82eb117e1a5c16e864f810a193c4568a8103122952327c085010e194a326c5e31092) (q (ReplayFast.packedGroup 6 0x1d6e3ad87610eea11143b5475b8ece25cc225875a8ecf1d7422487669177021404580bb019222ea00fc087003e28e20f2c1e5147528f614082c49443145c2a08a21179e01b403780cd09c6133251dca3b1469168623985a0947703341154a39858e0b240448280946f021c04482c8946b0b4c140803302de2822140c27f050200ca519c49703cd274e4e983be84a7094c115411d823a30d40e34a3186220eaa2a0c5170a8a09fc24b8512899f133c2a049578a62255a515c45502ba0b1a339c5170ce5115e0ae8456944f044c0cb4a218a8a00cc13f8936943f0cec2164a1b86220eba506c33b0f05282e02980a494132f7c163825d0455281e207805d00b210c20ffc06503fd19ce2a286728ad3006c2b445998b3218aa308c4ad09520cfc30846538a62194a47cc8f9173127f6296835f087127e628f853681570154055428584e20a124afc2d312bd27de167827905c60b1a4fac44713e7046421249f1804a1a324f4c055014d279e223842589d610924f2c0f3014d25d64ba842693b7151413c887c93b30c5c1ec83aa91f309c447c49d7892614b428948338a8a20ca4e0c0c1018627024e9c3b107a20f0242fc2d510bd1b0601286c0923f247c25649d181a2034c4e049cf81ee01e215fc15d057d0a26138828893930ccc48049c7882e00ca4e2c52d0999270e1ee825f138107960f281d7095127061188031076126fe4d7862f8c5e19124ddc419006526e622384490f7126d6199864e936306d4085817a884b14d431685bd0bfa10924d7c5230aa519662038658934f00cc14089a38832144a4d0c145083204424cfc7e508ce1f824cec01d03ed265e27a8550932309b4121485f8a2a217a4c7cbfb0a692636066803293170ccc2554983867e26060f884aa92ff0cfc1e0487580c621d233cc0250cf11c1e22284470e0d25f622284470f7925ee0ee825b046125e61c484cd09a92356082812c91a3234423b847d11a91096212897589e20a1a221c7f908852346468847b136125ce22284470ec125c606e86c28db3037436c416381ce058a4b7c415108525b607181c68d43021435049678082024a330c5190cc1258e0708090926700dc04748b3878a24ca369c1b90da522ae0dc8912900b00fc402489f80fe020c4558081113e26e4459417f8a8615140bf802f1892034c1d881b7001914fe2ac853e8cd7012c33548ad8a8a22b24afc17308be14445ef495d87c6097c06b495983aa08124abc279055118be3178cd2841709541054953805a00640fb494b83aa08224a1c511055924fe1848354925706fc23945c980b204b2263c52f0926131a02fc05f14521724516405f80be24aa350c06901de1a8249dc04b072a19aa400c0ef100121860dc8860926f144c18a8935893600ca48dc51d123524ce18583a092630bac1678bde8d1712d4345456583ba1592497c29f10591b4e1ed86d289bf14b426344dd89ba035426f492d880e108a494c4050845246e5cf85528db300fc36c491782262122489c45902f5235e0d188d68577068c15d46ad81ba1ab2485c5170cb9237e03e808314b5235e07488848ac70b6c05e41ff807e01f407e81a3100a03742c0857d18d2158c2db81ff026122760d1888381fa324a438c1b11925201e1d98bab0ffb214c1a240258ffa0092402c18b01ba02423fec06900d630522d1c5950b451b660c586c28d9700fc06e86408c93143421845f185f21bea2d0c06f00d6143428084428adb16841bf436f8ada108a012c02508ca224a0c9cbf7050d017e1ba8373172100962f8805f032619241b4836f06ea00942ae800300d601a42a882f702b1192602f819306ea0dbc036864916720844402464980be064c1ba806d0c921aae5a5821116bd1926332805f03260dd403680230c922c843fe820f16151926332805f03260dd403680230c921ff41098b048c93084402f4025804a26020c9c06f03262e2402f806f032617c44c8806d167e2da42ae80030c920844365464980de064c332805f00da2cfc01187fd041e2c4a0c9c06b00d2056402f837b0be219942ae800300de19245be8995056615440c986ab05da2de2355c06b00de2ae40368b4105221a420c9c06f00da2d0410781931629192602f837b0be21574001806f0c9225fc35586cb8df6201a355c06f00da084459b464986d217c4332805f0aba008c01287fd0c9209a410888de8c93000c2a8806f00da0bdc58f820f1611174e2ae848680bf17c402f84818aba122a05ecbfb19a5017e035806902b20da406780bd07fa17c4332889300be120403780691046205c1b688128903174c24086810c92154403489f500da27fc17b820d141919262e984810d0201bc034864913e22edc35582f714111aae036806f00d208344fe464986d201a41b68a1d0aa2247c16b8021002a220c09645d38d02008400a80230ba6203c5db82d90baf1e0c09641938042005401185d310320b6419d812c80bf1aac33285f111260ecc1dc8369004a064c24086810cc6175c324805e8d0301bc0358bfe8c93008c32e85d28baf01a43248bb705ee283a0c9c369004a0ee41d985f10cca224c24086ab019601bc036806b00d2008c3fe866300be19245db82ed05ee064c5038a0913f227a44e98a0b1392276c1e580dd0bad1926034868105f5017e134805f04530b54121405f80d22274066806f00d6) (ReplayFast.packedGroup 6 0x198c430828f0aa211d420f89e113be06940e585ad0b721132518c30d07960d4a4efc9df05da27724fcc03700e526be05f80d307f923961e88a30912700644494179837205e2449c02f068d1b762ae8bb1091516362c685848daf013c25381f68c5303dc1ca84010cd60fe41e883be84b703ac31441dd83ba096c10246d581f20e2c03c46cd86e21b52359c31112ad189e14b86b300c6189a362c2cf08be118c1ed831105ce28e235fc18b030e2a3c4308ae08d7b05040ac46bb827610fa18ec50d08be118c18e89568d670a4c14b81af19251aa61ed83a88d4b1444282843c8d3f11a40b48c5d0c2515b62b685348d3b106421f468980ba29fa2b5c5250ad62fd2009c30b0092004a33ec19102f519ee25d877e8ceb00e407f818501c605a45638072836306c44414671879e1a7a332c3cb061a0d42323c0ff034205a230bc37b0df1164e23c81a712d9146e08588aa89e3029c00e83aa858f00e42c941e186120db40c9c421064501be0d2806e819f05cc28882c68197046446d406f81c6071464a807280db01b4037852b0d8215bc364406f80da14b4012806f0d7e15bc362406f8a0601b4037842d004a032c35d802506761af2065c5310ade2124089869104e2064c4fc406f8cf215bc33d406d8a6214ac36b80cf0196224c232847300da19c4344867d088e14140358069004200544c782db05ba054c0f0867480db033c065889308e6119429685310a0a1b5c035806900420054036806f0d3a1b34223898f05b60b740a986b303c304b4066c2cf09e101be012889308ca14c428d850500de01ac0348021002a054c089812d03060b5c06684470c2e14d4558847f0c5a0f9c2fe842906420e5c47240cd817a1e7c16d84f10d5101b6332852b0a621a94138852d0dba224c232851b00420054096818303fa01b4575829703c2191c4d7406d819e0334036806909ca280a575c025019e03340368b1709ca2bba558c06d00d601a455889ff15d62c5e07181a3038a16b42bb8c6900e600046494b158a1e14041564b138c9212aa588c30911d9058e1e3816292cf028c1df46a1837e1a8206fc0df12cd29ee2a28a7a9337150c4cd82b517c20032493c063124d190601f864096170de401e8072961309b413580d6960f04646634b0580b60d122d3c5a7198d26e64dc87b71607112c3e94af384860904135823095e3119c5fa4aed84660bc41644991812e264256ec08501160efa569c0870116118a568c145087e29cc21e4acf8e7e1d2a566c13905592b2e288884a931b031c4c64ac98a1e14041554ac798ba15d2562c2d703392b0e24b81ef095128ee2988a3a954b11ac41a4aa3995e0bea550c32f082210c24d1c52d13452a66043808917bd2a56602819894ff022c53f426784ce035a527c2fb195e00320b8c171149d197e20a865e88c315446428198843b08742304a8780ba129a4b1c04312c52a0e0db8c04905300b44144a818d0206640ce808714f60414614805b001a29fe1888032875f0ebc24a8311095529f664980090b6d29ee018802d0a86301461d80d314f330ac006486b90d6224a53bc141140a212c53ac261040d29ce1ef83668d571aac5164a6f874e0eea52dc41d02e2296c4ab846294b7117422f83ab02e22f3a4f7c52f0e7e144a358c03900e5191632289ef0d622c0214dc29b087d1d2e29889a28e7f09ec53745eb80ae17aa398c7310e96111439f464594b61912537c27d00650fee1ea83fa94db098c1034a618282054a52dc213041a27ea52bca1316aa08445994a558caa294e298841904fa144a528c4130066048c2174a058a622ff2322cb1d0d6228122e1c5c30c8922be4578cd28cd3035c04b8668949f107422f4905828210fa317c62f12090b9e17282e6903b0ef440e83a31799132629684c891eb05cc231485787ba23d22acc55910ad0fb61fa83ed01ad155e2328556949b2fcc3ea401f803e1d32399c56f0e65292e2968513126b126449a4a2b85b628aa278c173058d11562788454931f14744c7485990b20faa524c50f09bd22663068898948f180c213409f813e067247ac08b11e9149e29381fd096129160a5819691a7234c21e467784c619da00fcbf1003d290620b835b063d28ee20b8512946b0f444794a27985a1792510c057033525fe32a84a692e7159414e82c48aa714942a9495787b60eaa41dc46510751d8624987609187098c102477586be0e72129c1d704a51d9e15988448ec30d7c26f472d88ca2412339c51d08ce154a329c15d144d0abe0a082ae8c370b8c4ab427f803600c41a241e58a2e194a00fc01f0e6905be20388c282db1364253401f85a605b43b0801f066612ac30d809f00b2066a00fc16d17da0b4c3b08bf3003e10541d28463080205bc30d84ab10b606620b7c09f12fd007e3a982d302da1d841b7861b09560cb4601801e82db05cc1b7816d02de021c253832d03ca199c25482d304fe305c172872d0ce60bcc39cc4dd16ed1cb62968cc086df007404f833f13a505be3b3816d0eea0ccc26c875302da021c196852d02de28841998bf306de10164dc872c86df1014190836f0e791cb639c844b0e591dd616984ab04ff33840f9827f05891d9e16d8ba10ea50dbe1b7853a8b4309c4290829282db05bc0b68173010e125c24a8bcf0b4228d23b0c50f092e282200fc2d3058e0b2400f827f1475))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc31c834a873b145c3b842e783f61084089804502a6056c2a7811902361dac1f1870b033a1bec173839d08721b7c04e806f8a2e01bc4778813047207dc49e81d504222432037c5170a9e14641a5834300620da40fb806f05e224bc11e44398a2e14640fa87ff116a23ec47780e30bd6015c47b860108fa23c40e6858702c50e760a986fb036a042c2a7819d0bc614540ad806b0a2e13e427a854b09f615ac180878d0e8e111c554871d087211c42208c6104b2271437384d50bd60e72238c471003e301238ec4370e391e3627a84fd0a9e13ec5848235058a3014238845d07b210e22b5c1e904e213d42a784fb05e215ac21c871d105a08f238ec5170e8e111c466871d155115ae16d812f08ca15aa373c90d041e204a173c10b0bc601ac2a5848b090e1b9c079846d08d60b9c541470b8ed6044c022815302b607ec08c854b159e1c2c24386e708ca158a385c1190e151dae089804514c11c5628b854b0a2a122c2e883b909b626121f1c1fb008a044c0ad811902a6145c1f187150f261b9e2a5854f060204fc09d85e300d6145c27e848b090e03e4236846b16122efc1628c05148a1b9a38ac5170a2a1c52037c7ff116a01bc47543e38a2a145c1f18715888e1e621f1c11302b604640a982f1027e178c08d806b0a960f8c24384370e06239c46c8827132a038c1ba870780e632540e647038a96121c24583d507ee1c542418261104e2484108895087c7145c3c941fb822601140a981fb0282146428b878c83f71c1c27a85150a3213ec0fd876b08720a56232862e83f707ec28a85190a2e1f5a0fdc271022601140a9828d0bc61454381870711a201ac097851709f213d42a7854b0a3213ec22585210a6e18ac2e28297052a07ec16d8301027e10e444a8b0907aa0f8c4e287b709aa0e7244ac5170a321cea3e8c5170a2a1352383c7030a2e146438387d10a2e145446688950e32236244ac8cd0a2e145423c89b70e330e2426d47078226011421b81528e07044c02281530a96121c23a85170a2a10dc38184db008a236441389950072038c1ba89e100e51c0e089804502a605042f1854b090e10dc24583d5037a11d4035836907ee1c5422685890af2120c46c88270072190607180728907145c27c854f0a96145426a84830602251c12c89c48907145c27c84f50a2a120c1308978808b13d42a584fb008a1084320870712d226140a68bb1112a122c4d4889d034631a42d6825b03061c0c1c3843e8e0f011421084f509f6239c1c683931802256a381c5150a321d6c08c87070e32112438146418a2e13d428c84fb11822364463814d00a2180421f40458a2e13d428a84fb008a230446c814d087e0e3426d4045808a234423e8641029a25a44b0839511cd1906468847d09ea13ec21f89a50cd6239c427889501ba03f432049a5871a0e2c4d448e78a2e145426d48778a2e013c0fb81d703ea153c33584f7047d20de62a8604808b152c23a848b008a20dc46c84e7116920de07b8ae1026e19ac03c88e7106e00d40a680dd0316047443b40458a96122c23a85170a2a01144d28ae10cd6136c4b4884f029a03740c5811d11292b861b48395089a25a4302814d188e227444a49a58a2e145446c839509b5234628b85190fa11ed60b989f68907152c379826509051c0e3da81190e05233646889a511992b7e62a85da934b11e423e89a495b70edc1a54ad98772208238ec38307122612385c5170a2a1c2c38e4ad781c220543324acf8a2e14543bc81190e392b1e41383851025220e0d788829563039c5854aab8a9611bc2434aa98a2a14643984aa78a2e14642f34715918a152c243848b08de2e8a385c5170a321c2c22387148bc713f42a785e2918b13d427d88c48bc72a642f144418a9e11021fbc54b07ee122a0f0c04703c12a3e29782b094bb13244e2835f09b5290e28c8ba68c47006c31149e3959e00ca011c0310052008c00d82d31479277e0ea881893bb1034482c531120927362a18550823b03f40d1811c91ff29e4188800c9117052c4244843881a210a430c84900b610b237dc54f032d1b760c5818514851afe040807f15b11a8e0ea82a51115097e12f8230885711ac47943f581ba062c40286a303990cae1088a5c857700ec039422f81ba08bc23a81cd0b5615c406e809484cf00ac1a3422f9092157428c86630aba277c36e8183030e08bc243886104ce0bb40ac843713ba061c35f837515bd099e2ae81830a321b740c3828f0aa108be4ef83690902061c0c186dd0aba08bc17f81f9059e212424383d510c214fc15d826702b210dc56f42bb81f223fc1fe422f8aba121c424855d0a321b740c18187051e1bec18082cf10c21b740c181870a32157414786fb045e157418082d50e6908be215805b0aba146424089df06d21b740c18187051e0f5437d8301059e0b54012832b06760fd411782b70566136c13b803304ce0aec56d8ae504222f5c0ef8ad685770da426d89e284cf2b9c1ba89e2845f0da423a802d004e03ec081810705760f545eb8bb30a2611bc25e84c1045e099a15dc0dd05762734555837515510a3e0bf828e93c315e42c4844c93bf157406e86dd030e212424381830a32198c430828f0aa211d420f89df13f215e42c38589039606940d189e1089a1afe0c186be93c30bb40a58aa693bf157406e86dd030e212424381830a32) (ReplayFast.packedGroup 6 0x22ec03c48e597aa18222e0c0f90801085e2e082169133287c2868846831b05840c68b0708f222642dd46038c0622a214dc30f05352236206888c91631484458488d885a27744468842903b05040aa881d005a1064083816714ed22361878a728c532ec43144267802e099a434c4d1124911b6236848690c32ec435e484b805e007409642618a62098240ec14102aa1af4026812c8efb29cc491477b861e27720c6c161023206323bbcac312fd1bbe1c486ee88a71dec2d64261887e2b2c13084528eab031c39f87768de31d5437881190ef9180602e84a50c011e8e09d87988ef731a430447778a62302c4254773882a10f2049c0dd0125169e2878662831b169c0c647018e0205d23b7c13b12451c0638081190f491da63d180cb0dfd093e128824f163504a60908129006515560d085548ceb068433a43a7807a2712005c0eb001505e61d381788cbf00b432f476585ae264231cc5450c711d7e07c898e8ad30f1c47540f581ea15a23acc0db13f11d5e1ee89768c8f06143234725881a2182376c1b518451a1e0798ad88d0b0b54579465f8032296a31cc549150118962a1865e8ab30e0c312455581ba18e2104c209040e0a341228c90899313241b3452b87a22392281c06b010e06d45d142f5836e2232177c2ef05ea154223fc4591799114e2818942843711fc22983e7073e0eea0bac1750ab21d7c10d87690ade1d9210dc17504361dcc22389ca82eb2fc43bd87650a3a14ac10d87730d0a1a1c29a862b173a19cc2aa87250ede0b6c20a83a5106a11741d3877702ea1d6416e896f0ead05d60ba81768d73081c45284970951156610d87730896272a295c4650a5514f616b8cca8a571ddc5f8877b04361dcc48d844b088e1d7c373876883cf080c0f3421b84361dec2ac821b0a561dea166c55d05ae21a435c42a985520aac4d882cc8437174c23280bd05b6157429e88f705ae174c34286ed0e4a1d942a1826b0146207410d81988a7b14f437649e18926211a4e5cbf10ef51bb63bb890b0e4914f637685450a8605fc29e875902c21dba0c6c11903190efe1d3832d077d263e1eb8400909f069c0d2898e8cc70aac1568261109d190e17182791089163602183230b1a0242168c1a3038d05d619f81f101420f041688175048232fc1214455866612b215ec6430b9e333c22a82bc8c0b00b4018827f0c220d2205ac55d0cc502c622686050b7231542d68351016a02c40e34837879e11e41a888370899271e1e6847908d127161bd8593192a1902448c25b186a1872163c0ff058d120e1e68890866f04244e341df86b614c42068519066e0e1c1c2873f045a120c50281df006526de082817a9353014c4f249a580a6029a3a5cb4d1632083c517419785b2065a14cc2990406306c47f874b062926061e883b511e51ae62ae86b890d7047c36f406d80da21aa4a3c3b7143519f6082867c91ef0b5c18046fd81d61bf245dc0c1040921e632e8400909f077c103471d80f221e4427400b878e068c1b888bb00161c7245dc371034623da305c3c706d6182a450c30f11751a9e0d388a08acb03e44a342cd8d4e15941664979878a0faa4a3c259195924be0728072924f12bc1ab48f7924e0d42475c36b044123961d983fc835f06bc0404353861a0d4a2fac5f70bea31a453e48d9871a12ec43c836690ff069412585b6810302041278c7c862b0c5443f45698ad201e2468c3870df523361d988e4919711645f048c785a606722dfc5bf198922ee1c2868a916b0b6404b819c90971cfc4254147828e13b23b8c1490ee2259244ac51702d5213e00e8366905b068c09a47d780ba0d2a2eac0db0ba91e66029812c8ef3015c28b85190ef11e3602d812c8ef30c4456d4771808a21923b5c04513651d6e4118747808a1fc238ec885124e1c5600783508e172c34599820f14250cae52f832b13951a0e34189ec8e0703d437dc05100f11bbe1c184a6842b0b5404382b315da0852375c33b15b91b9e19a8782843b150c06480c50116021c10e454d810a02242a682408d1f0b3c54c464991760ccc56e42cb8112021c13c82ca8c73061c0e345e38112021c16882c88ad70b3c1644483824204ec0ab4463867619244234179805e106c231817908b911c609386de82ef0b440bb8227147905de019817714710a1e1a0898081e3090407880a684eb125c0f78846822b09d408a82868883145c28c893d0c02250221cc82713520dcc4ca43f789fa153c0148089002e021454c868f04ed0fd61c6843e87c70d7421f40e781ce03944a4439d8a2e145426d896885cf10dc1cb41fb878e0d5a037c5211195011608985170a961464022815300d607ec210806f05ce11d424381bd0282178c21b839d11ce23644c283430e2a0fd4427439d8a96122c24383d507ee2e8c1f182550906209c107892085cf0b9c0fd85170a2a0e74223877880df0b9c0fd8421022601140a985170a2a14640a0806f03ea22d447d88ef08721d6c1c788f708fa1dc221cc54b09160e3c473406f83f61084089804502a601ac2a585e300de122c24383d5037a2c2421b854b090e06f403585170a320f8c473898511f6017431c834887c7152c2a78703060101be089804502a6056c17381fb0a2e01bc3b88183088e2b3a037c4210a2a01bc37584470ddd01be08985170a9e14640ce86fb0dbe027403780391026)) (q (ReplayFast.packedGroup 6 0x1a7a12ac2550d71181600d86048e63069c4e346fd81d221fa366c1a70df910ae1ed842a8bc70f1c36640138106004a202c4050e6105de2f181768cab28dc32a4923803a028402d89d2917f150c45f892291872b1408288b8819f0c8406747618c6e230c3b04873847221ca4acc55d0ba1250e3b0863704c632ca49bc7d50fc627d438d42a389fa0a8a49ac9d9119a0e6a31bc52d0c6d249e09d877c9107220c11e4923882a1a2247bc32f0bd923d616c8618919f0cb42534845914e2112462c05500b2067244bc419112d22962ae8bea890f0834452418185fe121c0c0848a9177128c04a48b181822082422c20704aa08f22f7c50f10890bb617685ee914b04a4217413d85d204f415348978a622b42441c9e9047d20f62a986608557143c28082ad107a0aaa3bec4950ef920f61308a74905b05540ac804d139d205628c8543081e144a401c17d15451dde16a8240882310441068129067a10ca3aac23d11b208fa201c51d08ce100a39fc725068e1e0a154c27905c60aa238ec27d15991bce20b8688857b0b74578846702c20af2364c46b0ee51b1616c819981460662360c55d11ed0c162ae8304859b1abc16685d28203301445c406d85b201b200ac01502011afe00a8942821b00540864095802a0252077c01501dd04c600a81308533005414c4129802a04a2351c0150ea91a4600a877685eb005417a42cd802a0b320efc01503bd181600a8604866f005419b468d802a24d2344c01514951a0600a8c6c862b005418a4565802a15920bbc01502ed19e600a89ee8cef005441e4669802a269a32ac0151479193e00a8b088c23005436245ed802a29421f6c01507d9154e00a873e8a8300543344281802a0a02271c0150c21131e00a893688af005432a4413802a1bca0c0c0150301035e00a80d680670054019420d802a104a0e6c9af0911033e16c80a312ce066c1cf845680db028c120406b85a6033c47a4069802a257c4208227021900565f88014804b0c24191401580d61b04036855d004a1a044628beb002900960358069004a0acc29089f0804b01a442482b30226009433c86990d1901ae035806c83930834401406b80d607242ae85d10d2107261598068815b073405681c880d701ac23285d280d715742e886c9119e18ac5ce855280d301ac034815889830f1c1a844bf889e05a21abc465137d008613888b0802b01ac0348021002a04b40a9435380b62882151c50f0a0a142c28884cb0cee292214cc5170a8a15044d34261892e07542544209809a01e2100c14102a907ee531818b15e906be3b5886c8177212405bc925069101ee034804f03aa225403d8079117602ec06080c3114614bc0d7871d098202dc187873f053208020d7c1d5009e01ec45d80790176225403481fb035d0806608809483f7013c03d81d5028222ea0d7c531087e248c2848511012904062098430812b28ec4f1407b80f6075404a8101016e075402780691296081c09c81f7018e20f436b4101812a04044a581d514ea01ec1598ac90dad040604a81008313248c36b416b884220da077c1290861025604a894b028202544a580ef03aa0254103894b0e3a05240a78260812b013c04a410d883a0432098c167082e26ea086c41b0065040603d81d5016f013c0fb84930dad02560ea8c0880f70e4c5d8809500f62af45d8814d16dd01ee02781d503ee07540b58a6d095e04040988369070e01ec04a80b7078e04340438085035e29c455d8ab3155a28fc1a980ed007e062440a41af84c605044ac410d865205ac131895903aa29b425f8131012a013c44a80690caa06bc351810d001a27ba0d7c65514da12fc44b8a5282d7013c44a81d500d206bc0b5820714ea031c06a88ff03ee128c52a41af83aa252c1c3804f03ee128c26f413183aa013c10081af040a03540fb8311026106be18881d5009e05ac10380d503ee04c619983aa820332a403d88a502d632a402781d503ee0ca412a82b302aa04e45e784e2816f2ae40a68b6a812b01ec1c38bb106d2075404a810103ba32a41028c171296098c57d84af00c62e4c1e380b706ae31ec0d78a89151604c454941af91062bda098c0ed035d02de2ce8ce903f502561c38095016e0406097807b01df0acc0aa40b783aa08141228263172a002c5c540959762075404a820504c62e4a04acbb106d20e1c5c3807b153622742ce8ce90cca2e344d5812f009e01a40ea8a7f04fa22540fb815509460ccc1518513083a286a03dcbb100f6053c5b7407b80f6041407d864f12fe068c4bb828d070e0da40ea804f026231a42d6809517122b9423e825b0aaa060c53380ef134a0ccc0fb409581f6068c14681310b3a33a4075810503aa0f1c49388a70d7e082203dc06903aa1a244bf8977051a193c1c38bb106d2013c26380c7114612bc03d8b87171a0f2c2f6407b812a01ec043814f12fe25dc146864f070e03ac0808b6a812b031c45184af010a021c4bf8977051a193c1c38369016e02542f6c3570bd22f4c4164095815e299c57281870bda0252080c1a3078e002c648810115cd25fe0a4814f156925de1c381d500d2252c0a48b9b02cd193e0a78af4898f19540fb416b898e013c0b544c7898e0e1c327495d8b921e3425548d980aa07da38ec38d11b212ec018871d0182081a4a1c08912b923ae05f80d308011df63be8bc69177) (q (ReplayFast.packedGroup 6 0x7ca294c01d04a615242a185470a8a05943418c410fea00344c9885684a715143358079018603dc60c8252854714cc4398010805700ac15186f2899f14a4267452583d2247a149c5250526170c5fa465f83d20d4a329c1f103de00ca1b5c36b0b02177c18483248c97103419783410531190e2ae86188c230f142ec43cf988e31541e7871510e10d2600c834881a303440bd8a088bff01840338a1086770cec25641e7844e079a1d1c2db00190ce619c83290746115a271c6b910d6138a162c8a714ea0b122d9c42d065e04a224fc517065a0cfc24f8553006602540bf85b28bf7039447644e3958600cc0f884e28143006c0f880a10d0903be298855301de00ca1d1c145090e1a8c103436186c20e8a106c50d050e08322f6c3e90f79121e298871c84ff121c106827e8b6709f44d04201859a08020b0c1190bfe058210dc3210435169e44c80108247127c09145a1894e12a402e809485ff0cb419f855285d713745b0420184020bac24042a98e4204643ed410d85c6043429782a885d30b5c17482fe813f0b5c04f454d88ca25ba012cadf0049008e113802287e716f42e7852081330fcc04c453f877218e4452412589fe265a04fc125013d14d6018899c8a43331c3298cc4839b06e40e6450b83ea0d4a0b0c16102dd133648b802089371ba44f9873c886316cc2fd4427922e236a175c8610f0508060a08201105a120212bc02f112d079e24d81e68303150c5f0800d07be24ac2a381bf091615242a2825705e20604285843709fe0bac15680170daa08b41c4853f097613620efc1df13b9100e2688942875f124c493437f889227ca1a9c0110f890a6e16c868c81df05143314069881a03ba008c01110d201a2091c50d024610c2034c06900220acc28b853102820a6c15383138a1a141c2d3410d8cce27dc453810c854f12ac1c984a884030acc40e401180d20804008427f865e10b2128c42502e908061598141040223fc0ac42318566190a086c9b1054d0046034851704a2124c11882d70e6a08f412184ab0ca20274335827f021a0cbc4bd85530cc2004417d427f8a5e09fc1a28313061e276c4bd825f099908c603482510926145c39a82d5047a090c25586511042015c3438231065e154c297881509022f74421423184fe0d14118831313b5079e13d81e6863b1034298814111a50aae1d7800c84a314cc034825109b2050415584a88203230c08043058282192a177c2b306090a6e15986bc852f0c4c14d4251856601a2086c2d70a2e1514086406980d21e2a086ca430a9a043419783410bda089c11e82ef0ca9065e14388f6821b12ac0918b1281e30fa4201406984a205d4138852101e2145c39a8069075e1d940cb85370c5a18ac2e2810d114a0a5c255848d0f7e1484223877d0fb90a5e3df819700d203c439a851702ea0ebc3b285210a6e18ac2e2810d114a0a5c43489b8852f03c439a851702ea01a41d787650a4214dc31585c5021a22940cb8447064218b42fe82710fba101c2798427091a044c25487ab02a604bc14b81fd0f91065e3df85210a6a18b40ba8271032e12ac24684f300d2101c3e04197864201a43df85210a6a18b42fe892d0f810436283800d095612a416d87ab0b42070464b82f105f501a60ba80f10e6a0c7429980690a4214dc31685cf0d32044c0cb815d196e1e82034c76505b21a342a6817300d2247c13f8353021a184218ec543121501a632f821d02e60c7425583390652115c03481770502089c0df82e5126109465f980f18f1603c43df85210a6e18b42de817501961c22114c119148e032a078c6e701e208a44d740f18f161cd416a8533123e0d0407881dd045205d43e187b30a7618b42de82850c66166c299891f06420fe41f4837f07020d3c038820f04a11f0e3e182298dce174c24083d507fa03e407982290e6926be3d9844b0f8519a62968668935714c4289843f053e0032458c78f0a4e1f62118c685116208c24d4c55d13991276014802b09390fb61f6848a85230a4450a4873865a247a3cec1db0f39015602a88728efb101c279401582261df400a43379352122a115c033066e040c21e40d181a208ac16281b717bd269e1c7848a81e303c411e43a387460c7a47fc04d17850c6e18d843e84a7150c00688ff04a5264626d822c85470d8c15148eb877223ac54a498f89ba1d2a479c30f17ad1bce4d186f300650dce1b988f306f60ddc51448f3943a0df45c04349805e0d221b9cb8317220de4516429193aa0a44500425193fe2cfc1b98b44849b09341288b5284a70f0447942338466094a341c26519410cae07181ca85fb2a8c17e422f8d0608bc195487d94262dbc1b98b6a907b035464646c98a620504364468d8a8618622ccc677107909d62cc8536802b118c375833b1542274c02a801504ea029406180f307622f9a33cc87d0d1a19e24bfc3f1139125de37481190e79257e33582429153118c19d827503e20052067c8a9125a044c06748cf8cd627ea3b0c4d10ec121fe29984d8909b19ac3f7824288231bac13a8411143d1df619d884c82570cb453741238256048c33b461781b6185a325c4930ef901a632580688c0b00a430245e381d6178a271c6b909c518de26886368cbf00bc32f46b9892a233a0e9c5490486074c12046698a8a19a2308cad30c2117d603185f48c2f010c30b469f835a) (ReplayFast.packedGroup 6 0x27ec3ac8a570e1614e452c415982662c9c01e804106d2060c30b8a5903222ba456a863b0c8104d60f18a5882670104069838f1665034e5968b2f02be04d45938b2d00820da457480eb01a60e1c0a48b29155e0f1c093c1a3024e16a4412412798aa311c1a8800f1925034e5968ae901d605b45988135164e2cbc020836913f6049c0698a590eb206cc0ac857b037a165c09989791655034e075819b010a26941db8b2b01060f141f585f70aee0aec5808539166a2c7420980d31649049e4fd8b2d15d22cbc0208369030606cc52c819115aa068412d85ad18d2058c09341b381d600dc37c4163830627ec0b68b31165e2cb40c88ad50342096c2c3843702c62ca20b6c16d15d1061e5948385166505b609a8b27008205b42328159070e10ea0b6cb2d01d60f24597847700820da40a489fb07d6069c2fc8587065504d65978b2d00820da40b68b3108ee0f245748135155e05244fd8ab10af6165c2ec4135834e03ac1e48477030e11a4227813515aa18242ce859707d504d608281b302f60fac0db85f70bea2c9463482df026906ce0c18191036629620c3c0eb0b1617e41f5416d95d20c84020816d155e0524173416d965a2cbc23e80eb00820da40fc816d15aa04140dc88ab030e05ea0b6cb2d008205b44fd80d516520e3459941f983462cb4597818304b616ac2b8896314b206442298ad482db04bc06fc07102b103564728568808322dc02084db1665010601288b7165e101402088b701be2c9c59789fb06f6247c2ea8a5901aa021411c8653163a0c1c2fd40d5808222dc06a83af02d9059646a8ad4808301045948b2f041227ec10c81f9165a2ba41e383750bc617dc63d857702ca0d420fcc3b9076629640fc8b2a843301045948375004a066c5828311165607e43328a590bd220840c8858715d2060c56a859303422cc412d83fb1659082602d819b00f1047e26e8b3481ab041c4838909023d010602d8025120e24242f380410f1a041c06a811f8926268a06ac61516690106012805b061e0d142f38649023e009402d85e7061e0d140cd80330cee01e404c80410c8a1814597819b04de03543bf84cf08090106187819b0c021bec52b826f01aa096426440258082056401280df83360822020c14913f62cbc0208b2d06fa037c594841f086e2cc423b844d0b722ba42d681a70655037e5978041165a037c2068b2f00822cb41b8834f004a2abc21d843f08ca14c4574847d00161d743c282df04e20a4a06fc15f165e01045968371083e11340a4858902c627ea012c40d1062010459980df165215bc1b48b2f165a107c0cd89a514b20094593839313f6058c2c4844d02bf11f457441278c122aba012c5690086009206fc56f06d22cb420f838d070a27ec593834d007a2ac45dd85751656159c06f404180821e0a090c19b024d0106020819b0242049e1e883fe824304841b48041033615645948b2f083e2cac0938b3107aa0ffa093c30d106e2ba2090c3f90083066c0208b2907a60cc43c140df86160c8a020c783165e0ee41d98a59165601040a4821880830ecc59583cb0772237c52c806716662ba455781a301ba066c090812702b215843f78b01163a010406f85810afa178463486fd048e1824592815f163508de3048ad4843327ec0fcc37503c70c341e588e10eb105f60be85da836721644b1419b8fea2cd20ccc5ad0395034e03081a50dfa034a0c3cb2b089e0f1421888b282ff10dc557417d98aa15a20b2c0050c81057e44d8ad4827f0dec1ba8b271666228459441338306061c56a8105122503963698ad481a716a4072847d0395027e437886d0aa1026e0cd8219057d0196283898300ca1ae425484a70666026c335822c8137152404d80790e060304099823e8137150c04d83b107ba059204dc00d1006306c0e040658a8a034c03281ef094a08dc12f809f078101962a280d312f602640bf889f0a92150c28384ab06660cb4426828f00ca090c0be89c302c901962a2897b05c201940448543128e026c1dc8235001a0f0c1f282fb078a03b412481650d16104c1d684d7061a120c0d6863e81a7141c2a4854301a60904255823d128e1fbc006817d05b606cc2e640d38a9212940cc809b013214e40698549027e0c0425283bb056a150c1328856827f163c273815f0019034e252854301a604fc0178a7907620eec273815f996a059209fc4a515ba194c0f1813f0a0e14242c7831f001a0d3c65a899a827f12941dd8317027e330c27f850902bd078e2528549033308fc1e0860f013f139c0b24099813e1abc36f82d90332041432984e3094a2404273896707a2145c04c82b709a6217c2ad81e305f90266051809f0d5e1b7c16c8199020a194c1df81f103de138c25289671202139c1e884a10a2e09b44da897f0132137436981f90c9e06d40ac81650be107e618b86df05b2066432b82f503f2052c21d426d92ce0b640cc86df020a24041e884d903c6195c136887913820b0c379426d8a8a274460341e384da193c2e08879036e157429e8528813f138c357851701460b6403686df0332041404f867709560ccc19686390066229442f822703c6136445f8c0511d627441de44e38d5e138a351c0e30c3d1a7e071870684c712dc13188a28d331164354468d81ba0712286c50d0a1e0442342c677094d1a0e228869e8cc7061c53145c3918a)))) (q (q (ReplayFast.packedGroup 6 0x1a2c59a40b1816200744ab40b181622c9c0468a590336029c0c18ae9004a2a14597800715aa03fc30e85950342224459680df037a040a058c08d01522962004c17d03c1001e0468a59000e2cc4574845907b619fc5938105165a2cbc23f8377004a2a142108047060e0c5c1918b290bbe17dc2f14007820a2cb40468a59165e0e7c0128a8508ee047457481a7016203ac0e385ad18d206c455781b5000e2c9c1db80e50755001e0758477034e071c2d685950b52022c1cf8025150a066c30e80070012039402986cc823b023452c8105165a0244597847707920094542818310020edc593804708420ddc08e83eb0bee177c193411d820a2cb40758ae8820b023452c819b07a20ed4082818309e104160468a59020a2cc41da83d1165e2ba41d580b188f20094542830706220c5c5938b2908420db4058410588b22602046cb2f004a2a14046803f15d203740c5815f001e2cc40828ad508b22eac593842102662abc08e84750da504ce22c81330a350416574815f16620094542818b001e2cbc07f81a1020606f406f85950c3a041459385ab1756317425f40df8b5a037a087c31707b22f5c08788ab0ee605ea087c31707b22f5c08788cb0879057e0128a85007e2cbc06e81a7031611e436140e596560f7459a4091804a056a047c025150a00e41e883d316560d64594400f801e0094542803f02be0394048808f13f50246007819b11a20242070c3110ffa2eea048cb2d16522cbc0708025150a00fc04885850b2e178c574415f965e003c5968025150a00fc0cd815f13f6058c1b486fa82c7003c0128a85007e2cb45978b2b02be27ec0cd8ad711a22ca20afc37d011d003e5968b27001e0ddc597400f965a2c9c0128a85165e258c2c0859501c2108430e800f0b19056621b815481530094424819b004a056402b83b706220d2c04588210152057c4a3802502e2194c33b82a702b5057e1db86b282b3212442d413586e22cba072c3690622066c09a80e50a562cb2072c3e706d20094072884900a20d1209ac36903360ecc37d80e48267231c376411f955e04260d18025150a062c44e8c690b5a1a32082c025150a061407f8b2f020a18744fd8109164d037e0d0819b0d022cd412c80df1639042618880510722201a082c025150a068412d8b2d0206038c2c982c716622c9c21b8bab1652113c1ba8674820700940aa40df81d20712069c671144e1872021c025150a06f40dc8aaf15d22b540c282d080832ac460e8610804b01040ac80df155e040c0128b2d0f0605244fd8043023d00960ac80250f06037c557810302b22c9c597814913f60dec0b1402581a62ca41e98025020a2ccc0ac8b27165e010406f8aaf01a62ca43c1814913f60dec1b381030966172425587ba820b034c594815900820c64216884a804b034c594838b13f6066c020802507e2269452c80db00c215e42c3857301be2abc23a8ae90aaa2b544d88503048a10dc59881050d4e116c595410581be2abc01280411362034c594838907160fc449a845c81bf034c5948041120e242406f802f020e04240828ad5026604d40b28b2d02da18ec0af416d87a60e2425c4165826a27ec06f810515aa0564593863b156104d606f816501a62ca40cd802502b20104082813514b22a944d28be10775059606f8109020e00bc0698b29120e24245d684c3166904ce0848107005e034c5948159164e2cbc483890906d20ddc09940df825e056402080df13f601342eb416380821d6408fc79914b1035601e864081a7034c0ac878281a701040698a5901aa1e8c55740d5825e066c02080d314b2282c1a78159164e00944838909087611ac23782d50cfa2edc56a80d51659034e1a78041004a11d40698aaf087611ac23789b715d2058c56a40d382b22c9c0a480d313f62cac06d83cb101612bc08f416388a61552069cb2f02b22c9c1b68041029227ec3ac857318aa19c4598851b01a505660b18b2d02b22ca45978bb113f60dd40b18b2d176227ec020868714b2016c3ac85730af2311c2c48165083e04b40818105046e2aba0b2cb2f110e00920b1c3e7090200920accb3511422cca021cb2f06fa1d642bd85970af2161c06d8041004a11d41f583c9078a2cc459588ab00862b5209ac103155e041456a81a901f6009423a8c9318d216b40214133965a2ccc1e984b882432ec44fd40e5965a27ec1be8b2e81a72b54012847506f61d642bc8587008715545744041859a0096020836901a604cc5938025026a060c09083b514b2010c04789fb071605245948aaf02b202442c0857d18d20f3c30480e5166105660698121004a0ed452c80dd15d104860698121004904d601280d3033604d41da89a4826b034c020813513f60e54599413580820da42ea8a58804b2cbc5998159029227ec59580d300820da41c48b29026a2cac02080d307122ca41e58133164e066c0ac814913f600f4030808306d20214012818303222ba456a80e30c820e9c0d08573166216dc1ea81bd00a7091406b402580a600946188159965604cc59380d300820da40ac8389072a2ca44fd803d0cca33a42bd864115d105665978159009a01643854159955e2cac0ac804106d2034c1c58b290cca17a45e98ae90346324c000804106d219942f2856702662c9c185832482b32abc0208369004a27ec0ac815f0ae6311c304816482bf) (q (ReplayFast.packedGroup 6 0x75419c84a70016252c60985ee8017002c00484030ee9002e004800b09ba003a005c00b0012253c5de82550e95003e5b08a2f04262c62005c00915860b542548493108a263a004c5c700121154008800b011202143bb866e8017002403a84ad09520e1c3b78676801301ec31b804f0012031c064869509ca0b54328821516ed00260058329066600243298734801701ec31b800b009e01ec014869505aa194436b82150a1e281434784e08017013c34280098a2e0024199807b0c6e002c0a7873880170e1c09d843b072201ec007802f08321a7428281110d32137427f801319c60bb457f8b9317162d345608b95049a002a009c4dd171e137457f8b8b169a2a7c5608a6b07960c340ff400f82760552004c07b001218dc39c400982761064009843d001e0e2c1ae80fb005e009c016807b0c6e013c41486d700ee053c286800901ae11fc327824509ba0bac5c78ac115fe2e4c07480830346223a009c02d0a021b5a007c02d02760622004c0c503721434019400795d200240078a590026001c03088ce800f010c0048b2d08f603ac0038b2b079a069c0418025150a010463e8cdf0c3e320c0c1818515aa014c0048039164e2cb407580071656010c1e681a701060094542830f008e1adc5574047833600240078a5900722c9c02b80a5010a042c4d887f9006605dc15c82c1039e327c58d40418012003c52c8039164e015c009808500861194012819b120e24241228041155e011c029804b1669014e0048b2d165204d40038b2b061a31ec00484c11659012e187861511420f8429684bd01ae10d42898147028602ec14081d90505011e0048043165a11ec07581a7033101060128a8501fa010c0048b2d08f603ac0d381cb0b5a31a44384039802600240078a5900862cb423d800716560104467401380860024596847b01d6001c59583cd004a2a141b48013164e011c18583eb0bee177c0c98b2e8027061c1b4800716560c340218009165a11ec07583cd07d617dc63d84c080132cbc01c8b27000e2cac0128a850086004c56a8083079a069c00480a913f6040c025844f13621bb459982d312760672025cb2f000e2cac0218039164e0f3418587310c2617cc1d0401381fe0614228861d0b46191a004c091000e2cac01c8b270616010c0128a8500120da41c58b2902d62cba004c009155e0094542801301fe2b540da806680270024557804b163a13dc58080b3015e00e45938043034e001c5958025150a066c0298b1b049e07445928b35002606ec3af8587010e021423a86dd038d014e0048aaf00962c740448b35000e2cac02183cd004a2a142b2875f036a11d456a81850d05012e0cd824b048e2c9458d8b35011206ea004c039164e00945428043113a012c4fd810914b219ac0128a8501fa001c59583cd06d20e2c0048b2880972f4c2bc8c690b5a02bc0128a8500722c9c0238043034e066c03880730b6a0da41e9840108ea072a01cc043034e0094542804b00a62abc44e8c690b5a00e405781c48073010c0298aaf004a2a1407e803906d2001c59583cd034e020c44288d701c62c7438189fa80a7012c5d889fb00c62b5404381b500a62cba033c0870336091406b83d71669014e0718061000e2cac02183cd034e020c0cd8479011e014c351406393f6038c0128a850096001c5958043034e114432380b90c6100e6597804b0086069c0128a8508f2048401c8641192a25b2025c025150a060c0c5868714b1010e59880071656010c1e58b29086e040a021cb310086012c0468b2c80972cd45978043027e27ec0258bb1164d012e59a8b2f008604fc4fd8b3106da2ca40588a59086e047a021cb35014e2c940d28b2f1662001c5958083004a2a140cd804b13f600e4071864101a615e4125824f0b0e2c7435f80d5008606e452c847d15aa08d45968185058e17ac593404b966a029c5928b31004a066c06e80630096093c06f86be80c72cc40338b2900c605fa06ecb31004a03ac06e80e9165a296458e80850aca037e0de81548097029c59281a5165e001c5958083004a2a140cd8c7d0b6e177c2d480d514b2012c0e5847508fa01e4596855f07222ca40f08b2681ab06940128a8503160712069c06118721902058c3690cd502a6030837b01c630e406a40a7804a056c0128a85165e029c59384211662066c59a86a10826296404386cb01fe2b52053c0a902422cbc053813f1669029e0718025150a00e459886410aea15c4053881114b1029e0cd80a681532cc40cd800f14b2029e042841316690236597802506e20564594400f804a2a140c5800e801321c42ce8ce90441001e012808d14b202440258009000e2c9c1db838701c1001e053818300120c5c1ec800715aa02c459881ad004a2a1407f808d14b22cbc30e8591017205a422783a9076a2cb44488ae8814f023452c8091009602c4598800715aa2cbc0128a850336029c1da83b7165a2c9c1bb8477084211340128a8501fe181c616861d030a2ba2004c08d14b202440258b2f004a2a140cd8b290152029c1da83b7165a002459340a981622cc45978b29004a2a140038ad501fe023452c818301a602a459340b1804a2a140468a59165e02c41da83b7165a2c9c06f89fb156215d42b381e1165210dc0ab40df8162023452c83b7164e0ed45968b2f004a2a1406f80091651037e18b8b33071a) (ReplayFast.packedGroup 6 0x12bc03887f302961d1a038c51712a607d407a854f0a3201141aa87f10bd220642e48bd300e218240c887f68203239c071882701f626ca07fc5170a320e0c2f340fd80ba03d428b854f0a3207d429a880f06960ee4038400781ea24e4406896901fa084400340fd84c625aa07dc37b130900f601e803b11dd03d607a814101f603d407584f509fa0ab41788a8e81f703d407580fb097613ec48240fb81ea0acc4b440f58a2e03d407585150a3213ec3a78cd30e7618ac07d8b9d0e5a27f207dc5170a2a038c26d8449136503d607a85170a2a1fa207ac26b07ee03ac28b84f909ea145407d80e309b603f432783650996137c65980f5087103f628a851709b6038c28c8aab01be26ca07dc0eb09f60a544fe40eb8a2e145426a84dd1379038e5f880e30e5e1eec06287b2810701bc041802081c71cbc3dd87bd0f7203ec3c387b301321c1407180ea81f705d403780210f6607a4089809908c61c1407187b681d700a43db40a9880e119c10d892c80ab03142ae829b11ea1b0402a80a881d31c5c065879481cb24dc0ba40e393ea05d2070c7690de1037e2248b0281bb07a406dc175197a1e82053c5330022029c25440d98e92035e223873c81ab126c0ba40d38e8a24b439e40cf84720d4a045c08b02e90326000887c817f05d447c8728807300e43cd40958192124c13c82cb0a8a145c05f8094819307bc0f340c78b7a331c08985cf05ae190c56283b707461482062c065121502fe0f88983002102ee20b8317120902e6503859880e701cc31340b780e621d2004c4d1001102ce4c68206811b252c04640b1841a16cc21740af97e21352054c0650555024e07b8bb1026e247a026c7cd0e22012e08c86b4800b1f7438989f50f9d0006335804d017e036407b8b6f015202bc0a48af5156a2dc423e8a630002060c02589b7021e113c5b683c5000a16ac41240058be615c41d08005012500060d1897105a2000431040af809a02a457a80f70cd6298c54881fb100a160463480af113a2ad2057ca63152220142c1858716de2dc412d81a7086e2dca054cb6b009a03dc5b783c715ea03643358b7108fa0dc40548149024e2ad2054caf508fa298c54881fb100a160c2c380ac809b02a45b98079009a19ac5488b7114c62bd40d384790db102a603c804d015205645b540a9826e1bec5b38b7106da12b43dd40a789aa262c26c40899316004203fc55d1172073408040138226004a039c08900e614dc28e808880fb07a42d340738db619b40ba862d0b4a01fc03e80a70cb620bc0c781130d9e01cc36340a781321b1a044cbf10dc1021621d88f3087901c6675824280a30a2c0ba40338f060cd42b787c4805300a40068089081a277442183df006622341b180510a8e150c0c08a79125610b462c873f0772122a028c9dd06c614c4206851903b619344a9831500d100ce42189dd07be2fcc0a08029001a0224298840d0a3215bc0b3835b0f3a151c2a1818114f210bc495833718b100a63c1840d028200cc0b385190a62022400680290566077a019c07113ba050400686231126099c1878129006601440a94071828210342b78783085e0cf403840298052021424e81d30a2501c616a8693001a0224298840d087e13b418783df14e60d1c03885470a86060453c823d04ba24ac0df83ec80e3103428c80710cf10036044800d0cc21b9c182400d8dce141c14380650a86151c2a2808905aa103428c8849085a286c006888d014a26ac14f829d06ca13b40c0892b037e194462c83370a82065c11181ef146502960e08c1100f102263c180410e4a09ec13e80890ef600ca044c0c50d360c72038c02f0032009c0168531025202bc0448be506920294053814f00e208aa053c41904fa00b447480a8814b0064013802d014a019441440898832051413e8019004e00b4298843d07c61a741c18385014e02c424382af12a6203c25180890c4a2ee449540b1828a009c0168019026209f453a8766814f0acc05340af856602ba038c1450a621a7420c827d005e00641a48257154e02dc03881e4815f07a405340a9808e29da053c27d028a121c0178019005a009c09485310d3a08ac1ef867b14ee0d7c05b40a58a2e0bfc45d40238046007a04dc7e90f9602643a9409190ca219c2a8408f83aa2362007c74b0416003a046c1dd041608f2038c0710302293a045ccbd0f590226253851714a614c42d082970065021e0c68160810707a408984630021020630188da80f712641b040678a02019a03bc5190cb901ce37588a880e30c5c1ec8c2b0bb901b620b831a80cf13e41894053856e0b32015c5450926145c56180530cd21bcc13c802a80cb151c03240258bfa333c0124063820e143c282851112ba192c2164061842e32f202cc8470021015e0ee8c170479014e54384a880972b8c3318af4808f145c4eb4043859e089417282c880830acc100403983fa001a012c407019d004e16c80a3013601b2005c51f04ea12c2004c141002600240058025090e14c458a82ad0d2209ec0f9805902a100965bb80c9018e004c31b84e48027002c004836903aa004c257835f0ec20a342ff8025010e0224042808b14c6284c5a88b6d16d62b8c06d8a31079617a463d8bd30afe2ad41528b6503560202012c5170026124c00581d50ec200240e08a5306be115c20183988027002c4a588a3018e))) (q (ReplayFast.packedGroup 6 0x860008011001e02640718021003e037c29d862d05ae05d439583f305ba1ca201ac5fd01a500860038011114a141c255853f0901003e0008011001e278443f833a801f038c00082a30a66004448f8321067e003c249801102ea147401086d10e7a031406f87d301e20fa42e580050ada11941a788350a5a105414c84428043147429b862b0b8a18cc2cd862d0bfa004422489f30dee09c424d80c50e2e108c21483e900de102c204811b070207ac1078072801f000429984d90a3a12a424681750a6e18cc2cf800f116227cc37b85270e3d003e29984d909ba000401a800e80031d3401b817500420004072879701c6112c29d862d0b7a109a01bc1750042000407284cd0f2500065f9802100020d0c29980e307f2136c01f83728003001c0718021030614cc05184710dbe037c00084db132200dc2f8865703ba1aaa01bca1314c62bd401b884f0d590086010804102ea334c31685bd009a015c08980490f2d015e00385450082157416a819d04760d4a026c0210082157416a804d0226067445a80cf0d820b6c41e80bd08ca0ff4244404d8042334c31685bd008205d43cf87810093197c1444041800e157416a80490dbe2e9c05186c51352248c53d81f715e50086003855d05aa05d40208049174a26a4002879719a6008431685bd0b9e16c4089842f01c1010637a855d0092232437f4001829e136c000403f8cd6038c000814d029e010401f84490fa900fe5348abf153a2bf401f818b03461ab2020c001029e212201ac0e3006a037c2d3813701861034000814d029e214c2198bdd010900d62998093090100163ef8745000a02643e0402b89a200aa002c005006a01043a0404b83ae20a40684049800e20ca01ac03517e21f840028cd30c5a16f4014804102ea1c3c3e98b0704621eb2020c0410069001601a823102ea11d45f887e10a3a012407185cb08ca0014421803480932fc43f0803500921ea43a1802904e60132024c03500920034399404997e200143f0403d8a4613ac3f58445136a038a01acbf10fc205d4024804b007a00d40628004809700f401a841100930d4c0f4876300de1e22022c1f103de01dc456827e807b00f439187270dca1cdc138804a807b1c9c01a8083141a1d8a01ac7910eda09c4266804c8017123c0054007807a011400384f509f60fd40038049006900f602280070a96015c1ca814d091600f202bc007029a25a2024c14f035d011600380f50a9e01244af8044809321dc0034045808a145c28a874e808b012402b8465008a246a024c035000e145c2a7854b0a2a01240a784db013d012601a8007029a00d4024800709ea153c2a584fb07ea027a02bc035000e13d427d814d087901260a78006807b001c1c9895b12ca0e341ca896109ea153c2a5851909f6230423e87d30842067c0484035873a001c4b4838d000e13d427d8771087d001e01a80eb095e015c00380f50a2e153c28a803d03ea08fc024805b103e209c26d805d00e20d7c40b407186420d3c1cb405d86d2204c5638779102e208c40d8a3118f617dc2f187fa80b703d42a7851703ea1d5400d823f0a6a254c28a80e70422246449084db06d22484257805b121a2ac42b98c550c160d7c488405b8a2e146430087790fae244448a80a3043e04b4674805b10b9012601a80f50a9e145c02b803d03ea1d5400d823f0a6a254c07584af000e145428c89491012039c4a884db06d2012449e84410ef21f5c4a280a3043e04b4674886300b715ec3584049895e03d41af8941078e202a01ac00701ea01240eb8ce3101e017401a8949101220fc02d893c806b01240eb880f00ba338c02b8007006a084448c8839121a016e1bc85d4806b001c0248ce303ae203c02e803501d6207c3f688130f4e209c415836b096a205a024c057007b00f402d80490ffd016e10981c8807b03d4404803d11c5015e07a85170a2a016c26a88a7104e254403880f50a2e153c0ea805680b7016c25d84c51379016e02d8827096e20aa02dc05b132a12dc4cc405b81f6001c04784b70872038c1cc805b00e1023e07d84af000e145c07e89ad1312182c2f285710f4e084c428808f11f903f602d821311f903ee07a8951096e255202dc05d1129012610888dc807b083c4814007800e016c07d80fd009203fc1c7803d06d2040c2b9810106d2190407a82131179040e1c78c5502060da4478893f11dd040e62a836901ea084c4a0893f127903fe47d80f501fd03f607d800701ea03f425787d081f7145428b882709aa016c27d875b02ce052c406405b800e145c28a84db104e23ec4d9805b01f5040607a892f11c503fe109895081f7038c07a837504262502024c04901f6145c28a871881f7209c4d9835f00b7153c2a580e301f603fc02d8045013d012600380f50fa2040201ec03d102601243ff4101904e03f64a88071842623ea003c0fd020203d428b854f0a96001c1c4882712a201c404f89df04222482038c101000e0e243b54007820201c4003839a80af1d540fa40078202145c28a84fb09aa001c0978166800f145c00380f500ae277c0a5887b0422220202bc517000e07d407a854f0a96040c42a8863020a0c04108805710b9041607a88630542084442e4103800e145c0fa82b301ea153c2a5830100ae011448e8211129901c60808369000e145c28a88171026209c18484d51046) (q (ReplayFast.packedGroup 6 0x7a4009801500a100260038003000209e433382cf13ee0b8c086897313620ac4280804b00b1001e0018033002d000e00080070012000c00581e90a3a05d429b862d0b7a01bc145878f0f16046404c86f6801721a400740038002001c00480030022124c0054011801e07a4018400b81121d840ea86368013006400880070006000400d8099001205d400587ad11921e5200dc72911921caa00cc01100460002008c0070002006c00c8099002207a43c5806f02e900660018cd30c5a16f400c800702ea03a4005ccd30c56171428e844713ce27d408d81170dee1c7c47c81fd04e207ac00580728037000c00f80d901a9006639e8001001202643df4009800e1e3c66986330b3e18ac2e2862d0b7a001c28e88b102ea1c343ec84ef091e124414281ed022a07f403940078462001c0018cd30c5a16f40ba80190012111c3d68b070e2d00660008cd30c5a001c0ba85bd0e7a1efc05087a50da232f466381e902260acc00c852f121e24940a082ff093e080c156401980320002004c00119a618b4003817513e616f438484250e0232f40f4849b05aa028434980090033029c33b82b30272019a004c06519a618b42fe84930a5e243c01f832105fe24a401040078566000c000800701be038c00480190036087420a80d901320044329835b1209006e0008003000e037c07180090092334c31685bd00360dbc00881e903e2009200dc0010006001c06f80e300120124013801b092a0ca405d8a40804f037c0718cd30c5a16f424b808903d207bc012c0d70115006e00380010006037c0718009003202cc5e7813d08e6050429886a505590066016801a800f000401280070086012401a400784fa00bc00c8027005a150c20e81e5000d00d60128cd30c5a16f4000803b006a00140018cd30c6a16bc3168ccf0bfa000439e8829080e14740088089091a02a4279817504e61eb2012c003000200dc0028043009200d40208025022601340f4801101120dbc0ca8676809b334c316862b173a16f4339808a80930b5c001801f04f2016c162861a8087000c0008009006a025400f403581c600140018cd30c5a16f401a81e901e2022a01ac53319a618b40008011123e02641908034806f00043da80430926002401b802304f6000c10e82d7000214cc04c82ff0b86247a021c0430ea215344df40438f6a0106669862d0b7a00ee04c8012804b094439e401381ba0042001c0130006334c31685bd000200943958175007625dc3cf40258002151416786428027000c669862d0b7a0004062801103d200942a2807700261efa012c001018a008e00881e919a618b42de80da802701440ba81190e11000e00187350026000404c8cd30c5a14cc024872b02ea22bc063852480270fc43178465090900063a6801319a618b400080e50e361f143ea81750bfa16f4065837f160e04643cb80e30f5e25d41f8854504f214c40a083210d9212140268bcd0775000601480330001004e0118025002627dc3da815d000a334c3168ccf0fc605bc52640138e9a05d43d78cd30c5a173c2de88af0026197a012c0030e99008e0008023000615742e8850a80471d34669862d0fc6008c0028a4d004a1f12011c0410f5e14cc02182db019a008c28887e706ae2102021ccd30c562e7441d8bf8804705cc02180cd00d6008c2b5850f0eae081452e404191921e5a01dc07d197900c606c80be804b111c012401b84fa29da001c55d05ae014c001801b00821f1c00082b305de0ba406780308037000c2ae890b01320a6c024807f00aa025c04e801b107a0ff45dc401b85660292001c48112b21abc2ae82d700060c8400d890b053604942848507146a12ac3778a410d76194a00dc5d308ca12044ac83ef00a61fa41a98535003a158c53c40038006060c23a803b015a16b463d85d3059a12044ac83690aba01a402f80610036242c0578389095e285c518842b143101a61b4855d176223344d383831446289451884af09ba28ba01dc2cd0902157423a8183000600ec5d889a713d900ee03089ea8007000c00e401b95f22874499869f14ca00ec00d8b0e80c3053c03a814d0c7a2a5c55b8af9113a2224056405f8606261c03a863c80bb16fc663815d0b76155c22f405b844e199a02bc79b05ba1ec2009ccbd198e07a40094007800e03ba027c00713510136003806c8093001c05a4045800e21e201fc00714a500de00386248063001c2304021800e131a00ec0070cb9006e003823a802f006c007801709ee013c00081f305aa1944058401b801e005c02780010a66038c0168031092e07640f7825300f2030c07b801d081e20545eb801b1092053c064401d87622f9c39a4017800228345f9800f03d2000407180170f060cbc252801d07f2008401b844b00be05d44ec803f008a0df4512804904d208cc17b82f100c219543d64049800e0f14500822d141e03b412482ed11160a444ea80b713d90116252822d145201145a3403f995200fa022c4a5000e17c41088b5c807f09840ee820503e6030416a8882806f003c0f4817511f21e2a010c001001e1e0c252801d07f2038c5098b6f06fa2dc200ec0070002003c3c184a5002e2fcc022855d090202d4055846d04ee0ff413f80f903aa08ba00dc0070d2e07cc26c81d90d11005e000801b002e00741a08068801f0004008800f0042016419d86eb0245) (ReplayFast.packedGroup 4 0x17e2000400480030fca000400a80c50fd1000e0008007000a1ec400684750005001600087cb0002001400480990fd10016000800d000a002c3ed8407002615140048015003a267c3f281750e42004416a86e311b608a404085bb064225f4306800f0cb21444282850f073e1fa452089830531005600087ca802700040ba811310920aa2008c00104621e6a007c60d173a28ac5fa400d8002026c390817500021f2c00687e9001e1e6c00482d50a8618640c1804f0fca004417c82f300261fac26e808d03fa2bbc5918b4d038613a426c8b4906d20ccc31483891676280c5888b428027150c4da84931306004a008c0150021004e0bb841b02560cb41df807b0025005600080090dc600343f487cb0926260c16a8543009e1f9420a8a0d074a0aa4296802b008e17b40318299151a0efc009c0f300890046000800905aa1fac0468038801f08c4006c00100120b5437187b100161f6c003817505521f2c3f4804f02f202843f28415007a017416d80570aa61d9a005c0010fd228343e5400980021d4a003c0010135000e00087e5000a1c8415e879b02ea021c3ed80290ea500060018bf3000e000c000800d0006002400085a700061a6c2a18007000220a460680b88013001c001800b00520022005ccd30c5a16f400180010b4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23126 : (runProg 6 (evenMask 217) (s23126,get4 s23126 0) p23126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h54 h55 h56 h63 h64 h76 h80 h84 h90 h96 h107 h108 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s23126 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5976,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z6816 u52 52),Z943,Z943⟩,(R Z2081 u120 120),Z3713⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6190,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z7073 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2488,(R Z4286 u90 90)⟩,⟨⟨(R u1 Z398 1),Z6404,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z7491 u28 28),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,(R u121 Z2955 121),(R (R Z4975 u53 53) u117 117)⟩,⟨⟨Z651,(R Z6614 u108 108),Z651,Z651⟩,⟨(R Z1844 u52 52),(R Z7810 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3375,(R Z5425 u50 50)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6012,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),(R Z6865 u108 108),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2151,Z3789⟩,⟨⟨Z292,Z6252,Z292,Z292⟩,⟨Z1375,(R Z7173 u80 80),Z1375,Z1375⟩,Z2590,(R (R Z4353 u53 53) u117 117)⟩,⟨⟨(R u76 Z470 76),(R Z6442 u52 52),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1712,(R Z7584 u108 108),Z1712,Z1712⟩,(R u57 Z3022 57),(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z6668 u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1893 u38 38),Z3443,(R (R (R Z5538 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),Z6918,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R u107 Z2240 107) u108 108),Z3881⟩,⟨⟨(R u71 Z321 71),(R (R Z6310 u28 28) u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1487,(R (R Z7292 u52 52) u55 55),Z1487,Z1487⟩,Z2655,Z4506⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6506,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1758,(R Z7616 u52 52),Z1758,Z1758⟩,(R Z3121 u108 108),(R Z5285 u22 22)⟩,⟨⟨(R Z754 u80 80),Z6715,(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R Z1976 u110 110) u118 118),Z3568,(R (R (R Z5728 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6124,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6992 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2345 u110 110),(R Z4196 u22 22)⟩,⟨⟨(R u7 Z338 7),Z6356,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1574 u32 32),(R (R Z7358 u28 28) u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4715 u53 53) u117 117)⟩,⟨⟨Z609,(R Z6550 u28 28),Z609,Z609⟩,⟨Z1803,(R (R Z7732 u52 52) u55 55),Z1803,Z1803⟩,Z3319,(R Z5361 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z6775 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2022 71),Z3641,(R (R Z5833 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5986,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z6832,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2091 57),Z3727⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6204,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7116 u52 52),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2504 u80 80) u110 110),(R Z4306 u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z6412 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),Z7515,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2959 121),(R (R (R Z5008 u38 38) u53 53) u117 117)⟩,⟨⟨Z657,(R Z6626 u55 55),Z657,Z657⟩,⟨Z1850,(R (R Z7828 u52 52) u108 108),Z1850,Z1850⟩,Z3384,(R Z5456 u38 38)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6024 u52 52),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R Z6876 u52 52),Z1070,Z1070⟩,(R (R Z2162 u46 46) u58 58),Z3854⟩,⟨⟨Z296,Z6268,Z296,Z296⟩,⟨Z1389,Z7181,Z1389,Z1389⟩,(R Z2608 u118 118),Z4382⟩,⟨⟨(R u76 Z481 76),Z6464,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1741,(R Z7590 u28 28),Z1741,Z1741⟩,(R u121 Z3046 121),(R (R (R Z5218 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z6682 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1919,Z3469,(R Z5560 u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),Z6923,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2256,(R Z3907 u22 22)⟩,⟨⟨(R u71 Z326 71),(R Z6320 u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1497,(R (R Z7297 u28 28) u80 80),Z1497,Z1497⟩,Z2661,(R Z4546 u38 38)⟩,⟨⟨(R u76 Z574 76),Z6514,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1762,(R Z7626 u55 55),Z1762,Z1762⟩,(R u126 Z3199 126),(R (R (R Z5294 u22 22) u53 53) u117 117)⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z6720,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,(R u7 Z1986 7),Z3575,(R (R (R Z5743 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R (R Z7032 u52 52) u108 108),Z1182,Z1182⟩,(R Z2423 u43 43),(R Z4224 u22 22)⟩,⟨⟨(R u7 Z342 7),(R Z6364 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1585 96),(R (R Z7413 u28 28) u80 80),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4933 u22 22) u53 53) u117 117)⟩,⟨⟨Z621,(R (R Z6562 u28 28) u52 52),Z621,Z621⟩,⟨Z1818,(R (R Z7750 u28 28) u108 108),Z1818,Z1818⟩,Z3328,(R (R (R Z5378 u53 53) u90 90) u117 117)⟩,⟨⟨Z864,(R Z6782 u80 80),Z864,Z864⟩,(R u56 Z2047 56),Z3647,(R (R (R Z5858 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5996,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z976 20),(R Z6841 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u121 Z2117 121),Z3737⟩,⟨⟨(R Z269 u38 38),(R Z6220 u108 108),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1358,(R (R Z7135 u28 28) u52 52),Z1358,Z1358⟩,(R u57 Z2522 57),(R Z4326 u38 38)⟩,⟨⟨Z436,Z6422,Z436,Z436⟩,⟨(R u65 Z1692 65),Z7547,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2963 121),(R Z5030 u50 50)⟩,⟨⟨Z683,(R Z6638 u108 108),Z683,Z683⟩,⟨Z1857,(R (R Z7844 u52 52) u108 108),Z1857,Z1857⟩,Z3412,(R Z5482 u50 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6036,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),Z6884,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R Z2187 u110 110),Z3861⟩,⟨⟨(R u7 Z306 7),(R Z6288 u52 52),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1393,(R Z7223 u108 108),Z1393,Z1393⟩,(R (R Z2635 u52 52) u55 55),Z4396⟩,⟨⟨(R Z514 u12 12),(R Z6480 u108 108),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1749,(R Z7594 u28 28),Z1749,Z1749⟩,(R u121 (R u107 Z3060 107) 121),(R Z5256 u22 22)⟩,⟨⟨(R u7 Z723 7),(R Z6690 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1923 u117 117),Z3501,(R (R Z5582 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6098 u55 55),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z6933 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z4068⟩,⟨⟨(R u71 Z330 71),(R (R Z6334 u80 80) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1535 126),Z7307,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2695,(R (R Z4576 u53 53) u117 117)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z6526 u52 52),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1787 u43 43),(R (R Z7650 u28 28) u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R (R (R Z5303 u22 22) u53 53) u117 117)⟩,⟨⟨(R u1 Z817 1),Z6751,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2007 71),Z3593,(R Z5768 u50 50)⟩⟩,⟨⟨⟨Z141,(R Z6168 u55 55),Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z7051 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2438 107),(R Z4254 u90 90)⟩,⟨⟨(R u71 Z363 71),Z6374,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1637 96),(R (R Z7442 u52 52) u80 80),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u57 Z2947 57),Z4952⟩,⟨⟨Z632,Z6576,Z632,Z632⟩,⟨Z1823,(R (R (R Z7764 u28 28) u52 52) u108 108),Z1823,Z1823⟩,Z3341,(R (R Z5397 u50 50) u90 90)⟩,⟨⟨Z909,Z6799,Z909,Z909⟩,Z2067,Z3661,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z6857,Z1023,Z1023⟩,(R u121 (R u107 Z2125 107) 121),Z3760⟩,⟨⟨Z288,(R Z6232 u55 55),Z288,Z288⟩,⟨Z1369,Z7153,Z1369,Z1369⟩,(R u121 Z2547 121),Z4342⟩,⟨⟨Z459,Z6430,Z459,Z459⟩,⟨(R u65 Z1700 65),(R (R Z7566 u52 52) u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z2997 121) 126),Z5040⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z6650 u55 55),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,Z1867,Z3425,(R Z5497 u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6050,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z6892,Z1114,Z1114⟩,(R (R u107 Z2236 107) u108 108),Z3866⟩,⟨⟨(R u7 Z317 7),(R Z6300 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,(R Z7276 u52 52),Z1447,Z1447⟩,Z2647,Z4416⟩,⟨⟨(R u76 Z522 76),(R Z6494 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1754,(R Z7608 u108 108),Z1754,Z1754⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5270 u22 22)⟩,⟨⟨(R u71 Z746 71),(R Z6704 u52 52),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1963,Z3521,(R (R Z5689 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6108,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R Z6961 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,(R Z4100 u50 50)⟩,⟨⟨Z334,(R (R Z6342 u52 52) u80 80),Z334,Z334⟩,⟨(R u126 Z1546 126),(R Z7341 u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2717 u84 84) u120 120),Z4666⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z6536 u28 28),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R Z1791 u43 43),(R Z7708 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z3302 126),(R (R (R Z5336 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6766,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),Z3620,(R (R Z5779 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6180,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1274 121),Z7059,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2461,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z370 71),Z6392,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1650 96),(R (R Z7466 u52 52) u80 80),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u121 Z2951 121),Z4967⟩,⟨⟨Z646,Z6592,Z646,Z646⟩,⟨Z1831,(R Z7780 u52 52),Z1831,Z1831⟩,Z3355,(R (R Z5406 u50 50) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6807,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2077 u120 120),Z3692,Z5968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5978,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z6817 u55 55),Z958,Z958⟩,(R Z2082 u120 120),Z3715⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z6192,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1282 u90 90),Z7090,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2501 u108 108) u110 110),(R Z4296 u90 90)⟩,⟨⟨(R u65 Z415 65),Z6406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z7494,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,(R u121 Z2956 121),Z4995⟩,⟨⟨Z652,(R Z6616 u108 108),Z652,Z652⟩,⟨Z1845,(R (R Z7813 u52 52) u108 108),Z1845,Z1845⟩,Z3376,(R (R Z5427 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6014 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,(R Z6867 u52 52),Z1050,Z1050⟩,(R (R Z2157 u46 46) u58 58),Z3823⟩,⟨⟨Z293,(R Z6256 u28 28),Z293,Z293⟩,⟨Z1376,Z7174,Z1376,Z1376⟩,Z2596,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨Z473,(R Z6448 u55 55),Z473,Z473⟩,⟨(R Z1734 u38 38),(R Z7587 u55 55),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5200 u22 22) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z6672 u55 55),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1898,Z3445,(R Z5545 u50 50)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u118 118),Z6919,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u107 Z2241 107),Z3882⟩,⟨⟨(R u71 Z322 71),(R (R Z6312 u28 28) u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1490,(R Z7293 u80 80),Z1490,Z1490⟩,Z2656,(R Z4524 u38 38)⟩,⟨⟨(R u107 Z532 107),Z6508,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1759,(R Z7617 u55 55),Z1759,Z1759⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5286 u22 22) u50 50)⟩,⟨⟨Z773,(R Z6716 u80 80),Z773,Z773⟩,Z1977,Z3570,(R (R (R Z5734 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6126,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z6999 u28 28) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2346 u110 110),(R Z4200 u22 22)⟩,⟨⟨(R u7 Z339 7),Z6358,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1580 96),(R (R Z7360 u28 28) u52 52),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4716 u53 53) u117 117)⟩,⟨⟨Z615,(R Z6552 u28 28),Z615,Z615⟩,⟨(R u107 Z1805 107),(R (R Z7737 u28 28) u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3321,(R (R Z5365 u38 38) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6777 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2023 71),Z3642,(R (R (R Z5839 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5988,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z6833,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u57 Z2093 57),Z3729⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6208,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7126 u52 52),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),Z4316⟩,⟨⟨(R u65 Z424 65),Z6416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),(R Z7518 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2960 121),(R Z5015 u50 50)⟩,⟨⟨Z663,(R Z6628 u55 55),Z663,Z663⟩,⟨Z1851,(R (R Z7832 u52 52) u55 55),Z1851,Z1851⟩,Z3385,(R (R (R Z5460 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6026 u55 55),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z6877 u55 55),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2171,Z3858⟩,⟨⟨Z298,Z6272,Z298,Z298⟩,⟨Z1390,(R Z7184 u108 108),Z1390,Z1390⟩,(R Z2611 u118 118),Z4384⟩,⟨⟨Z484,Z6468,Z484,Z484⟩,⟨Z1743,(R Z7591 u28 28),Z1743,Z1743⟩,(R u121 (R u107 Z3047 107) 121),(R (R (R Z5231 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z6684 u52 52),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1920 u117 117),Z3470,(R (R Z5562 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z6928 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2259,(R Z4056 u22 22)⟩,⟨⟨(R u71 Z327 71),(R Z6328 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1498,(R Z7298 u80 80),Z1498,Z1498⟩,Z2663,Z4562⟩,⟨⟨(R u76 Z575 76),Z6516,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1763,(R (R Z7628 u52 52) u108 108),Z1763,Z1763⟩,(R u126 Z3200 126),(R Z5296 u22 22)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z6729 u52 52),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R u7 Z1990 7),Z3579,(R (R (R Z5748 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z1210 96),(R (R Z7036 u52 52) u55 55),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u107 Z2428 107),(R Z4228 u22 22)⟩,⟨⟨(R u7 Z343 7),Z6366,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1605 u127 127),(R (R Z7419 u80 80) u108 108),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z2940 57),(R Z4945 u90 90)⟩,⟨⟨Z625,(R (R Z6566 u28 28) u55 55),Z625,Z625⟩,⟨Z1819,(R (R Z7752 u28 28) u52 52),Z1819,Z1819⟩,Z3333,(R Z5380 u90 90)⟩,⟨⟨(R u20 Z866 20),(R Z6785 u80 80),(R u20 Z866 20),(R u20 Z866 20)⟩,(R Z2052 u38 38),Z3651,(R (R Z5864 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R (R Z6846 u28 28) u52 52),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u121 Z2119 121),Z3752⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6224,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1363 u28 28),(R Z7143 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2535 121),(R Z4328 u38 38)⟩,⟨⟨Z440,Z6424,Z440,Z440⟩,⟨(R u65 Z1694 65),(R Z7548 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2964 121),(R (R Z5032 u53 53) u117 117)⟩,⟨⟨Z684,Z6644,Z684,Z684⟩,⟨Z1860,(R (R Z7848 u52 52) u55 55),Z1860,Z1860⟩,Z3413,(R Z5488 u50 50)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6040,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z6886 u80 80),Z1103,Z1103⟩,(R (R Z2188 u108 108) u110 110),Z3862⟩,⟨⟨(R u7 Z312 7),(R Z6292 u55 55),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z7246 u52 52),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,Z2642,Z4402⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6484,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1750,(R (R Z7595 u28 28) u52 52),Z1750,Z1750⟩,Z3071,(R (R Z5260 u22 22) u38 38)⟩,⟨⟨(R u7 Z725 7),(R (R Z6694 u52 52) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1951,Z3503,(R (R (R Z5659 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6100 u55 55),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z6934 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2316 u46 46) u61 61),Z4084⟩,⟨⟨(R u71 Z331 71),(R (R Z6336 u80 80) u108 108),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1536 126),Z7321,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2706,Z4582⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z6528 u52 52),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1788,(R Z7659 u55 55),Z1788,Z1788⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R (R Z5308 u22 22) u53 53) u117 117)⟩,⟨⟨(R u1 Z823 1),Z6753,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2010 71),Z3609,(R (R Z5770 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6172,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1242 57),Z7055,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2451 u127 127),(R Z4256 u90 90)⟩,⟨⟨(R u71 Z364 71),Z6376,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1639 96),(R (R Z7444 u28 28) u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4955 u38 38)⟩,⟨⟨Z635,Z6580,Z635,Z635⟩,⟨Z1825,(R (R Z7766 u28 28) u52 52),Z1825,Z1825⟩,Z3351,(R (R (R Z5399 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6800,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2069,Z3663,Z5962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,(R Z6859 u108 108),Z1034,Z1034⟩,(R u121 Z2126 121),Z3762⟩,⟨⟨Z289,(R Z6236 u80 80),Z289,Z289⟩,⟨Z1370,(R Z7165 u52 52),Z1370,Z1370⟩,(R u121 Z2548 121),Z4344⟩,⟨⟨Z460,Z6432,Z460,Z460⟩,⟨(R u65 Z1701 65),(R Z7568 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3018,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R Z703 u110 110),(R Z6652 u55 55),(R Z703 u110 110),(R Z703 u110 110)⟩,(R Z1868 u108 108),Z3427,(R (R Z5504 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6052,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,Z6901,Z1119,Z1119⟩,(R (R u107 Z2237 107) u108 108),Z3868⟩,⟨⟨(R u71 Z318 71),(R Z6304 u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z7281 u52 52),Z1461,Z1461⟩,Z2649,(R Z4470 u38 38)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6500,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1755,(R Z7611 u55 55),Z1755,Z1755⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5271 u22 22) u50 50)⟩,⟨⟨(R u71 Z748 71),(R Z6708 u55 55),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1971 u110 110) u118 118),Z3563,(R (R (R Z5694 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6112 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),Z6965,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2339,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u7 Z335 7),(R (R Z6348 u55 55) u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R Z7351 u52 52),Z1553,Z1553⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z6538 u28 28),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u107 Z1793 107),(R Z7714 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u126 (R u96 Z3303 96) 126),(R Z5353 u90 90)⟩,⟨⟨(R u65 Z847 65),Z6768,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),Z3632,(R (R Z5784 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,Z6182,Z194,Z194⟩,⟨(R u121 Z1276 121),(R Z7064 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2463,(R (R Z4270 u38 38) u90 90)⟩,⟨⟨Z387,(R Z6394 u52 52),Z387,Z387⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z7472 u52 52) u80 80),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,(R u121 Z2952 121),(R Z4968 u38 38)⟩,⟨⟨Z647,(R Z6596 u52 52),Z647,Z647⟩,⟨Z1833,(R Z7799 u108 108),Z1833,Z1833⟩,Z3359,(R (R (R Z5413 u53 53) u90 90) u117 117)⟩,⟨⟨Z917,(R Z6808 u28 28),Z917,Z917⟩,Z2078,Z3696,(R Z5970 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5980,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z6829 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2083,Z3725⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6196 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7097 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z418 65),Z6408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z7497 u108 108),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,(R u121 Z2957 121),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨Z653,(R Z6622 u52 52),Z653,Z653⟩,⟨Z1847,(R Z7823 u108 108),Z1847,Z1847⟩,Z3380,Z5447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6020,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R Z6872 u52 52),Z1051,Z1051⟩,(R (R Z2159 u46 46) u58 58),Z3830⟩,⟨⟨Z294,Z6260,Z294,Z294⟩,⟨Z1384,(R Z7178 u28 28),Z1384,Z1384⟩,Z2602,Z4362⟩,⟨⟨(R u76 Z477 76),Z6452,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7588 u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6678,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1899,Z3452,(R (R Z5547 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6072,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z6920,Z1129,Z1129⟩,Z2253,Z3883⟩,⟨⟨(R u71 Z324 71),(R Z6316 u80 80),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1495,(R Z7294 u80 80),Z1495,Z1495⟩,Z2658,(R Z4534 u38 38)⟩,⟨⟨(R u107 Z535 107),Z6510,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1760,(R Z7623 u108 108),Z1760,Z1760⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5288 u22 22) u53 53) u117 117)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6717,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R u7 Z1981 7),Z3572,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6130 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7014 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R u7 Z340 7),Z6360,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1581 96),(R Z7381 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2876 u120 120) u127 127),(R Z4929 u22 22)⟩,⟨⟨Z618,(R (R Z6554 u28 28) u108 108),Z618,Z618⟩,⟨(R u107 Z1808 107),(R (R Z7739 u28 28) u52 52),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3322,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z6779 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2024,Z3644,(R (R Z5848 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5990 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R Z6835 u108 108),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u121 (R u107 Z2112 107) 121),Z3733⟩,⟨⟨Z247,Z6212,Z247,Z247⟩,⟨Z1341,(R Z7132 u28 28),Z1341,Z1341⟩,Z2507,Z4322⟩,⟨⟨(R u65 Z428 65),Z6418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R (R Z7529 u28 28) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2961 121),(R (R Z5017 u53 53) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6632,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1854,(R Z7835 u52 52),Z1854,Z1854⟩,Z3386,(R Z5467 u50 50)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6028 u55 55),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R (R Z6879 u52 52) u108 108),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R Z2183 u108 108) u110 110),Z3859⟩,⟨⟨(R u7 Z304 7),Z6276,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,(R Z7186 u52 52),Z1391,Z1391⟩,(R Z2612 u118 118),Z4390⟩,⟨⟨(R Z491 u90 90),Z6472,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1744,(R Z7592 u28 28),Z1744,Z1744⟩,(R u121 (R u107 Z3058 107) 121),(R Z5248 u22 22)⟩,⟨⟨(R u7 Z720 7),(R Z6686 u55 55),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1921 u117 117),Z3471,(R (R Z5568 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z6930 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2264 u12 12) u43 43),(R Z4060 u90 90)⟩,⟨⟨(R u71 Z328 71),(R Z6330 u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1499,(R (R Z7303 u80 80) u108 108),Z1499,Z1499⟩,Z2665,Z4570⟩,⟨⟨(R u76 Z580 76),(R Z6518 u108 108),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1764,(R (R Z7632 u52 52) u55 55),Z1764,Z1764⟩,(R u126 Z3203 126),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z6748,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,(R u7 Z1992 7),Z3589,(R Z5762 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6162 u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1222 96),Z7037,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u107 Z2432 107),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z344 7),Z6368,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1633 96),(R (R Z7421 u52 52) u80 80),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u57 Z2941 57),(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨Z628,(R (R Z6568 u28 28) u55 55),Z628,Z628⟩,⟨Z1820,(R (R Z7757 u28 28) u52 52),Z1820,Z1820⟩,Z3337,(R (R Z5391 u50 50) u90 90)⟩,⟨⟨(R u20 Z878 20),(R (R Z6791 u52 52) u80 80),(R u20 Z878 20),(R u20 Z878 20)⟩,Z2058,Z3656,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z6854 u52 52),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R u121 (R u107 Z2121 107) 121),Z3754⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z6226 u52 52),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1364 u28 28),Z7147,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2541 121),Z4332⟩,⟨⟨Z446,Z6426,Z446,Z446⟩,⟨(R u65 Z1695 65),(R Z7550 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5036 u50 50)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z6646 u52 52),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1863,(R (R (R Z7851 u52 52) u55 55) u108 108),Z1863,Z1863⟩,Z3415,(R (R Z5490 u53 53) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z6044 u80 80),Z35,Z35⟩,⟨Z1105,Z6889,Z1105,Z1105⟩,(R u107 Z2230 107),Z3863⟩,⟨⟨(R u7 Z315 7),(R Z6294 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1427 96),(R (R Z7255 u28 28) u52 52),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2645,(R (R Z4406 u53 53) u117 117)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z6488 u52 52),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1752,(R (R Z7596 u28 28) u55 55),Z1752,Z1752⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z6700 u55 55) u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1954,Z3512,Z5665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6102,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z6937 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2318 u46 46) u61 61),Z4092⟩,⟨⟨(R u71 Z332 71),(R Z6338 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z7322 u28 28),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R Z2714 u84 84) u120 120),Z4624⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z6530 u55 55),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R Z1789 u43 43),(R (R Z7695 u28 28) u52 52),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z5313 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z6762 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),Z3610,(R (R (R Z5775 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6176 u80 80),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u57 Z1245 57),Z7056,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2454,(R Z4258 u90 90)⟩,⟨⟨(R u71 Z366 71),Z6380,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1641 96),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u121 Z2949 121),(R Z4960 u50 50)⟩,⟨⟨Z641,Z6584,Z641,Z641⟩,⟨Z1827,(R (R Z7767 u28 28) u55 55),Z1827,Z1827⟩,Z3352,(R Z5401 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6802 u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2071,Z3689,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6008,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R Z6861 u52 52),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u121 Z2128 121),Z3763⟩,⟨⟨Z290,Z6244,Z290,Z290⟩,⟨Z1372,(R (R Z7168 u52 52) u108 108),Z1372,Z1372⟩,(R Z2556 u117 117),Z4350⟩,⟨⟨(R Z462 u12 12),(R Z6434 u108 108),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1704 65),(R Z7578 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 (R u57 Z3019 57) 63),(R Z5045 u50 50)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6656,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R Z1869 u108 108),Z3430,Z5524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),(R Z6902 u80 80),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R u107 Z2238 107) u108 108),Z3875⟩,⟨⟨(R u71 Z319 71),(R Z6306 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7285 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2651,(R Z4490 u50 50)⟩,⟨⟨(R u76 Z525 76),Z6502,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1756,Z7613,Z1756,Z1756⟩,(R Z3118 u108 108),(R (R (R Z5273 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R Z6710 u52 52) u55 55),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1974 u110 110) u118 118),Z3564,(R (R Z5703 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6118,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z6969 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2342 u110 110),Z4116⟩,⟨⟨(R u7 Z336 7),Z6350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1566 63),(R Z7353 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4702⟩,⟨⟨Z599,(R Z6544 u28 28),Z599,Z599⟩,⟨(R u107 Z1796 107),(R Z7725 u52 52),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u126 (R u96 Z3306 96) 126),(R Z5356 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z6769 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),Z3633,(R (R Z5819 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6184,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z7070 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2472,(R Z4274 u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z6398 u55 55),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1654 96),(R (R (R Z7484 u52 52) u80 80) u108 108),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u121 Z2953 121),Z4971⟩,⟨⟨Z649,(R Z6600 u55 55),Z649,Z649⟩,⟨Z1836,(R Z7801 u52 52),Z1836,Z1836⟩,Z3372,Z5421⟩,⟨⟨(R u20 Z926 20),Z6811,(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z2079 u120 120),Z3708,(R Z5972 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5984,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),Z6830,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2089 57),Z3726⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6200,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7102,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z421 65),(R Z6410 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1659,(R Z7512 u28 28),Z1659,Z1659⟩,(R u121 Z2958 121),Z5000⟩,⟨⟨Z654,(R Z6624 u52 52),Z654,Z654⟩,⟨Z1848,(R Z7825 u52 52),Z1848,Z1848⟩,Z3382,(R (R Z5450 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6022 u52 52),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,(R Z6874 u108 108),Z1054,Z1054⟩,(R (R Z2161 u46 46) u58 58),Z3835⟩,⟨⟨Z295,Z6264,Z295,Z295⟩,⟨Z1388,Z7179,Z1388,Z1388⟩,(R Z2607 u118 118),Z4364⟩,⟨⟨(R u76 Z479 76),Z6460,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z7589 u28 28),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u57 Z3033 57),(R Z5214 u22 22)⟩,⟨⟨(R u7 Z714 7),Z6680,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1902,Z3454,Z5559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6076,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z6922 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2254,Z3886⟩,⟨⟨(R u71 Z325 71),(R Z6318 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1496,(R Z7295 u80 80),Z1496,Z1496⟩,Z2660,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u107 Z538 107),Z6512,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1761,(R Z7625 u52 52),Z1761,Z1761⟩,(R u126 Z3195 126),(R (R Z5292 u22 22) u50 50)⟩,⟨⟨(R Z780 u12 12),Z6718,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1984 7),Z3574,(R (R Z5741 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6132 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1177,(R Z7020 u52 52),Z1177,Z1177⟩,(R u63 Z2404 63),(R Z4216 u22 22)⟩,⟨⟨(R u7 Z341 7),(R Z6362 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1582 96),(R (R Z7393 u52 52) u108 108),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4931 u22 22) u50 50)⟩,⟨⟨Z620,(R Z6560 u28 28),Z620,Z620⟩,⟨Z1814,(R (R Z7746 u28 28) u52 52),Z1814,Z1814⟩,Z3323,(R Z5375 u90 90)⟩,⟨⟨Z859,(R Z6780 u80 80),Z859,Z859⟩,Z2030,Z3645,(R (R (R Z5853 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5992 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z6837 u52 52),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u121 Z2115 121),Z3735⟩,⟨⟨(R Z268 u22 22),Z6216,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1353,(R (R Z7133 u28 28) u108 108),Z1353,Z1353⟩,(R u57 Z2521 57),Z4324⟩,⟨⟨(R u65 Z431 65),Z6420,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z7544 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2962 121),Z5029⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6636,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1856,(R (R Z7842 u52 52) u55 55),Z1856,Z1856⟩,Z3390,(R (R Z5469 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6032,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R (R Z6883 u52 52) u55 55),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R (R Z2185 u108 108) u110 110),Z3860⟩,⟨⟨(R u7 Z305 7),Z6284,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1392,(R Z7217 u28 28),Z1392,Z1392⟩,Z2613,Z4392⟩,⟨⟨Z493,Z6476,Z493,Z493⟩,⟨Z1746,(R (R Z7593 u28 28) u108 108),Z1746,Z1746⟩,(R u121 Z3059 121),(R (R (R Z5254 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z6688 u55 55),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1922 u117 117),Z3472,(R (R (R Z5573 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6094 u52 52),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z6932 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z4064⟩,⟨⟨(R u71 Z329 71),(R Z6332 u80 80),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z7305 u52 52) u80 80),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z2694,(R (R Z4575 u53 53) u117 117)⟩,⟨⟨(R u76 Z586 76),Z6524,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1765,(R (R Z7648 u28 28) u108 108),Z1765,Z1765⟩,(R u126 Z3206 126),(R (R Z5301 u22 22) u50 50)⟩,⟨⟨Z811,Z6750,Z811,Z811⟩,(R u7 Z1995 7),Z3591,(R (R Z5764 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6164 u52 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7038 u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u107 Z2434 107),(R Z4248 u22 22)⟩,⟨⟨(R u71 Z361 71),Z6370,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1634 96),(R (R Z7422 u55 55) u80 80),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u57 Z2946 57),(R Z4950 u90 90)⟩,⟨⟨Z631,Z6572,Z631,Z631⟩,⟨Z1822,(R (R Z7761 u28 28) u52 52),Z1822,Z1822⟩,Z3339,(R (R (R Z5393 u53 53) u90 90) u117 117)⟩,⟨⟨Z897,(R Z6796 u28 28),Z897,Z897⟩,Z2061,Z3658,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6856,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,(R u121 (R u107 Z2123 107) 121),Z3759⟩,⟨⟨Z287,(R Z6228 u52 52),Z287,Z287⟩,⟨(R Z1365 u28 28),(R Z7150 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2542 121),Z4340⟩,⟨⟨Z450,Z6428,Z450,Z450⟩,⟨(R u65 Z1698 65),(R Z7557 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6648 u52 52),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R Z1866 u108 108),Z3422,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R Z6891 u28 28),Z1108,Z1108⟩,(R u107 Z2233 107),Z3864⟩,⟨⟨(R u7 Z316 7),(R Z6296 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z7270 u52 52),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,Z2646,(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R Z519 u43 43),(R Z6492 u55 55),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1753,Z7605,Z1753,Z1753⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5269 u22 22)⟩,⟨⟨(R u71 Z745 71),(R Z6702 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1957,Z3519,(R (R Z5668 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R (R Z6944 u52 52) u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2320 u46 46) u61 61),Z4096⟩,⟨⟨(R u71 Z333 71),(R Z6340 u80 80),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z7330 u52 52),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z6532 u55 55),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1790 u43 43),Z7705,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5323 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6764 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),Z3613,(R Z5777 u50 50)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6178,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u57 Z1248 57),(R Z7058 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2459,(R Z4260 u90 90)⟩,⟨⟨(R u71 Z367 71),Z6382,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1643 96),(R (R Z7459 u52 52) u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u121 Z2950 121),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨Z644,(R Z6588 u108 108),Z644,Z644⟩,⟨Z1829,(R (R (R Z7768 u28 28) u52 52) u55 55),Z1829,Z1829⟩,Z3353,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6806,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2074,Z3691,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6010,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1047 u22 22) u53 53),Z6864,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,Z2136,Z3784⟩,⟨⟨Z291,Z6248,Z291,Z291⟩,⟨Z1373,(R (R Z7172 u52 52) u55 55),Z1373,Z1373⟩,Z2589,Z4352⟩,⟨⟨(R u76 Z467 76),Z6440,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1706,Z7581,Z1706,Z1706⟩,(R u57 Z3020 57),(R (R Z5047 u53 53) u117 117)⟩,⟨⟨Z705,Z6664,Z705,Z705⟩,Z1871,Z3441,(R (R Z5528 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6058,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),(R Z6915 u52 52),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R u107 Z2239 107) u108 108),Z3880⟩,⟨⟨(R u71 Z320 71),(R Z6308 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7288 u52 52) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2652,Z4494⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z6504,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1757,(R Z7614 u108 108),Z1757,Z1757⟩,(R Z3120 u108 108),(R Z5275 u22 22)⟩,⟨⟨(R u71 Z751 71),(R (R Z6712 u52 52) u55 55),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1975 u110 110) u118 118),Z3566,(R (R (R Z5713 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,Z6120,Z88,Z88⟩,⟨(R u71 Z1171 71),(R Z6990 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2344 u110 110),(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u7 Z337 7),Z6352,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1571 63),(R Z7355 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4704⟩,⟨⟨Z606,(R Z6548 u28 28),Z606,Z606⟩,⟨(R u107 Z1799 107),(R (R Z7728 u52 52) u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z3318,(R (R (R Z5359 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z851 65),Z6770,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2021 71),Z3635,(R (R (R Z5824 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6188,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z7072 u28 28) u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2475 u46 46) u64 64),(R Z4284 u90 90)⟩,⟨⟨(R u1 Z392 1),(R Z6400 u55 55),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R (R Z7488 u52 52) u55 55) u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,(R u121 Z2954 121),(R Z4973 u50 50)⟩,⟨⟨Z650,Z6602,Z650,Z650⟩,⟨(R Z1839 u52 52),(R Z7808 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3373,Z5423⟩,⟨⟨Z928,(R Z6814 u108 108),Z928,Z928⟩,(R Z2080 u120 120),Z3710,Z5974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23126 ok23126)
