import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 7674521155976508391444) (lf 57349)) (node (lf 125905692565667) (lf 13422362678) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459298954) (lf 981886980462428218) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056439) (lf 138003608223776) (lf 2056439) (lf 2056439))) (node (node (lf 9740205143287027277830) (lf 16643981319) (lf 90162369658906) (lf 9740205143287027277830)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (node (lf 5704933397) (lf 1144024264971468872) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884832141406) (lf 101166881923120) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 11879456905) (lf 123154362876000) (lf 936849888703545382) (lf 11879456905)) (node (lf 69823350956087) (lf 139646432886836) (lf 69823350956087) (lf 69823350956087)) (node (lf 139652943790238) (lf 1103458883646619656) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293463) (lf 134706148016208) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 8560226107782356140102) (lf 50031738740763)) (node (lf 1026932878649893058) (lf 105558753935414) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394278) (lf 1103473178103300116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 1071965572092706824) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335429) (lf 10201686040) (lf 891794094777696276) (lf 1335429)) (node (lf 1035923583015338118) (lf 12483117114) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 9371864829330008408128) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 1130514568150859812) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 119855827861556) (lf 936856480001851418) (lf 42334217805837)) (node (lf 106114751766673) (lf 1144008871808237612) (lf 106114751766673) (lf 106114751766673)) (node (lf 696345) (lf 9371981929517390020684) (lf 696345) (lf 696345)) (node (lf 9408965512754617893054) (lf 1103509463866605616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1220629) (lf 702645110390882328) (lf 936849888971980842) (lf 1220629)) (node (lf 1144019871287689390) (lf 1008916274136809524) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6913040483) (lf 138001058430984) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 666607513386516488) (lf 3309861) (lf 3309861))) (node (node (lf 120956816359564) (lf 8043645193033766928412) (lf 120956816359564) (lf 120956816359564)) (node (lf 126457260597382) (lf 112157300195382) (lf 126457260597382) (lf 126457260597382)) (node (lf 136904835915977) (lf 138004682407956) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211609) (lf 7305577262904345001996) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483101701) (lf 85771235967004) (lf 7674737328758622568468) (lf 2483101701)) (node (lf 837764100167843978) (lf 125357748158536) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898083468) (lf 8486529200181396406336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 1103489671985922086) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 864793387331960839) (lf 127555697704992) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 900814489111822380) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 126450951569492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 1130514569895690302) (lf 3293443) (lf 3293443))) (node (node (lf 85772108734596) (lf 7379472332187444281368) (lf 130854635896894) (lf 85772108734596)) (node (lf 140750441922736) (lf 136347495596084) (lf 140750441922736) (lf 140750441922736)) (node (lf 13134604253569890156580) (lf 134706147426312) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211569) (lf 882780298318970888) (lf 3211569) (lf 3211569))) (node (node (lf 18143888220177) (lf 9150611967044938924060) (lf 18143888220177) (lf 18143888220177)) (node (lf 4899512329) (lf 1026943867054456886) (lf 4899512329) (lf 4899512329)) (node (lf 130307430383788) (lf 1103503964563554326) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408231) (lf 738667307118886924) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 13422911560) (lf 7305703369191469744150) (lf 13221666949)) (node (lf 97318390243469) (lf 868436) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 1035937872303784008) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089211) (lf 1103486373719425066) (lf 2089211) (lf 2089211))) (node (node (lf 1433759) (lf 1117004865827602439) (lf 7305703376888051138596) (lf 1433759)) (node (lf 136352328261784) (lf 1008900881645305900) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832738461) (lf 9150612004428334268512) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 1103496271203270726) (lf 3293453) (lf 3293453))) (node (node (lf 1677910025) (lf 10469408796) (lf 130857454469224) (lf 1677910025)) (node (lf 8338874188302428700867) (lf 1117019159478976564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335814) (lf 1103489670241091596) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3162431) (lf 7231916385199915925512) (lf 3162431) (lf 3162431))) (node (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747652) (lf 864793388674187322) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007735) (lf 134705744511002) (lf 1007735) (lf 1007735)) (node (lf 3359091) (lf 7305676342096147333132) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 3359103) (lf 101165002080276) (lf 548869)) (node (lf 1026915284114751620) (lf 15033172022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9371972912422530613306) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419))) (node (node (lf 7379382255801213173892) (lf 17046790270) (lf 104457765650458) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 16643981418) (lf 11745452199) (lf 11745452199)) (node (lf 680007) (lf 1144026463994544204) (lf 680007) (lf 680007)) (node (lf 141304358953183) (lf 882802292242808880) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1204243) (lf 1117015860944044043) (lf 7674701309857208188966) (lf 1204243)) (node (lf 69823216672799) (lf 900825483422728244) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 1130485978969063432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 130857453920360) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 837755296490635292) (lf 8560289160376162697290) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 1035933474257109046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 134702523645972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 1071971069650927624) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335431) (lf 83571944095768) (lf 7231862348601457147924) (lf 1335431)) (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1116998268757901376) (lf 121510062301381) (lf 121510062301381)) (node (lf 991351) (lf 1130525563267301412) (lf 991351) (lf 991351))) (node (node (lf 95117487743109) (lf 9329000500) (lf 936838887815544864) (lf 95117487743109)) (node (lf 864788446912544912) (lf 1008900880973873196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 991305) (lf 1026940568519524436) (lf 991305) (lf 991305)) (node (lf 17249018081) (lf 104465953628222) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801155093) (lf 10200989720) (lf 882806693846089776) (lf 46732801155093)) (node (lf 1144019321196232862) (lf 112155823800372) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181459523) (lf 1130511267736879112) (lf 7181459523) (lf 7181459523)) (node (lf 3260711) (lf 7305577260705321746440) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 900805693018800156) (lf 4228128799) (lf 4228128799)) (node (lf 4899528773) (lf 123151745450038) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542600) (lf 1103473178237517846) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440987) (lf 8559955859918876213260) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 11543830572) (lf 1071971070456234004) (lf 4630618117)) (node (lf 26941055131661) (lf 13690896460) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9371981922920320254016) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 1103492970520854566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385055) (lf 1116994970222804999) (lf 1044942872669356064) (lf 385055)) (node (lf 34638307680279) (lf 9371864818334892130348) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350219) (lf 1144050653250650196) (lf 122610379350219) (lf 122610379350219)) (node (lf 3482023) (lf 1103509464806129726) (lf 3482023) (lf 3482023))) (node (node (lf 87421443301523) (lf 83569997676568) (lf 999906881764573252) (lf 87421443301523)) (node (lf 5033730115) (lf 1035947767908483124) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 666609718919331852) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375413) (lf 6272631650169745866760) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293657) (lf 11543167020) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874249) (lf 1144037459110920246) (lf 57729796874249) (lf 57729796874249)) (node (lf 17047609518) (lf 16844587034) (lf 17047609518) (lf 17047609518)) (node (lf 3359083) (lf 855760899175350284) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 1138772) (lf 130854232965142) (lf 188423)) (node (lf 792728653582860428) (lf 126458467762266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329734800) (lf 8265123239698251857992) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105595) (lf 1130512369530224682) (lf 2105595) (lf 2105595))) (node (node (lf 2214731789) (lf 123151745449995) (lf 7305793448880598712356) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 9371972904725949218860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 1144037459111002208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 1103509465343000646) (lf 3244303) (lf 3244303))) (node (node (lf 2214797321) (lf 112160655638556) (lf 8191246185913173721150) (lf 2214797321)) (node (lf 55530505183301) (lf 1144050653250650164) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 1103496267310956556) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408193) (lf 936849886690279432) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 13422362676) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747592) (lf 8486367067296275890234) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007715) (lf 137999849668640) (lf 1007715) (lf 1007715)) (node (lf 3252619) (lf 8560081960708442816524) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 936830091722440724) (lf 548875)) (node (lf 1368103) (lf 16643981366) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 7527172407557188288576) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 1130500274499485732) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 1116987274916986924) (lf 882795691481792538) (lf 106507)) (node (lf 16040452263) (lf 864785690750517292) (lf 16040452263) (lf 16040452263)) (node (lf 974919) (lf 9371927886321861476428) (lf 974919) (lf 974919)) (node (lf 141304358756543) (lf 1103492971191943216) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3422773267) (lf 1117018061242564708) (lf 8191291208715307974694) (lf 3422773267)) (node (lf 106115691405487) (lf 1008911876090232884) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 1103472077786349576) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178785) (lf 630578716367486984) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1116978477548355612) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 109956800512054) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032807) (lf 1103490770289606676) (lf 8121032807) (lf 8121032807)) (node (lf 3178833) (lf 666609712812425228) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 10470121500) (lf 7674638249566820237332) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 125357211287616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 8486484164185122619456) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800631) (lf 1103475378334548006) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293049477) (lf 105562444922934) (lf 101166478606368) (lf 95118293049477)) (node (lf 3691421747) (lf 7084387488397454164012) (lf 3691421747) (lf 3691421747)) (node (lf 8120967253) (lf 1026943867054456916) (lf 8120967253) (lf 8120967253)) (node (lf 3162371) (lf 138003608961118) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 10201235480) (lf 8191210149419573297200) (lf 83418980840614172431630340)) (node (lf 175926223028256) (lf 112157300195380) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1103492968507588616) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7231799291609604079624) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1008892084881096732) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 136347495596086) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 1130500273559961622) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408225) (lf 738667307118837772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 425995) (lf 891795194289324054) (lf 9463472261)) (node (lf 1351106279510458380) (lf 126457528238156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465225) (lf 8043699260418551283784) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315284664) (lf 1130517866820010022) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187979) (lf 1008916276754251848) (lf 828753601907441700) (lf 1187979)) (node (lf 11437512784544503578646) (lf 94565114216492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967399051466) (lf 1026940568922259546) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227913) (lf 1103496271069052996) (lf 3227913) (lf 3227913))) (node (node (lf 86871620378758) (lf 9371846792941266337816) (lf 1044943977549987910) (lf 86871620378758)) (node (lf 13624713411) (lf 1035951066443415604) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 137998104789004) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 828753600028393480) (lf 3506485) (lf 3506485))) (node (node (lf 87046201075363972919820304) (lf 112161729380396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 110514274869385) (lf 1144039658134208566) (lf 110514274869385) (lf 110514274869385)) (node (lf 24696914000) (lf 93466340442138) (lf 24696914000) (lf 24696914000)) (node (lf 3539307) (lf 1044912086343483404) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 15033524320) (lf 7305793441184017317910) (lf 1237127)) (node (lf 1062946280693858444) (lf 125359358771296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1008916274808094792) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 1103503965905731626) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 9329000532) (lf 7674755351953225105444) (lf 3288473609)) (node (lf 137451705688242) (lf 9372062976718496792620) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862875) (lf 1144039658134257764) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 1103496271471706186) (lf 3178773) (lf 3178773))) (node (node (lf 101715094446217) (lf 125354795368476) (lf 8560181070686570725444) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 981886979388424246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 134706147459084) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 15033172020) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 7527172404258653405242) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 16443179040) (lf 811059) (lf 811059)) (node (lf 3449251) (lf 7305793435686459179020) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176487435) (lf 765693303332274196) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 12482936890) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 958565) (lf 1103489671851704356) (lf 958565) (lf 958565))) (node (node (lf 1155211) (lf 109960223064116) (lf 107764488110106) (lf 1155211)) (node (lf 4362477615) (lf 1008900880973856812) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422855913029654) (lf 8486529206778466173004) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 9445881521099734106334) (lf 936845487771353136) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161191059) (lf 136348770959466) (lf 7305703380186586021930) (lf 14161191059)) (node (lf 140200686117023) (lf 1144019866924613684) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564942032) (lf 1103478674856214536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326241) (lf 6493884492663606050824) (lf 3326241) (lf 3326241))) (node (node (lf 10537304204) (lf 8043618171436002656284) (lf 10537304204) (lf 10537304204)) (node (lf 127007083520195) (lf 112155823800374) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032777) (lf 936830094608564244) (lf 8121032777) (lf 8121032777)) (node (lf 3424597) (lf 6493920523659648335884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 85771235786780) (lf 130854232948756) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 139650862661696) (lf 102816082649251) (lf 102816082649251)) (node (lf 8117504253868195217548) (lf 8486511185782886891584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114800375) (lf 134702523793446) (lf 17114800375) (lf 17114800375))) (node (node (lf 6346382602072256233604) (lf 123154631229494) (lf 1044931877552914464) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 8120868889) (lf 1035953265466703956) (lf 8120868889) (lf 8120868889)) (node (lf 3227907) (lf 1103489673596534846) (lf 3227907) (lf 3227907))) (node (node (lf 702645114753925252) (lf 126454038577176) (lf 1071965574777061424) (lf 702645114753925252)) (node (lf 141300197695665) (lf 123151745450036) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 1130517864806744072) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391789) (lf 74768938385416) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 1116978477548601372) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 1035947767908483126) (lf 5436416069) (lf 5436416069)) (node (lf 13355992207350703931434) (lf 1103489670912180246) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3424613) (lf 855760899175301132) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 12483387450) (lf 7674584207470803320854) (lf 10000375941)) (node (lf 97318390292621) (lf 14630469716) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 9371864833728054919240) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040507) (lf 134706147672102) (lf 1040507) (lf 1040507))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 7674611236765148987428) (lf 1302667)) (node (lf 16644571321) (lf 981879283881033772) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1117012562409242714) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 1103509465208782916) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 1116976278525345816) (lf 1044949475108126800) (lf 13745439023113)) (node (lf 14161600707) (lf 1035953265466703924) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 1130496974353940492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 6494019600652427411464) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035269) (lf 139646433312822) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317119488048) (lf 138001863180314) (lf 202317119488048) (lf 202317119488048)) (node (lf 3441009) (lf 7674584201973245181964) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9739988966106397196292) (lf 15435874315) (lf 8191246163922941165590) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 139653010145376) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 9150611991234194735176) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 134706147704874) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 119856096428122) (lf 855785095410728998) (lf 5436219409)) (node (lf 35738356244535) (lf 5637586996) (lf 35738356244535) (lf 35738356244535)) (node (lf 139653010940122) (lf 138000521404464) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326229) (lf 134706147967050) (lf 3326229) (lf 3326229))) (node (node (lf 101165338624136) (lf 139648446742556) (lf 8560226106682844512324) (lf 101165338624136)) (node (lf 125907840311491) (lf 102261695397942) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 137998641610772) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260741) (lf 1071964472581062664) (lf 3260741) (lf 3260741))) (node (node (lf 29140078338053) (lf 16643981364) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 1116994970223018042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 138001997414432) (lf 2056437) (lf 2056437)) (node (lf 3219847) (lf 675621310113693716) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 738671705165348884) (lf 90117)) (node (lf 125905692565637) (lf 13690830902) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 9371927876426256826426) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 134705744511008) (lf 2023651) (lf 2023651))) (node (node (lf 110511187370117) (lf 16644104312) (lf 91262015504410) (lf 110511187370117)) (node (lf 11879702695) (lf 15435907174) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 1008918473160163404) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884832141374) (lf 1103486374122078256) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14026940553) (lf 123154631311456) (lf 999900283486847014) (lf 14026940553)) (node (lf 69823350956079) (lf 864793387331960884) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 138004682899536) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 85767544537116) (lf 1071971073811677254) (lf 85231410240267290920763402)) (node (lf 918844288368394372) (lf 981890277923356726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 1130494775867523092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 7674755336560062316552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 83572212269080) (lf 936830091722489876) (lf 1597573)) (node (lf 126455045701766) (lf 136351925076026) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 1008911876090396736) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 1103496268921569316) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 123154362794036) (lf 936857579513495578) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 864785690750533676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 794697) (lf 1144026463994724428) (lf 794697) (lf 794697)) (node (lf 17249067257) (lf 130853695823920) (lf 17249067257) (lf 17249067257))) (node (node (lf 29139004465171) (lf 8412417942723020161048) (lf 1071961176327831594) (lf 29139004465171)) (node (lf 1144019871287689374) (lf 1026930672914726964) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7181475939) (lf 1103486371437723656) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 666607513789169672) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 1302559) (lf 1302559)) (node (lf 126457193447558) (lf 1117004865827602486) (lf 126457193447558) (lf 126457193447558)) (node (lf 136904835899593) (lf 134700240994326) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277145) (lf 7453151215494289850380) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 1116978478823964700) (lf 7674755343157132083220) (lf 4630585349)) (node (lf 837765199679471754) (lf 13422641224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 1026926275271098432) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 1130511269750145062) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253969) (lf 102263910203450) (lf 936853181466918944) (lf 253969)) (node (lf 1387172460461703188) (lf 900814490588217388) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002698) (lf 1144040757645852756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 1130517868430622782) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 891820490707484740) (lf 1237015)) (node (lf 140750441873584) (lf 139646433132596) (lf 140750441873584) (lf 140750441873584)) (node (lf 13134604255219358924836) (lf 138004682309640) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3244337) (lf 891787497707929608) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 1116978477548781596) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 1035951066443415606) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 1130525562327777302) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424615) (lf 747674506507845644) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 13691314252) (lf 1071953478404145174) (lf 13221798021)) (node (lf 130304007577765) (lf 16643981396) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734856) (lf 109958277005384) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056411) (lf 1130507971483648042) (lf 2056411) (lf 2056411))) (node (node (lf 783713206245867654) (lf 1117004867103031372) (lf 7674638258362913259556) (lf 783713206245867654)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 1008927827197264028) (lf 1035951066711900256) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326221) (lf 1130517868967493702) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 10469425180) (lf 7305793463174249873470) (lf 18143619751945)) (node (lf 1613893) (lf 1144040757645852724) (lf 1613893) (lf 1613893)) (node (lf 13208400238713586335782) (lf 1103490769752735756) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3244351) (lf 7305703361494888349704) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 442420) (lf 11476967587) (lf 11476967587)) (node (lf 936859236700815496) (lf 8043645209526441345082) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 16846274586) (lf 974947) (lf 974947)) (node (lf 3391859) (lf 8560054939110678544396) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 855765297221812244) (lf 155655)) (node (lf 125355399856260) (lf 15301640246) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 9371981919621785370682) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 900799099506311300) (lf 94567328546860) (lf 107756703186970) (lf 900799099506311300)) (node (lf 12819226795) (lf 17046683754) (lf 12819226795) (lf 12819226795)) (node (lf 778311) (lf 8265123241897275113548) (lf 778311) (lf 778311)) (node (lf 141304358953151) (lf 1103490772168654896) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1543675923) (lf 1117015862219309152) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 96111964126363120197550110) (lf 918839882200645684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510223393) (lf 137997836304392) (lf 6510223393) (lf 6510223393)) (node (lf 3277083) (lf 134706148212840) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 864776894657511452) (lf 1071978771064275024) (lf 1286173)) (node (lf 1026932878649892996) (lf 105560230330422) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 138001058529300) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 1071984263790657544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 83572212531224) (lf 7674584206371291693076) (lf 1597575)) (node (lf 58827831877675) (lf 12885590080) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 1144019866924777536) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 1103509463061299236) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 136348502523956) (lf 1044925280483049504) (lf 95118293082253)) (node (lf 105564995960976) (lf 94565113970732) (lf 105564995960976) (lf 105564995960976)) (node (lf 598041) (lf 119853881704532) (lf 598041) (lf 598041)) (node (lf 17249018049) (lf 134703329247300) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465157) (lf 105563317338136) (lf 891813893100847152) (lf 29139004465157)) (node (lf 1581121) (lf 981896874993221684) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 891787500862357512) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7674512142180183867400) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 900805694495195164) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 125351037141046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 1103475377260806166) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 1071938084570038284) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 1071978767037743124) (lf 2483200005)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1116998268758081600) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185273) (lf 1130514568285077542) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 105562445086784) (lf 936857579513495584) (lf 647199)) (node (lf 34638307581975) (lf 981879282807242796) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1008926170412744794) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 134706147868734) (lf 3383707) (lf 3383707))) (node (node (lf 711652314142883974) (lf 1116976278525083672) (lf 130855038550084) (lf 711652314142883974)) (node (lf 5033746499) (lf 119853881704500) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1130484879725854732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391797) (lf 6493992579054663139336) (lf 3391797) (lf 3391797))) (node (node (lf 87045020344130017658339344) (lf 102266124582956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047028745) (lf 1035953265466703926) (lf 7047028745) (lf 7047028745)) (node (lf 139654017630382) (lf 134701180551194) (lf 139654017630382) (lf 139654017630382)) (node (lf 3391851) (lf 882782497342226444) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 14630838362) (lf 7305766419586253045782) (lf 319495)) (node (lf 1062946280693907620) (lf 14630600794) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123159329702032) (lf 8412697192288196706376) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056429) (lf 1103492970789290026) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 123154631229524) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 1035922479409578028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523620447) (lf 9372063005305799114848) (lf 8523620447) (lf 8523620447)) (node (lf 3260687) (lf 134706147934278) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 10469670940) (lf 8191291221909447508030) (lf 84122774184073)) (node (lf 55531042054213) (lf 900822184887795766) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 936825696562053132) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 130854232850440) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 13690830900) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 864793390150582330) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007699) (lf 138000118136864) (lf 1007699) (lf 1007699)) (node (lf 3375481) (lf 882806691430170636) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 130851816030228) (lf 286739)) (node (lf 56628540203047) (lf 17046683702) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 900825484228100160) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 134702523777060) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1144008872681259052) (lf 101166210138138) (lf 221195)) (node (lf 16040583343) (lf 900814488306352172) (lf 16040583343) (lf 16040583343)) (node (lf 581655) (lf 1008918473831350348) (lf 581655) (lf 581655)) (node (lf 140204310388927) (lf 1130514568956166192) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5570256915) (lf 1144039658134208519) (lf 8560226090190170095654) (lf 5570256915)) (node (lf 106115691405471) (lf 1026926274868150324) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 1103473177297993736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211553) (lf 630578716770140168) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 1144000075715231772) (lf 18143888187405) (lf 18143888187405)) (node (lf 6912811079) (lf 1035937872303685686) (lf 6912811079) (lf 6912811079)) (node (lf 7047274569) (lf 1103492969312894996) (lf 7047274569) (lf 7047274569)) (node (lf 3211601) (lf 6051198665889813790732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 774704907143184412) (lf 882806691967041556) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 126456722931776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 981890278997311552) (lf 121509793800333) (lf 121509793800333)) (node (lf 974951) (lf 1130496976098770982) (lf 974951) (lf 974951))) (node (node (lf 112710479093893) (lf 9328820278) (lf 882798990016725024) (lf 112710479093893)) (node (lf 3959857203) (lf 8043618180232095678508) (lf 3959857203) (lf 3959857203)) (node (lf 6510256153) (lf 123152416637012) (lf 6510256153) (lf 6510256153)) (node (lf 3187075) (lf 134705745166440) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 119856968712216) (lf 7305793455477668479024) (lf 86321931657363)) (node (lf 175926222913568) (lf 1117004865827602484) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1130514566271811592) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 7305586267904576503816) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 1026906483659014172) (lf 4228112407) (lf 4228112407)) (node (lf 7047028807) (lf 139646433132598) (lf 7047028807) (lf 7047028807)) (node (lf 1630370142498865226) (lf 134702523662358) (lf 1630370142498865226) (lf 1630370142498865226)) (node (lf 3514795) (lf 747674506507796492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 1138740) (lf 1044917583901622294) (lf 10000343173)) (node (lf 1351104630041640972) (lf 13691076684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448841) (lf 8486421118188385828936) (lf 5436448841) (lf 5436448841)) (node (lf 1121531563521933496) (lf 1103503965637296166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187975) (lf 1035937874786959432) (lf 7674593222366639472676) (lf 1187975)) (node (lf 11437512780695877238806) (lf 1116987273641623596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126020867820241098) (lf 9150612001129799385178) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260681) (lf 936856482887630916) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 1008889885857841176) (lf 130855172767814) (lf 86871553228934)) (node (lf 14161584323) (lf 123152416636980) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1103472078054785036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 7231871349203642138632) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919787536) (lf 11543412780) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035271) (lf 126450951569462) (lf 128107132035271) (lf 128107132035271)) (node (lf 24696913968) (lf 138000118136858) (lf 24696913968) (lf 24696913968)) (node (lf 3285391) (lf 7231862344203410636812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 15301927012) (lf 8560172038198548529174) (lf 1368199)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 9150593976835685220424) (lf 745555) (lf 745555)) (node (lf 2105565) (lf 1130525563669954602) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 136348770959444) (lf 828755801064947750) (lf 5435957257)) (node (lf 137451705688234) (lf 102258474139700) (lf 137451705688234) (lf 137451705688234)) (node (lf 123710025195679) (lf 9372063007504822370404) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 1130517869235929162) (lf 3195157) (lf 3195157))) (node (node (lf 84122707067016) (lf 126454307012636) (lf 1071965576119238724) (lf 84122707067016)) (node (lf 97926681115941660810297348) (lf 1008908577555300406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 138004682342412) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178821) (lf 7453367386077380771848) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 15301640244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 9371846811632964010042) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 16845832224) (lf 679987) (lf 679987)) (node (lf 3473785) (lf 8560172032700990390284) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 702645113813434392) (lf 101165002129428) (lf 1106053)) (node (lf 10847144912193109417990) (lf 119859250413626) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301387) (lf 8412634137495366893632) (lf 121510062301387) (lf 121510062301387)) (node (lf 958549) (lf 1103490771363348516) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 112159514787892) (lf 114361557975066) (lf 1400971)) (node (lf 4362477613) (lf 1026915279751774252) (lf 4362477613) (lf 4362477613)) (node (lf 794709) (lf 9150611993433217990732) (lf 794709) (lf 794709)) (node (lf 9445881521099734106302) (lf 1130517867491098672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013723795) (lf 139647305891946) (lf 8560081977201117233194) (lf 12013723795)) (node (lf 140200551866543) (lf 918844280247222324) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752589668560) (lf 792708309462679560) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195173) (lf 7231754255613330292744) (lf 3195173) (lf 3195173))) (node (node (lf 14765236372) (lf 837755299711893532) (lf 14765236372) (lf 14765236372)) (node (lf 109964519030918) (lf 1008918473160097846) (lf 109964519030918) (lf 109964519030918)) (node (lf 13282196222757368004680) (lf 1103509461987557396) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490133) (lf 828743704692031500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 7305793440084505690132) (lf 1089541)) (node (lf 6862972516324592599178) (lf 112163608428616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 1008911876761583680) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130791) (lf 138001058676774) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 126453166161974) (lf 130853695258656) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 8486367059599694495788) (lf 12550824099) (lf 12550824099)) (node (lf 8120967241) (lf 125351439925332) (lf 8120967241) (lf 8120967241)) (node (lf 3252619) (lf 1130511271360757822) (lf 3252619) (lf 3252619))) (node (node (lf 85772108734610) (lf 10201415704) (lf 1071971072335282224) (lf 85772108734610)) (node (lf 106115624272048) (lf 125351037141044) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139018789) (lf 1103503963624030216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 882780298318921736) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 981870487788011548) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 119853881704502) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 1103490770423824406) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 882782497342177292) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 828753600967917590) (lf 11074117765)) (node (lf 95119232770189) (lf 15033172052) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 981894675970031688) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 138004682555430) (lf 1007723) (lf 1007723))) (node (node (lf 1433739) (lf 981896878281670732) (lf 8560054952304818077732) (lf 1433739)) (node (lf 136352328261784) (lf 9150566939844758159404) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853149) (lf 1144034160576118874) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 1130531062973005892) (lf 3195149) (lf 3195149))) (node (node (lf 1677910037) (lf 1143997876692221976) (lf 130855843856464) (lf 1677910037)) (node (lf 15235342531) (lf 125351439925300) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1103478675124649996) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 7231889363602151653384) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 1144050653250650166) (lf 114912455598217) (lf 114912455598217)) (node (lf 974965) (lf 138001997414426) (lf 974965) (lf 974965)) (node (lf 3457393) (lf 8560027917512914272268) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 15436177510) (lf 8560181045397803286550) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1035937872572366920) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936815324) (lf 138004682588202) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 882806693175001126) (lf 9731940489)) (node (lf 35738356244527) (lf 123151745204276) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373598) (lf 134701986570288) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162391) (lf 138004682850378) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 7527046286976412385308) (lf 1071971073677459524) (lf 32437539397651)) (node (lf 125907840344261) (lf 1116994970222805046) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 134700106776596) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342661) (lf 7674737322161552801800) (lf 3342661) (lf 3342661))) (node (node (lf 55528894341157) (lf 17046683700) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1144016568389894202) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 134703730999328) (lf 2007267) (lf 2007267)) (node (lf 3375485) (lf 6272568606372032331796) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 747678904554307604) (lf 155653)) (node (lf 94569074278532) (lf 688182) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860392116362) (lf 8412724206189379584058) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023635) (lf 16846274592) (lf 2023635) (lf 2023635))) (node (node (lf 110511187435657) (lf 16644137080) (lf 93461307195418) (lf 110511187435657)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 112157300260940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 1130507971886301232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14027202705) (lf 1117015860944044039) (lf 1044936279760633894) (lf 14027202705)) (node (lf 69823216705591) (lf 1116994970222805044) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 1103463281693196296) (lf 6510338129) (lf 6510338129)) (node (lf 3162395) (lf 1103509466953613406) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 1026906483658752028) (lf 1071984267951407174) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 1008911876090232886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 1103475377126588436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 8560199052099731406856) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138823) (lf 83572212285464) (lf 130851816079380) (lf 1138823)) (node (lf 126455515504774) (lf 139650460008506) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793849485) (lf 1026926274868314176) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 936838890701586468) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 123154631229492) (lf 130856782643226) (lf 81000833945388945089052676)) (node (lf 105564995961004) (lf 900814488306368556) (lf 105564995961004) (lf 105564995961004)) (node (lf 991329) (lf 9372062994310682837068) (lf 991329) (lf 991329)) (node (lf 17249067233) (lf 134706147754032) (lf 17249067233) (lf 17249067233))) (node (node (lf 29139004497941) (lf 9150287705672744402968) (lf 7305793452179133595690) (lf 29139004497941)) (node (lf 9371810785588751483038) (lf 109958276907060) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806339) (lf 1130507969201946632) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 828743704423596040) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 9150449837458353291292) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1144026463994478646) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1103472078725873686) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359067) (lf 7674512144379207122956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 1144000076588236828) (lf 8191291198819703324692) (lf 1409392645)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9150611986836148224064) (lf 5436465223) (lf 5436465223)) (node (lf 141303956300009) (lf 1103490771497566246) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 385041) (lf 981886982408585274) (lf 999903577189629984) (lf 385041)) (node (lf 11363716796102272647188) (lf 918828887621337132) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002650) (lf 136347495776340) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 3691192343) (lf 981868287690702872) (lf 909834889216999492) (lf 3691192343)) (node (lf 1597507) (lf 1008926169741606964) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 666609718516678668) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260721) (lf 936823494652723208) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777241) (lf 9372062967922403770396) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047094345) (lf 123152416636982) (lf 7047094345) (lf 7047094345)) (node (lf 17047609574) (lf 1103509462121775126) (lf 17047609574) (lf 17047609574)) (node (lf 3457383) (lf 765688905285763084) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 13691347020) (lf 891813891356016662) (lf 1105927)) (node (lf 130304007577741) (lf 17046683732) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 1117002666804412488) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056379) (lf 1130511270018580522) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 123151745449991) (lf 8560081973902582349860) (lf 1187857)) (node (lf 34638576050203) (lf 9371954890327439704108) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 9371981940512506298464) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1103503967784779846) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 105563585773596) (lf 7674728344649111994430) (lf 2214797333)) (node (lf 55530505150531) (lf 136347495776308) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777123) (lf 1130512367516958732) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 882806691161735176) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 12482723892) (lf 12013838499) (lf 12013838499)) (node (lf 8560226109437932765320) (lf 8265006138411358617658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974931) (lf 134701180551200) (lf 974931) (lf 974931)) (node (lf 3424627) (lf 7305703363693911605260) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 882786895388688404) (lf 155659)) (node (lf 1026915284114751620) (lf 15435874358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1144016568390074426) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 1103478676735262756) (lf 2056371) (lf 2056371))) (node (node (lf 900803497552822404) (lf 94567328809004) (lf 108856349032474) (lf 900803497552822404)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (node (lf 974943) (lf 8486484170782192386124) (lf 974943) (lf 974943)) (node (lf 141304358887647) (lf 1130512369932877872) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1812111379) (lf 1144037459715145824) (lf 7674728331454972461094) (lf 1812111379)) (node (lf 96114251527134608856825886) (lf 105558753935412) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457250336) (lf 134699301470216) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293467) (lf 138004683096168) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 85767544553500) (lf 1071984268622495824) (lf 18143888236565)) (node (lf 1630279) (lf 1116998268757737526) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 1130507970007253012) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 5534689831825006821388) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 1008889888475185176) (lf 828753600833699860) (lf 1204363)) (node (lf 58827831894059) (lf 119859653066816) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 8265123235300205346880) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 134706147655716) (lf 8523800679) (lf 8523800679))) (node (node (lf 112710479126669) (lf 139647037456436) (lf 101166210138144) (lf 112710479126669)) (node (lf 105564995944592) (lf 1116987273641377836) (lf 105564995944592) (lf 105564995944592)) (node (lf 991257) (lf 1117012562409111636) (lf 991257) (lf 991257)) (node (lf 17248821441) (lf 134703463465030) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801187861) (lf 109961363914776) (lf 999900284157935664) (lf 46732801187861)) (node (lf 35738356162593) (lf 1008918473160097844) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1103490769484300296) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 675614713043927048) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 126450682986550) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 1130496975025029142) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490139) (lf 675616911664529420) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 82465519779862) (lf 4630683653)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1144019866924957760) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284712) (lf 1103496269055787046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 647215) (lf 918844280247222279) (lf 936859778536783904) (lf 647215)) (node (lf 65425170161687) (lf 1008900880974118956) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029675210) (lf 9150593986731289870426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 138004682752062) (lf 3178761) (lf 3178761))) (node (node (lf 711652314142883974) (lf 900803493995544600) (lf 936857586492899398) (lf 711652314142883974)) (node (lf 6644359235) (lf 1117012562409111604) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132901) (lf 1130485979237498892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 7231862342004387381256) (lf 3424565) (lf 3424565))) (node (node (lf 87046200935750735069642768) (lf 105564659515436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455614661) (lf 125351439925302) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017630382) (lf 137999715434522) (lf 139654017630382) (lf 139654017630382)) (node (lf 3441003) (lf 891789696731185164) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 14630871130) (lf 8191210135125922136086) (lf 581639)) (node (lf 1062946280693907596) (lf 136354072559706) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 981894677043822664) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 1130514568553513002) (lf 2056413) (lf 2056413))) (node (node (lf 5435957261) (lf 126453166162004) (lf 8560172045895129923620) (lf 5435957261)) (node (lf 105015911276715) (lf 1116987273641803820) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604059) (lf 9150621013826612281444) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 138004682817606) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462613) (lf 119857237147676) (lf 7674737355146901635140) (lf 101715094462613)) (node (lf 55531042086981) (lf 918836583665713206) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473729) (lf 7231979435594699227144) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 688180) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 134701985955872) (lf 1007667) (lf 1007667)) (node (lf 3408249) (lf 909828289194442764) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 738671705165398036) (lf 548883)) (node (lf 10846928735012479320070) (lf 105565599039546) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 900825485704495168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224480056518695862450) (lf 1103486373316771876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 102263909990452) (lf 101166478606362) (lf 352267)) (node (lf 8781505959783715651750) (lf 94563637559340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376022087) (lf 9150593979034708475980) (lf 6376022087) (lf 6376022087)) (node (lf 140204310257855) (lf 936845487368699952) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10134659219) (lf 1117019160754192486) (lf 1071971071664193574) (lf 10134659219)) (node (lf 140200686117051) (lf 105560230330420) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709958095056) (lf 1130494775062216712) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244321) (lf 6051162634893771505672) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 7084387479601361141788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912860231) (lf 109958276907062) (lf 6912860231) (lf 6912860231)) (node (lf 8121032805) (lf 936830094205911060) (lf 8121032805) (lf 8121032805)) (node (lf 3244369) (lf 6124985642184786214924) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 85771235524636) (lf 891813891221798932) (lf 1597587)) (node (lf 102816082665643) (lf 12885770304) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 9150566950839874437184) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 1103478676869480486) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 119856096297014) (lf 1044928579017981984) (lf 112711552835717)) (node (lf 3557187619) (lf 7379562415175108132908) (lf 3557187619) (lf 3557187619)) (node (lf 8120868937) (lf 1117015860944044116) (lf 8120868937) (lf 8120868937)) (node (lf 3195139) (lf 16443621560) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657349) (lf 123155503644696) (lf 7674728336952530599984) (lf 86321931657349)) (node (lf 106115691389105) (lf 1144026463994478644) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 1103496267042521096) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309867) (lf 7674521149379438624776) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1035913683047972892) (lf 6375596055) (lf 6375596055)) (node (lf 4899528713) (lf 1008926169741606966) (lf 4899528713) (lf 4899528713)) (node (lf 1630370142498865194) (lf 1103486372377247766) (lf 1630370142498865194) (lf 1630370142498865194)) (node (lf 3375461) (lf 765688905285713932) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 1105974) (lf 7231862349700968775702) (lf 11074084997)) (node (lf 1351106279510409228) (lf 136353133035596) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6510223437) (lf 918844282260521032) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410180968632) (lf 1130525563401519142) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302673) (lf 109960491778120) (lf 7231889378995314442276) (lf 1302673)) (node (lf 136902151184537) (lf 1144008871808499756) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126021967331868874) (lf 9371972930014716657754) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293449) (lf 1130517868833275972) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 1026904284635758616) (lf 936859785516154954) (lf 1253401)) (node (lf 15235326147) (lf 1117015860944044084) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 1130493675819008012) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359031) (lf 7305658325498614562824) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972785569808) (lf 119858310889516) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 114912455614601) (lf 1144040757645852726) (lf 114912455614601) (lf 114912455614601)) (node (lf 24696717360) (lf 138000520839194) (lf 24696717360) (lf 24696717360)) (node (lf 3375473) (lf 7305649320498383061004) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 15301959780) (lf 7453376400973216923670) (lf 1630343)) (node (lf 3288719403) (lf 15033253984) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 9371954905720602493000) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 1103509463463952426) (lf 2007277) (lf 2007277))) (node (node (lf 3288604689) (lf 1008926172358901850) (lf 828759099599880230) (lf 3288604689)) (node (lf 137451504287914) (lf 105557411676212) (lf 137451504287914) (lf 137451504287914)) (node (lf 140202833862815) (lf 1144050653250650218) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 1130525565817438282) (lf 3227925) (lf 3227925))) (node (node (lf 101165338640532) (lf 10469851164) (lf 7674755369545411149892) (lf 101165338640532)) (node (lf 97926681115943860034904068) (lf 1026922976333217846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 675621316220600340) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195205) (lf 7674728314962298044424) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 15435874356) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8043699252721969889338) (lf 58829979639883) (lf 58829979639883)) (node (lf 111830139851395718072385586) (lf 138001460477984) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539321) (lf 8191246158425383026700) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 702645114081869848) (lf 855765297221861396) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 123157785346106) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 8486421113790339317824) (lf 130306155323595) (lf 130306155323595)) (node (lf 958517) (lf 1130512369127571492) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 9060384820) (lf 122058139484186) (lf 1663115)) (node (lf 11215908654132681342992) (lf 94565113954348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 696393) (lf 9371972922318135263308) (lf 696393) (lf 696393)) (node (lf 9445881521099733975230) (lf 1103503966308384816) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14161207443) (lf 1144050654123114616) (lf 855785095679164458) (lf 14161207443)) (node (lf 140200551866527) (lf 109956800512052) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589652176) (lf 1130500272620437512) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227941) (lf 7305541231908302716936) (lf 3227941) (lf 3227941))) (node (node (lf 14765236364) (lf 9150422815860589019164) (lf 14765236364) (lf 14765236364)) (node (lf 1035937878814244998) (lf 1026932871938015286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 1130531059751780372) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539285) (lf 7010429357724455305228) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 7453367392674450538516) (lf 872488965)) (node (lf 783720904639398026) (lf 13422461000) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132620) (lf 9150593972437638709312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783975) (lf 1103486373450989606) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046280383705464964) (lf 9329000502) (lf 108863999754272) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 864785693569187884) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449651839000) (lf 1117018059967332436) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3260675) (lf 1103490773108179006) (lf 3260675) (lf 3260675))) (node (node (lf 83572884127876) (lf 136349643374616) (lf 1071978768916791344) (lf 83572884127876)) (node (lf 1153027620231119024) (lf 126450682986548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604255219359170628) (lf 1130525561388253192) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522861) (lf 891787497707880456) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 1008892085552283676) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 1117012562409111606) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 1130512368188047382) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 891789696731136012) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 130303739125925) (lf 15301640276) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724066449) (lf 1008916274136907848) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007707) (lf 1103478677137915946) (lf 1007707) (lf 1007707))) (node (node (lf 1302663) (lf 1008918476045942860) (lf 828759099465662500) (lf 1302663)) (node (lf 16644513944) (lf 9371927868729675431980) (lf 16644513944) (lf 16644513944)) (node (lf 15101305037) (lf 9372063002007264231514) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 134706147917892) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 8265123213309972791320) (lf 1044957171689521246) (lf 18143619768329)) (node (lf 14161633475) (lf 1117018059967332404) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1130500272888872972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 7305676339897124077576) (lf 3440955) (lf 3440955))) (node (node (lf 6644080675) (lf 11543593004) (lf 6644080675) (lf 6644080675)) (node (lf 128106595131529) (lf 7379562422871689527354) (lf 128106595131529) (lf 128106595131529)) (node (lf 958563) (lf 138002265882650) (lf 958563) (lf 958563)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 868363) (lf 8560199059796312801302) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 15301689444) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 9150620998433449492552) (lf 119860928987282) (lf 119860928987282)) (node (lf 2089087) (lf 101166881873968) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 1144034161448697946) (lf 891813892429758502) (lf 11879456909)) (node (lf 69823350956091) (lf 7113982004) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479582) (lf 16443179131) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 1130525566220091472) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 774704903452196892) (lf 1071978770258968644) (lf 50029725442067)) (node (lf 125907571875973) (lf 900825483422728246) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 137998641659924) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 8191246156226359771144) (lf 3162439) (lf 3162439))) (node (node (lf 10773132750418740527108) (lf 12482723894) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981896882577490058) (lf 8265123232001670463546) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 138002265882656) (lf 2007251) (lf 2007251)) (node (lf 3391869) (lf 828744804740546580) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 765693303332225044) (lf 286725)) (node (lf 125355869642914) (lf 14630469686) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 1103473179177041956) (lf 2023603) (lf 2023603))) (node (node (lf 684626317392527492) (lf 17046757502) (lf 12348293146) (lf 684626317392527492)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (node (lf 778323) (lf 1117004865827668044) (lf 778323) (lf 778323)) (node (lf 1720444884831944766) (lf 1103489672657010736) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 936845489248239752) (lf 1117015861950873696) (lf 130854233096230) (lf 936845489248239752)) (node (lf 69823216672815) (lf 1144016568389681204) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 1103464381204840456) (lf 6510338081) (lf 6510338081)) (node (lf 3195163) (lf 138004683014238) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 1116978477548339228) (lf 8191291228506517274698) (lf 85232590957989897477251082)) (node (lf 1026930679425286276) (lf 1026926274868150326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 1103478675661520916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 8560226073697495678984) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 900803497418096664) (lf 828752501322055700) (lf 1204359)) (node (lf 1035923583015338118) (lf 109964048269376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 105560230494272) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 1103503965503078436) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 126452897726516) (lf 882795691481792544) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 94563637575724) (lf 97318457409680) (lf 97318457409680)) (node (lf 794649) (lf 1008926169741606996) (lf 794649) (lf 794649)) (node (lf 17249067201) (lf 138004682637360) (lf 17249067201) (lf 17249067201))) (node (node (lf 46731190542357) (lf 10200973336) (lf 1071978768514138154) (lf 46731190542357)) (node (lf 1144019871287591070) (lf 1144024264971190324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181492323) (lf 1103489669972656136) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7231790284410349322248) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 9371810766343270563868) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 119852807913526) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093924) (lf 1130493676490096662) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 8191020978444014092300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 8560226080294565445652) (lf 2483134469)) (node (lf 26941055131685) (lf 139651399532616) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9371972915721065496640) (lf 6376005711) (lf 6376005711)) (node (lf 141303956299961) (lf 1130512369261789222) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 647185) (lf 981886982677020730) (lf 891820483057057824) (lf 647185)) (node (lf 1387172460461588500) (lf 9150503889449974857772) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696388194831515674) (lf 139646433312852) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 1044939575007182910) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 1026904284635496472) (lf 936856486981271620) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1026940568519524404) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 1103463281961631756) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309873) (lf 1044909887320227848) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 11543150636) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416009) (lf 1117015860944044086) (lf 5436416009) (lf 5436416009)) (node (lf 16040902830) (lf 138004682424342) (lf 16040902830) (lf 16040902830)) (node (lf 3309929) (lf 101164465258508) (lf 3309929) (lf 3309929)))) (node (node (node (lf 73735) (lf 1106004) (lf 999900282413105174) (lf 73735)) (node (lf 130303739076749) (lf 125358956118106) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912656949392) (lf 1144024264971288648) (lf 114912656949392) (lf 114912656949392)) (node (lf 25502367860) (lf 1103490771766001706) (lf 25502367860) (lf 25502367860))) (node (node (lf 1140957193) (lf 123154362794068) (lf 936849888569327652) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 1026915280154820652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338139) (lf 1117015860944126048) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 1130525565549002822) (lf 3211535) (lf 3211535))) (node (node (lf 1677893641) (lf 109961632350236) (lf 7674737351848366751806) (lf 1677893641)) (node (lf 46734412161093) (lf 139646433312820) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643271) (lf 1103492968776024076) (lf 128108608643271) (lf 128108608643271)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 12885426228) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 8412580091001303466042) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974899) (lf 134701314785312) (lf 974899) (lf 974899)) (node (lf 3473779) (lf 7453277316283856453644) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 891794094777647124) (lf 286731)) (node (lf 125355869642884) (lf 868406) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 9372062984415078187066) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 792723702625468452) (lf 1859795) (lf 1859795))) (node (node (lf 900803498022609030) (lf 1008900883859898412) (lf 114354578259994) (lf 900803498022609030)) (node (lf 12819226791) (lf 94561624293420) (lf 12819226791) (lf 12819226791)) (node (lf 778263) (lf 981896876067078220) (lf 778263) (lf 778263)) (node (lf 141304358887615) (lf 909823889604427824) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812127763) (lf 1144037459983581280) (lf 7674737338654227218470) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 981890277923356724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212113) (lf 137997836353544) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522845) (lf 5460866824533992112136) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 1035913683047727132) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302198343) (lf 918844280247222326) (lf 5302198343) (lf 5302198343)) (node (lf 66527500755045) (lf 1103489670777962516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539277) (lf 666609712409772044) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 7674593213570546450452) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 123158187999296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 8412697187890150195264) (lf 121510062301325) (lf 121510062301325)) (node (lf 1040503) (lf 138004682539044) (lf 1040503) (lf 1040503))) (node (node (lf 112711552868493) (lf 139647305891892) (lf 936839987327189024) (lf 112711552868493)) (node (lf 1466419) (lf 1144008871808253996) (lf 1466419) (lf 1466419)) (node (lf 6510256201) (lf 1144034160575987796) (lf 6510256201) (lf 6510256201)) (node (lf 1157564758855778496) (lf 134703731900490) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 83418980732527781374738436) (lf 112160387203096) (lf 130854233178160) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 1026932871938015284) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1130512367248523272) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 828744803935240200) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 981870486714220572) (lf 4228112411) (lf 4228112411)) (node (lf 5436416071) (lf 7114227766) (lf 5436416071) (lf 5436416071)) (node (lf 136355080077512) (lf 1103478675795738646) (lf 136355080077512) (lf 136355080077512)) (node (lf 3318163) (lf 7305586270103599759372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 1105972) (lf 101165136347158) (lf 4630814725)) (node (lf 1351106279510458404) (lf 125358016593996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 9372062987713613070400) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 936839990213214246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81605370723245044590002182) (lf 109956800512007) (lf 130855843004448) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1035922479140995116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967399051474) (lf 9371954915616207143002) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 1103490773510832196) (lf 3211529) (lf 3211529))) (node (node (lf 83573018345606) (lf 8265042148516679974936) (lf 999907981276201030) (lf 83573018345606)) (node (lf 13356277955) (lf 1144034160575987764) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 137998104739852) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 7305649318299359805448) (lf 3473717) (lf 3473717))) (node (node (lf 87046201075363972919820312) (lf 109962706092076) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 128106595147973) (lf 1117018059967332406) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047094321) (lf 137999849668634) (lf 7047094321) (lf 7047094321)) (node (lf 3457387) (lf 936825693675978764) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 15033491552) (lf 8560145016600784257046) (lf 1122439)) (node (lf 1062944631225090188) (lf 139652607492186) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 9371927884122838220872) (lf 696403) (lf 696403)) (node (lf 2105589) (lf 1130517867088445482) (lf 2105589) (lf 2105589))) (node (node (lf 2214731785) (lf 9060565076) (lf 7674737337554715590692) (lf 2214731785)) (node (lf 1126004372998078634) (lf 1144008871808679980) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451407) (lf 1117018059967381604) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 936859781019861066) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 123155772080156) (lf 8191246189211708604484) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 102260219002934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1103509461450686476) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522881) (lf 7305766411889671651336) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 14630469684) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 9371810782835944980538) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 138000520839200) (lf 811091) (lf 811091)) (node (lf 3424633) (lf 936849886958714892) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 1105931) (lf 747678904554356756) (lf 548899)) (node (lf 10847144907794593103878) (lf 109963645616186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 9371846814931498893376) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 991349) (lf 1130507971080994852) (lf 991349) (lf 991349))) (node (node (lf 614411) (lf 105562444922932) (lf 130853292556314) (lf 614411)) (node (lf 1450033) (lf 981879282806980652) (lf 1450033) (lf 1450033)) (node (lf 6375923735) (lf 9371954907919625748556) (lf 6375923735) (lf 6375923735)) (node (lf 140203773386943) (lf 1103496269726875696) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 1144040758518464614) (lf 1071978768245702694) (lf 12013707411)) (node (lf 140200686117039) (lf 1116998268757737524) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589668572) (lf 1130496974085505032) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277089) (lf 6272523563778688778248) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 7527109337371195686940) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1144024264971190326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 1103496267847827476) (lf 7047258185) (lf 7047258185)) (node (lf 3342673) (lf 6272559594774731063308) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 918820095219302428) (lf 1044936278552674324) (lf 1597603)) (node (lf 102815948431523) (lf 136352327729216) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 9371927879724791709760) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974903) (lf 1130500274633703462) (lf 974903) (lf 974903))) (node (node (lf 112711552966797) (lf 123154362794038) (lf 882802288551657504) (lf 112711552966797)) (node (lf 3557187603) (lf 864785692092792876) (lf 3557187603) (lf 3557187603)) (node (lf 5704851481) (lf 1144037459110920276) (lf 5704851481) (lf 5704851481)) (node (lf 3219847) (lf 16846274744) (lf 3219847) (lf 3219847))) (node (node (lf 702645114753925252) (lf 125354526933016) (lf 8560172052492199690288) (lf 702645114753925252)) (node (lf 141300197744825) (lf 119852807913524) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 936823497538797576) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 8191029983444245594120) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 85769021194268) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 1026940568519524406) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630370142498668586) (lf 1130507970141470742) (lf 1630370142498668586) (lf 1630370142498668586)) (node (lf 3391845) (lf 101164465209356) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 1138742) (lf 7305649325995941199894) (lf 13221568645)) (node (lf 97318390292645) (lf 139651667968076) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 9150503904843137646664) (lf 6510223433) (lf 6510223433)) (node (lf 2056315) (lf 1103509463195516966) (lf 2056315) (lf 2056315))) (node (node (lf 1433745) (lf 1117002667811340360) (lf 7305676355290286866468) (lf 1433745)) (node (lf 12886417560) (lf 8265123224305089069100) (lf 12886417560) (lf 12886417560)) (node (lf 15101305051) (lf 1035947768177016922) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 1130525565414785092) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 83569997938712) (lf 999913478834339920) (lf 18143619768341)) (node (lf 13624729795) (lf 1144037459110920244) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1130494775330652172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 1071947979906400264) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 136347495776310) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317119488048) (lf 138001460477978) (lf 202317119488048) (lf 202317119488048)) (node (lf 3408241) (lf 7453223273088327909388) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 15436144742) (lf 7674737329858134196246) (lf 1122313)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 8486529204579442917448) (lf 6107586579) (lf 6107586579)) (node (lf 2007261) (lf 1130531061228175402) (lf 2007261) (lf 2007261))) (node (node (lf 5436088337) (lf 1008926172627337306) (lf 7674638259462424887334) (lf 5436088337)) (node (lf 1564735) (lf 112155286749236) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 134701315481638) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 1103509465611436106) (lf 3277077) (lf 3277077))) (node (node (lf 101165338640520) (lf 136349911810076) (lf 8191291225207982391364) (lf 101165338640520)) (node (lf 125907571876035) (lf 1035930175722176566) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 1130485979774369812) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227973) (lf 8560172030501967134728) (lf 3227973) (lf 3227973))) (node (node (lf 29140078338083) (lf 868404) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 918836585679126586) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 134703462531104) (lf 2023669) (lf 2023669)) (node (lf 3187075) (lf 675621309711040532) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 882786895388737556) (lf 1204357)) (node (lf 95668720124038) (lf 126456320278586) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 1103492970386636836) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 9328820276) (lf 891820483057057818) (lf 1155085)) (node (lf 106114751783085) (lf 1116987273641361452) (lf 106114751783085) (lf 106114751783085)) (node (lf 991317) (lf 9150621000632472748108) (lf 991317) (lf 991317)) (node (lf 9445881521099197104318) (lf 1130525564072607792) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 945853788350218387) (lf 85772107743256) (lf 909828291207708714) (lf 945853788350218387)) (node (lf 864796144299262110) (lf 981894675969933364) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 134702523547656) (lf 1859683) (lf 1859683)) (node (lf 3260709) (lf 5534689829625983565832) (lf 3260709) (lf 3260709))) (node (node (lf 120956816359564) (lf 9371783744745506291740) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035937878814244998) (lf 1035940071326974006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659657) (lf 134706147524628) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359063) (lf 7231790286609372577804) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 1035913685531148316) (lf 7674728321559367811092) (lf 1409359877)) (node (lf 837765199746654346) (lf 123158724870216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 9371954901322555981888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654621749478) (lf 1130507971215212582) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7527046286980976582794) (lf 139647305891894) (lf 122058139484192) (lf 7527046286980976582794)) (node (lf 102266595197074) (lf 7527172396562072010796) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794139) (lf 1144039658134208596) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 1130512370872401982) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 139648178307096) (lf 999903583229689918) (lf 85771907383428)) (node (lf 140750441922744) (lf 7114227764) (lf 140750441922744) (lf 140750441922744)) (node (lf 13134604255219359170596) (lf 1103509461182251016) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178801) (lf 101164196823048) (lf 3178801) (lf 3178801))) (node (node (lf 122058542669974) (lf 9150593952646429409308) (lf 122058542669974) (lf 122058542669974)) (node (lf 7047028805) (lf 1144034160575987766) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 1130514567211335702) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 936825693675929612) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 7674593214670058078230) (lf 11074183301)) (node (lf 130303739125901) (lf 15435874388) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 1026930672914825288) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007675) (lf 1130500274902138922) (lf 1007675) (lf 1007675))) (node (node (lf 1433735) (lf 112159515033676) (lf 7231916400593078714404) (lf 1433735)) (node (lf 136352328261784) (lf 8486511174787770613804) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101304989) (lf 1026943867457142880) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 138004682801220) (lf 3260685) (lf 3260685))) (node (node (lf 2214797335) (lf 94568469331996) (lf 130856783380574) (lf 2214797335)) (node (lf 15235375299) (lf 1144039658134208564) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1130507969470382092) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 828759097586614280) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 7527136375461634375738) (lf 128107132035209) (lf 128107132035209)) (node (lf 958547) (lf 138003608223770) (lf 958547) (lf 958547)) (node (lf 3506545) (lf 828755799320117260) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205143286557491204) (lf 1138794) (lf 8560226081394077073430) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (node (lf 5704933445) (lf 9371981927318366765128) (lf 5704933445) (lf 5704933445)) (node (lf 69826975096895) (lf 134702523875376) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 909828290939273254) (lf 14026940557)) (node (lf 35738356211759) (lf 136347495350324) (lf 35738356211759) (lf 35738356211759)) (node (lf 139653010940062) (lf 16846274677) (lf 139653010940062) (lf 139653010940062)) (node (lf 3277079) (lf 1103509466014089296) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 8412490002516081475612) (lf 8191291226307494019142) (lf 50031738724379)) (node (lf 125907840311429) (lf 918839882200645686) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 1103472078591655956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 8560181037701221892104) (lf 3227975) (lf 3227975))) (node (node (lf 10773348923200854310916) (lf 12885426230) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112163810721930) (lf 8486484160886587736122) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 138002668584992) (lf 2007219) (lf 2007219)) (node (lf 3416479) (lf 7305586274501646270484) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p36168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48cc75b806f010e05c4702818d1b4149e60d6814687230e4470252758b3e082a1c8d26b01be0a3c72d83911a8649d40aa806b0d6e08b41308ea701ea492c12d8e7b04ea025433286630cc20c8419581cb0e221acc37280cf2476491a1c8c6b7045a096c73d926b051e396c0ef80df04c23a9c13a80950cca1984190832b072149d635b805b2466021a939c7f70e45499e03780868d6f1adc06c92788d6f35cc11692731c0a03a414280910cd649d473d826f24ce49e406e81bd03723c1c6e38de3031e1adc0aa815d02ae49ea35bc0692476492c35b80cf04f6087c72d5279845a49cc14286650cc249e293dcda11a86017c8fe5267845a49cc14286650cc2499c93cd2530649499e6b9822d1c0a378c0c792751cf619ac13781e11cb609ec035803701d2492c0488663037a06e42028f071b8e3bec91d810f0982499a93bc7f90e0d49d66b9822d24e63814074924b050a024412286650cc6198412b82431c5e00dc0238de3031e028c36c86b30e0a49d419281bd037210147838dc71df6043c2608184a4eb08b492992738cd61994136827101360a2c938c1e3048549be20386630cc2327c211841f1dda3b7c78183a724da491a3bec7f70ef949b6222806d0362033c37286b30f22139c22c5267830a033c38392658ff21b9a116c22d1d6d493638881cc8d6f043c35b523fa47e063c04c8d72845b493473d86650cc208b4012806f01a6037406f8d43064a378c19a8e05247e49b4753422d8cca1984933822d1d4e0cd419280d5054508b69268e7b045a091c71782491ae6016c04c92671c0a49946a1926d031648cc05c526d80ce03d49258275012a49ac0de81b91e0e371c6f1923b02ba043c06786b78dca1b9c35986b70e221c1c0e684e7030949ae33292698cc20ca2932c05b013219b407d92650171499e116924d1cf6025433686650cc2035c06d80e104e60a3c1428e5b1d4e077c12382491c5e35cc02d80b903160c841958e050722350c932c08702e2066a1c8c39102aa058c0ae8da11b8e04540a5439181ea492c03581cb0e221c5435986bb0dca1c8c36880cf042e020403c855b072211440218eed1e06471476f52638dfe1f4c3945261828e01e492fc6fb24bb1fdc366525b8e2649663fc86f2a4af101c1fc525590161f82929c3351d6d4936332809b2499493e20f84009097027420248478d861caa116c6630cc227844ea822d037a13b4783422d8cca198411683208f97203435fc7ff0f9508b675b832b13ba19944e5884d249e39ec11688471096198c4ea820f0cc20cd47028ea7248203d4781924524760fd435f8f071df613f422f8400a4a31cac06786c30dd9493e332924d851608fa107d24b1c09081e1038021041d492e0d28de2a493077c10a52478a023c1a922c29d019e1cfc921c7f70dc9490633180f9053a1cfc35986e5019e110c22292388d7f198c33080f5053a1cfc3a286b30d7e1b9438b80cf24763c1c27e850303a2378c91fc18b031a063c6d08d73247b016405c523b8cc6113422592399dda327c77d52378cca198406e80df065148d69168e2ea4671994330923181aa035c194522f80e60a3c916c1e1043d0236037808ca45720443edc5d30d931b243ed52298cd618242fc805500ae155a1cec0750739489e01180370409466602b91c290131a0c365c8090d961fee3fd8666864718948cc4321864603841905219a4321d6a912c1eb03da1852911c62524391ec63f6874b8ffe1d2a363c7ef0d8e1dac197450d8cce14343d887fca443079c01c521f8c621a123aac80b0ea91ec63ff87b0a43b1964342521b901248664058748a3d70b0c3a6c66723d61d3290bc14505a11f963f285f48f331fc43cc52158cc218e434d47a590161e923cfc80b0f3d484e33282f105e60aec11e52118fe21d32907c4e1241b02b40ce423b851608ea905c2890479482632c86810ba2202440587d4a40f18c418082cea40b007c01a8382a40707940f182f4a4030bc417a809b03c60a2c11e51ff862a0bc28fec06f0202021a8fdc35707f9327e04e83570809326664c858d0b2a327a64ccc9b0b22326232ac6a90ca947e68fa8f8707663dea17ac66505e9479e8f386528ec31fdc3b051f78cc21a9c33d51f5878a0ebc7bf51f38fa61bfa8f8c1bb02a547be30c854323db199c3dc91eb8fe220020f3c1e503ce18528f4c0750735479e31c84f8a3cb01d4326863b0745478e08c847ca3c31aac32a51df8c76194a8eec035027d476e26e8440a3b301bc1ef808aa3af16fc33d51d58c3e19528e9c61f0c721942606c6610cca30328e8c5af0b5218ec32886690c29473e03781010115473603783dd0115472e14385ca87fb02741fe51c98a22143c33d51c79a66130469e51bd813a0d448de51c580ea0f341cec34f0739470e037810307b6022a8e0c06f07aa0e728dfc06f02060f6c04451bd88320ff28ddc3d5073546e6333832f0ffa1ffc3b451b78b7e182c2fe91b589c219ea8d9c65d07e646c626191af8cce1e948d6c80b0ff546ae146823ea35319741f985b6a34f185c321853f234b1fb43dbc7ff0f6d468e32e824f2343199c39d87dd1005467e2df84dd0cf5131e32e83f3098d46762be8226a337118407151998c861a0c3f59197901620228cac29b0bb1089e0f48289044d464e32e84e708e6130a8c8c29b049d463e22984571929) (ReplayFast.packedGroup 6 0x19c040523d8cc6198438387f90e264bc40e64e118656199433086ff0642057407781a31b9e38fc049810f05f20c04708818b03061c1c5fd87f90e26126c0e64e119b9e035406c866d0cc219a4332899f031a063c0e38d831aae301c02c80bb0a3a10b422d8e4307822fca37fc32b02ba03bc0d18067269638446e78093261e1bec37f87f70fa61b34375923d019e4b3c7049329808201e2967c0ef01aa03640338079007600f46ab92a5017238dc12d92cea47b48f472a81bd1c7e0cb49948e369c23068c06a80e126a238441558dd49c23068c9a88e1102ba03bc033930f0df61fdc36692ff1aba00f403c535182ba03bc13b9260a69f156c2e6534d9cf64c64717534ba69619b40ce8e1180ce05740d1934d261e1bec3fb86cd0dfe1f4c394815d01de068c07080670cc2498403c827704f6001c0208e1104324cb42ad85cd1cf54d360ae80ef03460384930827704f637549968dd2a69719b40ce818b02ba03bc0d180d900ce198c6e78093021e4c3c37d86ff0dfa1fdc3e987e90d9a1bac3848183030a4d2c7258c9f0802493c2118e471ca2390c1d8804300f54d2e04981a3098239540de8e3f17160bec1fa80cea69309f413a8e84a60b03843309304a68f038433084491dce3c1c9a2c57d0b994d0e07086610b92396a91ec66324794c160779304a46b038406e9234a51319842b685cca4c3019c94487af0e560854009800724c14a2603386d50e024a229a0c0e10cc24c1299fc6630cc219945df82fd16e14cf63e98764a5cb038433092e4a677112c0675271a4763c1a932c019019e499435a47358f5e1cd2708c6651c22397c04d9270a673045499b5335a66a378a98cc1e326314cde03881bb02994cd61728e7a8eef1fa43bb533383c609b2998c1151c15053e038814e8f071d9c3c1532f866a0aaa996c0990cca096411f53298cc24ca2995c11502794ca672d9327850e1722992c7af0e194a7e94f80cea647016c12d932183c6081298fc6e7019d4c7672f82e51d094c6e04d92f2a633199404d825704814c5e95c81caa62b0b940c1531380ce039c051807b26234adc36e530f821e051a986c2e5045d4b8e03992e2a617172475352ff81c24bfa984c095045d4b8630b92e0a60f0a1413552f38cca4bca982c5c91c094c0e03380ef034e072c0a39301a4fe1c5297fc0d505554bf63cb87670dc54bee03a92f9869e0e6a97bc05f02791b8639a87af0dc14a9604c80fd04c24a9297ac7ef0ed54bce0f4828904854bc628184f8a5df1ebc36052ed84c20a9a975c283043d4ba632186670fda1ffc3fe528381aa037494152e780e204540a752e58b92371a971c28324594b8631286428f4f20343ff87a68fdf1fc43f746ed8dda033a96ec61d05660b0a606c2431cc52e2e195866517164b7460652df8cca2fac5c5c66117160be41828c4c971719845ec82fd17154b761808b78a5b708cc39987e90e4e4b6694992d78ab61712342c62f09d61a1296ac2b305814b4e14985c88de71bcc3fc86cea5a311c48d651c7a38e342a967c27504ee38ca91ec44d08964ac26bec0fb253935e606a80d92479353e6be8d791a9606346a74d798326063c6bc4d7d9afa37240c88d50a59b199419452cb8cc2199416a8320a59305ec963c293258b19842e44e0b80e206e40a5472f8fee1cba6aace0b1aaa3562961c0fb010d4b060de8500a57f198c7368c9f1cd14af63f487269c1709341248e0aa57705bc04352b98e2a4ade3f486d0a56b198c6998c9f1a5d4ab603592aca56705740e552b19c96327c72352af8a0239523adc80b0eb535561238d54a55b00fc03c46db8ff21b6a8d6c5f50cce46b43f052ab8d961a12911c6170d96488a954d1970f6949562fa92550f694a9e07f92a580b602e2951c06b25254a860d2818f019e029494fc6e50fee1b6294ec09900a202e2935c0710cda1b14044816b03351b16336805100a6067a361c783019e1b1437746b38e461cac35986c30d9a1e0493546bb8d764a6e37480cea533033c37286e90d661aec366877f24d749ac03e52978fd21dfa94ac06b00da391a949c1df042d493e04c8663249d4a4633186610a014a3e7498c9f1d194a3664f8ee6a517376c64f8ddca51301e40028146a50f01548ec528581460a7436d87418ff21d02941c053010d4a0604e80e2a4fb49f4067527f8fd21bf293ec6eb23e6051a93dc3d50afd1d1e3618746a4d700241cb5253812602546e9524b8fee1bea921c069008203bc0ae924180f248ce06792430d991c2e14786b780e6087a116c7d30e1505ee3358665045a1adc04c817b041e0a3c919826b03d2090a1c8c1db012a10b420f8edf1df6013c1a48018841f083c1c88ea724671994330925306413ade142926a872305ec72d822d048a19ac14b826b1bc6024c75b839101ea381275bc66505161adc04c8243005248cc91d80e3037a3c1a1c8c27700d61994330839082f71adc11682450cca198412d82611cf63a9c04a827502f6068c0de81b91e0e371c702923b00d203d41c8d24506560c820bdc6650cc205ec147832882f7381435b822d04c23a9c75b8d4301e2096c73d8e5b03be01ac1c8818b1bc6016c9198099017609d404a82450cca1984925832106560a74920873f1e061acc216841f0d621cbc76f8efb045e010c1a4817b0031497692e87229d6f1adc1c88de300b6)) (q (ReplayFast.packedGroup 6 0x37f47368ef301de026c979828d04860ec472581e304fe3884067804107e31ba495b807c87373c1c24b8dc687233b147618d5f09824d7a1c7ce731ab239bc260924f1cd905f6982838f01c2369c0be8ddb268a378a164cdc71d9a043c172818882fb068c5c581bd037638440be839b26d105f67088b8b037606f40be8da7071e4c6c92981a300ce198c3328bf70592371c766810f05ca30040c487091c0a48e43f4818f08860fc435c8d731e062fd41c8923485932fdc70880e1071e369c5c581bd059205f498d92530346035403380cf0dce1fe438387310ddd2fde708936897170e3c5c58e1101c2369c0bd82c8971738441c78da7268e05f498d92530346019c067817b0dce1fe4398870724a6068c5c581871cf60b947664b8b8346035473d86ef9c0a3b3491f82e5048a0624009822e859b1bbc06742319b8613046df417d9b4e0e3c0d180e126ea06f40dd817d059a08c49a2839b9d9a0b946e3839b1c0908c60dd81bd1b4e0e3c98d9253034637e46de823102ba48f2166d31b1cd24d1473d42c9859209f475f93451d990b2698d8e631cd24d149b642319b7a39a475f810f262905f61648e111c0a0e3c98d8da71cf60b3492980d500ce063c066817d02fe199491c923f1ae6110c1fa83ef048a09847818bf7046238bc1c887330fd21ae2164d375037606f41c7931b1aca0b2437ed36d1d990b269ba81bd037635941c7931b24a6068c03380cf0dca1b9c37487f70ff21fa438887310dfa4da4702817f031606ec0de8da7059a0e3c98d92530346019c3318661031a063c6a6815d261e11cc27c850303a6195c67f8ecd24722e2c2d882c89a9b35dc6a692a51af14da61c78e1da63639ea6b2c18b1b4e0b341c7931b24a6068c07093451bf236f47348ebf031e09f46b292a5248638729a3c0e10cc64b1491d8ee7268e4da29bacda71c224dce78384c12473198c91c536b8cc63afc7628c9f09823b026d6d2bf098239ca6d3ce1102f64dac7088ecc9b1b09141534d799b5a35346d38d7903b636329b5c38f263638449b58e7aa6e30eb403e536b9c22378c1c7931b24a64dac0d1806726da033c37387f90e620b949b9822f048a4dc29b9c38f01c203740eb821ea6e30b349b7c0d501c20a9a9b6c27d1cf54dae708838d071e4c6c0d1844d088a4d8c6f18e7b02f63c1c781924f1d9a06ec6b982e51c0a371c0c7839b82ba0e6a985c4051cd90b3616680e10cc24c2a9a2c66126890fde13e82e5002a005c0c483f704650b3607086610b920b329b2c3b72533019c94c42cda6ca3812164c2cd059246b29b4cc9f1de94d961c7866101c217240bd866906824d9498d866b0cca3b346f18e7b156209ac0f0838f26cf038406e821ea6cb198407085c91d9a0a6c3328a150cc203842e4838f26364cd2981c15d26054d8e77684491df54d8637280cea6bf493c7604ab1865a0b94558535da69209e4731438f81c219842e4838ea6b70b942848be4a6b3494c6e9935383be4ca2945c66308961134945534385ca2ff2972c663089611347608c9f1d7d0e3e1c781b925ca4cfe72d827f1d994b9699f838f03724b940d180e101b2019c3328e5b1bc638147668f072476024c06786e50fee1b349a18e7b0486078c71781690da14d0e6f180930346019c91d80cf0dce1fe4398870701aa036433182e503be08bc122923f0306061c00284c11df6327c20084051dda101c1a892a11dbe35cc1d6924f24da3c0a946d28d1de94d0612181d7042d4cfe0778e04a653494410b52e583760e3e1c792e4a5e303842e4438f871e4d023f1c7ff0fc617d2976c6610cca284c70bc2fd13f93636122822e9707198c3308665267e0be41808c028dff198c3308665170630dc1828be2871f0e3c07086610b9205ea37dc34f07051b460339328871f1bfc0ae80ef0346019c1c786d126a236346eb8e85021e4c3c98186fb0316063c3fb93531abe1b3403d92a50082385a6c6c6d1034605741c780ef04fe4982368c38f028606fc37f815d01de068c07080671b9e38fc087930f0da24c0c37e8d57031606343f48d830ec635e46c68e3304fa0c2e172830a871f1bfc1c793429c2303849624d8d848a019c996825b1c6e382413c8041053a01e4606d2b70e851b466e780930dfe057407781a301c20364332818f03960e6c38b82e50fa638cc36f823f048a00f4051439b821e024c91e8182871f057407781a301c20374033866d0cd20b2c6eb8c0d0126043c6c6818b033a4bc40e583410e2a1c5c99687e90fa6398c35c86d10dd609ec0678e1100f600641d2838f068a0e6c75f4e1181aa038402092ed1c2d36361658d8c8dff1984332832b0dfe0c8470882cb25e236366068d8d028606fc9abc66d0cc6198433493558a3a13e26c6d3531bae043c0498143037e057407780d900ce198c330935500f61b343fb86b100320d1420284f91d82140c6c6535581aa036401d803d0086357c9aa8eba9b1b375c04980ef0346019c03d86cd0da21fdc3f486b10e2a00640e683491b1a3aea606c0e101b219940eb81df18194d4e1d2935307823aea6c6c0d501b206340c78d8d1abe01649aac42d01754d4e06e849325f23afa978c6650cc20c84165815d01de068c06e818b25e2073438a87e90da24d4c1d2849307823afc97c8ebaa5e319943308321028606fc33192f0a6a705749a5c0ef259f) (q (ReplayFast.packedGroup 6 0xb9420152718302024c0338189000a01f291dc1af08053b8e1d8809300ce033c37387f90e0e1b943fb86cd030201f40028403266a062250dc2e514353ade088809300ce1984734877f019d044608882831d6e4b1491d92709d6f3adc0888283263601cc0c0817d258a100c73d86630cca3b8a979c0cf26861b9a771c2e5118e038c0828f029d6f0444141817d1d6e06bc9794cff8a0233fa75bceb7022205f4330828325993ade7718eb724e305f43318661248d3b8e088931b0126019c75b86fd019e100c272930a9d6f3bcc0884df3a602074a67fc1af03623b123bfd34f0dd21fa43bf86e70ff21c1c27786bb260a3b02601c17d0cc20a143328325066a37ca089c27b24910446088817d1d6d04469a0817d0cc619840888501247e49c2088ced5247e396c0d7809300ce4c5491f933f019e04441c681128cff04149964113835e024c03380cf0dce1fe43c387310e0e060433186651e063b8c91c810505ca077c1fb83f9118e061c11784070142062c12280bf1ae5044630486010b123bb437387f90e0e06bc0c080930cc6195c33086651e0e33fc77182e5180606245ff867f022604442af91ac9803300460181890b6219fc089811123594d0e3fc8786a62b3b5498a532d81360a040714401813a100298ad315251a4cb49a0d23f08054a36331844708864a32996d23f267e024c0d780672616033a993c067019e1b943fb86cd00fa001c9945315a47e100c91f933f088a024c03381af019e48fc985c44f0cd219b428c81810cc619947838e051dc614249a15305835e06040498015069606241728ecc83033b540c04d5f8cc2357a979c6610cca06941948df4a5b703f494952998cc6212a91bd23701c54a4e039828301c549be6f583911aa149b673d83911ae549861de8458a4a70a449a2523f8cc24c9a91ed2b903a548d63308ee69de70a0c9624d7780ce35da773c2910b913b8e37487e90e4e1b943fb86cd1cf6026c9798e5b05ee4cfc0be80670cca4d3414081d90da2090c10a8155005200cc165814b1b8d3b5e16592609cd309e413f8e369c8f019c3328e471cd2026c14693409dab198c330817d0a013b366a68e6c9bf305540a8439185024cb20c0c18107223c1a6e1c63723590e460c0840307220b942768df8880b370c2024df98cc21994512439183020e44201c17b1d990e461c8840304e637e41408ed501e203cc721924f1d353b560c086630722327c04e840506a248ec0d8809300ce033c37287f70d9a392e0338eed1dbe010c9b84df9830239ea201c391030237e470e84029c4301cc1124df9813a05f433280e501ce03cc1c782431b7b00a4071440383020bdc99f8391247606c40498067019e1b943fb86d908051cce01e80a688070274049817d0cc6199473d823f0486091401b81e3080638bc203926f0082029c6b9439189823bec0c0c09300ce198c0c083911b7a027464f8d79080a3b9c73983511dae010c1d68df91dfa493c6b680e7258a09cc14382911d3e395412481df045e01f495b87329bf3024c03380f3088a4b1413982931d8a06bc1f84dbd8722060404980670cc23bd49628273050e0a44149828d1d3e39547628e7301e2077c0d78da707ea4b6a6d3c0670cc2369a277c44300ce0d2c27746bb80ce13be1d883968723024c33186610362130496280db04e60a1c1488293051a0e442778e6326d63b04742840108321014078834525ae1aea277c391089e4b141468291050e09cc06d84c10362060404986631b7a327c200924f083210141a28df91c86019c33085c50ab61aec72384ef1d191aee033844d0d763882721c0f101ce3572710c0670efe1c9c1cb83ad2526390a6fcc4c10362024c033838f257e3994073803d089a38826dec28d05220a1c13980671cda3a4c72580f109dd2fde078844d0aba4d92277c1df0cc217142ad821726521c9c27787e90e661d8c117829b06190e46962829304e6036c260866307224dac7608ec30802101c5fb4391a58a0a44143827301b613040d880930cc619841c88dbd193e1004202840706a24b5c6fc4e21875a0fc61f880ce9bf306c40498df91d363b8c76a80f1089a0eb494c4df98362024c03380f3088e2fdc9a98e469b7b019c3308ef31c9603cc22381df1b4f4b5c9944391a58a0a3406f84c103620e425c5c6650136090c0148b8a9acb09245584b8b8cd6199404d823f0486038c0f18da68d7305540a643918d724afa0c0c18107220a4c6de8ec4872305f433086651b7a0ca4762418182fe060404980671aca2e2c22792c504e60a1c149828d0722398c9728e8501ce00f4124929f0145370e01580e297173594049866d0cc619ac6e1809d0802101420383510882027c962827305260e445c5936a9b873594260817d0cc219947608dbf85260ca26b2c4c10cc619941728d650052009401580df04864c2a6dec66105ca1bbc7394d658cc20b946b286ef1b59369e07f82709af3199404d828d048600dc33184049aef156c9944d6585ca060435cc44d0982024c03386630cc21ae42278d4d1cda37ac1c7809d080203bc01e84072542357e13985c89a9b1984377c28d0b911ae622684c1012605f433686630cd6199435c809d08021014203803706a2110404f86ef17ee0e3c146824297ef024c5c5c0f3076249b2377c66504e609e4071824301fa397a35cc0670cca) (ReplayFast.packedGroup 6 0x19941728bff1cb6157478648c587be16a4914808a8f0f02046a1477f8102343c07b8d388e4748fc73d408782d6021a37fc051020201c404546f789823ac2361c287055505f63e986f6810302040be829302f505f6332817d24d202020c0c285065102060408dd7030248d436141818dfe060473486c30cc6327c04080670cc235e494c83511bb237546ed8dcf1ba6010c1d680f100fa1b343fb872325b106060c086c28e7f0cb40e54181a46a06021cdc9cd13960bf44f041818dfe39a4040817d0cc619846ee8dcf0a0202046a68dd303be025c6ea80f10cc206046ef928b07351bfe91f86c28dfb142470246c38102378a35cc77d0d9906060db8dde8223019c04b86c309dd02060be808101ca04440c08e43013205ec14992368303044404080ef1805044608881810805195e3b8876f0665060633286630302286c04080f101de37bc04080e701de49ba088d23f010203c40be86650cc60604079811114363a12040c08102f64b1c04043f7865a2f8a040c08102fa198c330865725ca1404762424197061bfa0a5c32d0dfd044674d8e5f051a2e2a040c08102f61984040829302fa4b32040c24108061ae412080811802024c03383f70222052c98d935d019e1b9c3fc87310e0e0604331866505ca231c0c48187002604340c5822f048a09241238f031b4235cc717805f0df91ae60a5931b1cc6195e0888181059319a45c183410dfd090691a814b9802024c0338657267e033c37286e70fee1fe436687070482100c600809303020b940c480050212199433188c502fa019c03c815502960b22120c6b90102300404980670cae4cfc06786e50fee1b34088818102fa198c1208ec31d7e38fc7318075193e2e2c76080d70e7e471475d80431abd1cfe06786e70ff21e1c30486010ab6160499483d319fd090632b8e5b0d72300404980670cae4cfc1fb81810e7e026c3bf824101be156c1fb809300ce033c37287f70d9a48e47768dbf1abf01f41d283a08e7f195c73d42418136033c37287f70e7e199499481d717060904122829c8eff026c1fb86651ced1ae60408c010126019c32b933f019e1b9c3fc87310e0e1b943fb86cd07ee0e3478186b92602060404986630cca231c0c48187002604340c5822f1b42392c122824900c235cc37ec0ff01711ae632b8e5b0222020432b8f0318024cfc0be8e7b1716035c0c080811e060e340498067019e1b9c3fc87870dca1fdc36683f70cc63b547258f07237a2fdc77d8f0d06960f6435c46579802044404986610cae4d2437e8d5f0efe38fa6afc09300ce033c37387f90e621c1c1fb81810cc6199417288c70312061c009818b045e091412482471b4e357a37ec0811802024c0888657269219843bf8e508caf195c6a68e628caf195c60086fd07ee09e46a692bf1c664b5c1d2809300ce033c37387f90f0e060433085c90b8a035c6bb8cff88ce005c92b4c01835e06946fa46fd8dfa3004088934907ee060404980670cc6199406786e70ff21c1c3988cff1c7e0b944638189030e004c0c5822f048a09241238d5f9aae4a9c7044cff8dd21fa4393806719f3198496c4c0181020604331866514363b0a37ec1810126019c33186610cae35346af8e63035e033c96b86e7074a0eb43fc8e650e0e1e1c8de93050b923b3406b86b987f2101c233465787ee02043328e511cde3b0c13f809b051a08fc0d78e4687ef4b240888ea7246a044474281af19f2060404980670cc6195c33086651cd2033c37387f90e0e1ae41fb8d4d1daa397c98e8c011d3d1ae60888e85035e353472f83b50d71020604084451daa4a321fbc663251d02066d8817b1b620fdc0be86630cc233fc6d884030dfa026c6d8933f0126019c06786e50fee1b340408db71dda01d491c8dbf00fa0e941de92f91dbd36fe0498067019e1b9c3fc87870e0e060401d8009000a00f41fc81851bf235cc203818b048a030237ecdb1267e36fa1fbd31b0dfa100c0d7809300ce033c37387f90f0e1cc438386e50fee1b3498d83f69cef08fc723c2451bf3024c0338181170649126dfc09300ce033c37387f90f0e1cc438386e50fee1b341fbcdb10102060491c8e7b266a0fdc938845307f136de0888ea71b6305f433086651b7e48d40be86630cc233fc0408db1012619846db8e3f1a9a09dc3bf8e629b6f024c03380811b6209e406786e70ff21e1c38386e50fee1b340c086630cc217146db82e524e2062400a801308a635dc1fc92b09b6f198404085c50ab61724146809300ce033c37487e90e4e391c96b856b079239da6d8c111012619847428e8d035e35349298e5f1c6e39a43bfc1df073735dc2e240818efe05ec0be86630cc233fc3bf808126363b8a040c77f0126019c99f80812476033a040c3b102fa198c33086e50fee1b34280839b00e205f4033839b1bf202023bfc66125a648d40be86630cc233fc1d88111012605f403386610efe4d2406786e50dce1ba43fb87f90fd21b34383872724e20b9471f9327249202042ad81550b9a037c0a281511b6d1ae6049806702224d2406786e70ff21c1c37287f70d9a08a40c0817d0cc6199498e88c503120424002810f00f61ae46d8477f82223adc3bf8e6904ee38fa3bfc3b10126019c33080cf25ae35e4146877ea5af024c3308e3325ae4c9a75bc1111d0a397c6bc828d1d6d3b8e37e8ee2a603)))) (q (q (ReplayFast.packedGroup 6 0x33c1128391263619a41a0838f0cda198c3309354871f231437e82e51d3e3804196838e8d8b19b4331866b0cca014c02886c500ae353c21f899913360fcc4cb4391a46a033a117d2350f0d08961178391019e1e1c9ab810105064c6c33582a725c608941374391a6820e4491f8efa8723033c117878702020a0c98d866b25c60e44112826f054d0896080828300e61824300805101160f7c1ea857f04490e4678386fd1cf508be77980cf819e0e441178de289fb026c8d543918722033c6eb8dcf1cd237546e480f50352377c9458de300d619842e485c5051a156c9ac414b80ae46fa067c14b07223b040678402861718c48d640cf9c7e08bc0674241851a1732118c06f00aa022a117c66125e24a42067cdf5034a024c762844b1a9a3a1407a806b04ee033c37487e90e4e398c13b806b19f1052e1178efb0462038406c866907220d041178665029606ec185823f1c0a09141208e69035e024c753832d01ea4b7c1fa8e5b00d64912185c669068239a47538e05048206bc049832d01ea4b7c1fa8dc700d2033c37587d30eca06bc72d8e7b05960c2a0a5c66907220d040a586fe87ef0b941c78e05065a1bfa1c7c6630cca33fc5f14231845e3bec1c8822f1d4e4a440a5c391045e052c33483410dee38020a5c66906823c1c260814a845f353433092f1072208bc73682e51d26198c3308669068237f419685010cc619945f1866117de13b477a422f845e0e4473481af0126020433186610cd219941a082311a2a38cc71b8de900de040c172832d01ea23045f58be307e60fd42608bdf019e395437284fd0fee140c22d871103a2074c0c6818f02aa360c6ab8059011108c611786630cc2140411842c98dd6033a118c06b0cd20e441a08e69035e024c332823100de0fdc028838f05ca1bfc16484c11c020cb407a8beb07ea033c37587d30eca0c2c5ff86e71d611bfe74f86f7898209021c7c09f0cd20d042278e5f1bd60e3c0a546e782de4b0a1fbc66d0cd61994136819d07ee0b9437386f7098238046b28d6c8def198c3328be315660cb41248d508dcf198c3328def1aba3a7c0c784c113310fde3318e5f1ab237ac739818f065a13044d042318102198c3328d171a3a343c8e382e507ed08be1178e3305ca0e4471b86630cc219a433283411bd20cb45f184c1255d08be1c886f71cd2198c330866906821bfc28080fb00d606bc04988c505ca077c4c786e70ff21c1c398822f048a4a74463818b030e060c0878230931f263c74d8dff1dfa03d499d498f8886033c07c80f71bdd231e07d806f0cda4a740cd811502d60532462c6690cda14643318e5f1bd639cc737832d0982142461646ff8cd20e441a0866d0cc61984335843d033a1404335826d0cda198c33486650a321bfc17288c7098226645fa8bfd17c62acc05081c71aa11bfe334866d0a32397c6ac8deb1ce639bc205832d0a12306237bc0811a2e0b9433186610a0223121c8c6ff072238446f1439187222dc4201439196e23bec5b886f70dfe038406c86090c0219944c78243006e0e4450d87868723199437f80e101b2263c121866d07224c643008b710dee17e430486690cd61e1c21e8da10b02154c3268f031ae63c342058c98931f1bfc5bc898f16e21bdc06a80dd0f0e4d5c1ea89cb0cda067473d82e50cca396c7028d731b8e0b2c0c7898896f3263c6db4a1b9b4216048e0498f96e21bdc1c686ff01aa038406c86650376263c3c383d524d62de401080510486286a5bcc0d501ba022a50dc6630cca39ec17293731332286c702498f8dfe06ec5b886f7071a035407080d90cd219943c3898f04862e0c19f82aa931f263c78386fd89821bf25b8ce110dfd263e334866d0a32198c33086651cde37ac6d68e730a122ed4667830517f9231e3328d6d1c023bf40c7840b132d2316334866d0a3202043318665238e34f469c8d0f0a122ff237bd23f080648fc77d8b710dfe48fc06a80dd0dee18043048589010219b433186651a86396c6e38eed118a0b2c786855d16ee2ee499a817f072206744c746f78dfe48fc07080dd01b219a433281bb0f0e231c73d824317060cfc37b824096e348fc77d923f267e369c6d883910c0218242c480810cda198c33586651a86396c6e38eed266a0b2c5bc8b7116ee0fcc2ae839316da3c345b583dd086d36c69b192950cda19ac21e86651cb6371c7818d731b620b2c20582e516d936de0df86fe9b4f1bfc91f933f26c64a5404980e101ba0364334866503761e1c4638e7b2632090c5c1833f048213047148efd1c020e446d38d6c9b63024c781926d269a38146d3c40b01da011c9504da1820200a40108c0187ae022a5c1c10117051bfe33286ff01360a04121802918021e1c6bbc10101c5357e23791ac99ff13047834c03820a038a600c6ff05024b125c5c0330052054a5c1c02900424aea391d29f014d1bfe37f923f1bc61c8c2018efb17062e2a5ffc4c104620b2c72a4b8b85ca198c330866516e21304923499593120c044ca4b839cb60b2c6e349cb80a2022a37fc723247e378c4e587870806378c1729291071a040433186651c0a4dcc37e83d524d61bfc4cc8a1b831e35ca37ecf070cda19a437e49cb8f0e100c77d80710cc6198428088c78c0218242c481010cda19a47768f070982231c46286fd8a323c0c331866505ca1bf45fe48c78cc6) (ReplayFast.packedGroup 6 0x6f45584e9f8a16116274dc11502a53a4e0dc807115613a3636d87129d0b1bd436e4e7b878e142c9678e77a5720732739c6971c6d39be019813c9b9b4adc37a8dcd00f539b615982e69cd334bc90c82e69ccb103c0524e6381ae035418f4e5f8206476272dc03704153956160874b0ed20cba728c50b039937f62a78dfc9c971eb4261442f84ce19ea0cbc0ff032e10bc05d4e478eb61fea721c785249938fe29d81fe9c6f0a4c2e54e33890604ba717d20304093816702831e9c530d3c1d14e1da56e01f2708c6c10e91382602a92669c0b0a4c34c4e01868e0e5a6ffc431017937f61a783cf070d37e634b8293064d37d68f685409bdf044c9318d3c9bd7153c1c34de9837205426efc033027d1b6608781a50db21b7c37e87170306072c171832b063d376e95b92ce9bb34adc03c4dd78a9e081a6eac0ff085a02f26e7c34f070d373624e812e9b93199c6e3c76f066136fe1aa83530c2936de0d887849b631a8c8e94dad8d961a026d3c05324cd3686941814c9ab303ac023824d1ab1360e1eb82309ae71e344004d6d822a05326b2c15d1a79357601191dc9ab30244942472381221c8a6abc06b2651355632c92aa9aa303a49504bf784ee2fda088c44902211ace03686b29a9f069c9214d4d812a4c326a1c0f324c1300632c92229017024498943238cb20c8a403c61f23c9201630f91e69007162c8fc47ff8cca48023fec07518011fe603a8c028fef069c9a846bb888a1aea399c0910e651fc602f82048fd3196490f47e5878e47d23eec66523fd1f4e03891f080fb019c03e407980ce01e203fc06700fd01ee033807a8b6f196c2db45b98cb616e22dac65b0b6916ce32d85b28987197426145418c3215020c1c093030508560358214814f02440534185812606120c4c09303110e5e03683968147024405141878126061a10cc06b04310876035821c842f01ac10b421b80d6086a0a3c069028d0fe604b83f8814b024405247cf88aa1042162c61d05890b0e30e82c2858f187416344858c361212160c61d058108ce04a82328c87185c32146818cb21a02173c65f05cd131632e84c485d7197c17542e98cbe0ba2341c6590d051a1e32c86868a8718642a1453d8c3214f229fc6190a7d021e03880868f931fc43f247c38fe21f0a3acc7f10eb11ee63f887b88f671ffc3fe47398ffe1ce238ec7e90e391bd63f486f48f0b1fdc9b046b18fee1ac23b8c7f70f091dbe3b8876e8ebf1dc43af47538ee21d4a39ec7710e791c3e3b8870e8f5b1ecc3d6479b8f661e6a3c6c7b30f191f1e3ee87ce8f8b1f743e2478b8fba1e2a3ddc7dd0f751b0640586c08f2f202c3e447678ece1e5a3bdc7670ef51ebe3d787c68e431ebc39047a38fa61e8a38bc7d30e2d1ad63fc86b48eeb1fe43ba471b8ff21c6a333c8070ccd200640286668ffb1ff433347e79006199a3f0c8010ccd17d63f385f48d831f842fa40198d82006235ec6bd00311ad635a80188d631ac400c499981de019c4cc411380d6044a69ec10f00d249e24cbc1a5132d34e607d805124cd34ce03992ea9a5f187496a46858cb21a12694c09b241508ee04d823a8cab187c32a4d258c3e477a690c61f23c1347603a91ba8183026406040bd813202f22a9c6210aa5345e039919c87ff02741ff422380e6088a110c0730441090e04d8242847b026c11e423f813608fa350c6610d411a7e330869e8d37198434d42f18cca0bc234cc6610d311a76330869c8c9b187c32644cf8cc6133a268c66309a1134e33184d2899b198c266415380e2054a044c06f0111023e037808e8177026405d40b9813202e205fc099017d0536038814c8aa318842a845598c4215622aac6210aa9155e3108556811701bc045464f8c3e193a329c61f0ca5194630f865085e7199417942ef8cca0bba26ac66309a90e7e03a839e874301d41d0420f87da083a68ac0812569343e1ab91e89a1701548e74d0982064a1a113c073044d340e0408d3c99ff020469c4cf9810234ca64cc0811a5d2ffe0408d2897fb020468e4bf58102345a5f7c0811a292fae0408d0e97c702046844b838102340a5bcc0811a152dc60408d2495671a9433d4ab18526038a50dc5bb0cf5272e0b692e6934305a40e6499b82aa4b9a4ccd31700f1265e049810d031a060a39dc7dd0e75263e07892ac82a301c40a848c78b7e09aa3a0c27901ea0cb414e46e780a201c437347318e821cc2462c6ad233d23062df84368ecb06bc03582cb261d1cae02c81368e4f055416b43a380ea0e8a383d3250e551c16339833c841f033c14286610b92083a37fc05523f9021e02980868dfb1fdc38246f7812203ac126804701451bae00c92ef0e55087e0398033043d1ba613786c581fa0aaa1fbc035071108260408d20819f033c1048de307ee375c6e48dd5065a19a41a0829100e648b46ea931b1ba619ac6e6826b048e27322fcc07324590fde104923f1bc50e460f082910d6d0e3e14182a6845f00dc1c4422585064a22104c0cf041248d42014209819e082491a8efa8413033c1128669068208bc1c8838f1c3a0b943628209013208bc17286c502064c6c03985f90cc61824330866b2386022c1ef855107ee1b9413580bd08b613e2372c1e10415082698d866b04da040c03985f90c12470c04583df0aa20824335826d0cca3a9c7028d55156108260f08208871f)) (q (ReplayFast.packedGroup 6 0x20ce09084848e0b207441584a5104a027404d883d09ae1374419822b0e0a20ec7da88368e0b0ae430b822b0cbe0b9c33382eb05ee1cf438288da906720ac252881d104a20f426e84d71082026446f8839106520f641e88b909b223dc0bf890305723fea45cc81d107a2374050809901363f7c8448fb6904b4d8441288b89f6b0fcc88f4c0189c210f2412c2b90c2e197c04c8199024247ac412488d89ca3002382c70501420a5c128483381423eda415c81d111a20ac4198099005a0074445813f025a223e80d9009031e3e6a415d3610962223a40ed37d103a221441588591f6a4d9624f888c9f6b3ed442b4fada6d63eb27dad38f01b600bc35b833501323ed40cc8fad10613ed6090936b26c24d944384fad9f6a3f241728faca71f026404d826d04d216f49bb538d8a7e4e2e3dd874ea7130ac409282c2a70f0ac4161538581320662415c82b10b14e0e090819ea70340540c78f92a6ff165443a4fad81323eb47e45089845642229b1c62b0c4e22ea844c83909ae4d8a80cc74d1a5d236e41b817f11b53fee11582ea90572074442882b26d620c47da822b10fd3f1604e84f109a13ed604d8fb51f8a063c0c890189f8b3ed404c809b1f2e06347e2489f81b6036404e86610652033a41cd089108120ae04c93610332048441292dd0ea6197c30b8666904b2294258889e903b0b549bd881c90470fcc261481d85aa20747fd8825094222ca40ec81d1072208c096882a9073049c092889e903b207441a812910713fee9bf802d05aa007409b937d013620ac461889f05723fea7fbcff71f1a063c7fc4ffb85861d249c081451ff60b947fb538185721d5490bc637242d4dfe16a84a110411e763a9879ca6f70264016801d027a0662826c01d005e08127d6d37b05963fdc82681931f594df606c802d02a515962b28614a6f70264841900503263eca723c7e71ba31b242e842eb8cbe026c1758dd11c8d4de690c826ea10b1f6c3f350078fce1eec29e4fb58132026c7da90850326401a45ec8bd060a246a45ac8fd060a22d2914c44924514dde00e802f04154ad62cf92b4a6eb494c2da53578fce1b242ea508982fe23e280ec65f0f650b9e32f82e69f9302647dccfb926ae40740c88fc89f733ee484447f58ea61fd29b9cd0b06854dc6235843ca6db0acc8f5536b805a007409f5369807a01ec9888732a6cb0ae430b865f096247ac44f536391e212c4481536181324d7e26f819c912b04b444a4fbf832606347df535d8f92203a9acc0db01a20a9a805c6c90fcd1fd63fa86429f73402c0c98fb8a6af06340c78f9ca6ab2974524836914790b9e11587fb0eb60b9a0f7c1ef03e218529a9c66f0cd20aec30a81f105e91bb604a82750dd94d460f08220a69f0354234534d820a11a277dc34f1df54d2604b844b0f094d1e13f81b725354d160ec81fca683016499fc0fd04b202f299dc62d0d054cd614082a6a34b469432153298a461502992d30505e94c7620584091f3d4c6e14d91b8a633174c36487f2a62f05847c6531585ae1942989c4c107f11b8612480a30dc24c22987c57d04414c3623891b2a6174c440514e33809a38ca982c09b0516038a379c3c109061bcc03d53018216043c7c746f38de604ba97cc43108d14bbe0ed824b26114bae06b86970b911cc613a829d0e624c22972c5570b7616f406052df8b6a4b6617b822905dd204e3d688130f561f1c2d992d78bc61a02156c0fd01790a9615680d705491dae908876aa24708ac89152d589c202dc0d052cd93f216544f94181868606e40c04eb19d620d0a962c45724113ac6758851ca587148429f52bf8f6e14fa95dc4df0a2d0506355867a8277050400f813aa56b0dec2a852b185160c9a957c61b0fcd4ab607f8468a5570b5432852a786ae0e7a950c53d0f721f321c5c61d0fcd0e061c0802307154a7e3f386c90bb14a7607f80bca51f0d441c1528d8c9a180c2a9528b85621d4c16052898c22155a943c79b10014a1632c87e0a5071fec3cb85b6a4f31f9c3e385b88ebb1d7490892dca4e30bdc178526f89b6133a936c2af058549ae2978038a4d314bc2968038a4c3025c04a85b6a4af0a6c1284195825a0652929c7c70fcd49363fd82b30eb60baa924c1e30479491e29185b8a48701ac3c09297108e4a6c0078216a477007c102523989b2134a2fac7c50be948de02e80baa45b017c105522986960edc911c3970d7201f290fc19301454866310820aa417010c07883c300f94806075840d0092029a8ffc4df034147f602183ad072e1ae403d51f9876a0f0489951f580a202ea8f8c2870b8d146e2df843e8a2b146c33985149d1b028c74681cca3cf04048e6c0572399479619681a9133147860768049081e029a8efc05902791bae3758216a3bb041415351d9808201f28e3c4bf09f515e601a811702320e8c2b9c5730af218521acc35b06b218528e1d25d042d46fe14283351df946ee6df8382a357156c1cf4dff84ca37fa8cfc051254a098405e84e10335467623884c29e0f09141034f0383b21b4492e82149dfb04141554efb879e0e7a77ac4470f093bce03881b901c53b8e31082069bbf00f403c47f180be377c3f84edf80f63b5698880a49d9b007c93342a3850e0a8a762c287054d3b0e28184fa9d8312fc0c44ebf837a0c7a75dc28505553ade18980e29d630a140de8c029d4f) (q (ReplayFast.packedGroup 6 0x4f1628e802b003613741c153c39ece0ebc7b453bf9ece124c7974f7d874a034c7be8466a76f3dfc1d48f76a3870ea47b14f7da6d63df49df91c3252301d40378d2d0752349a8e1d1c325224f0c8e4806f00ea037c06980290b7e10c4153823d1e3a3d8c9db8848a78701c403793c18752124c79851c3a522006c01491c3243247229dfd36b1efa4a441d2842b276a47229dec6390c994a4606e9290a777057c0d381d2a7731fd49c353b7849209347a453b58056006c3108386885300ac00d842907054ece2158466a763037c06982a6a75f01cc037802b2532083e1078cf8a75b39dc36853ab8596459a9c9c07500e64e4c88753a9878e0f2c8c053a380de01d49d18f2900e23ffc0b98161274f127441453a5874a42c29d1c3b500de01c42498f1ea743148c29f539f8a56154a9cec0270036138409f539b81be034c2d785bd054d35460498d50a11b09fc76b4fcd8a9e48b22c3c74b058d160e2c386030b0537ae015801b1bd53a160c98e849f7b3ef484681911f993ef60c9818d1f79056603a807120a205648104f398c4a1a02790c5bf016e1102789c74b05813c467888f231e1e063c7904f119e223c4c0c88f389e23064c0c68f10a73307ec2a14e85814a3a140975397804e006c0aa813d1e49488e00b8007244540d61c990349e4b01c40378f24a72b16f433d4e55856239528fec34723f94e4e03a807300de0ebc1e38f54a7234b0c9bed38b0581234606e84fe905b034c9be4827904e129c25588d0904f20b42518826a6fb168c235536b90de4d8e24d88669efb01d4038806f1e6e124c7be501b82be3cba792cffd20363c94038806f02ae3cba80dc0711ffa01bc79f4ffda03605740b18ffca037406c0ac904ea56b009c00d813ca5430c043f491d3865e1dbe3b78814a387006c01485bb0b7e0832890c0df01a60aaa88fc5bd0ab144762958584a163034c23546b38d66085a84ec397019a085a70ec4591c3a1e5284ac05101f60222386c4230dc30d441fe46dfa44a1ada002c2e504921b7c0c1800500261b8236fc70d045a1cd436f8d4d000e028a844c0b9236a02f280cc4c103111b8613a86e0a0130d7c30a4ffb84f608727efc06107113f1608e81529f6b03ec0454fad80be155a6b9c35f07fd26ce3f387c70b651eae3e387aa930b1e5c3a44923930a35cc4918129136535ce092812d12a926164a38985024e2cea6afc07100de05ca48ec073044200bc071491b8cca19ea48cc6ad0cf524561d183e69223014c046490b8be20b1247ec5230a79146626f851891ef13a447b85ef0bca16cc3e5868091f7198471b817a91ef13a440988b491e7186446e91ef0f660934478c7d70bb1236629588d891c71e343de48df814223763f3878b082d235629192a10b6522d627484c28f9f35cc3e748b38a4e16ca44fc5bf016e09b243ac37706fa00e21fbc01f07ed210e180833081830174060483d90b2207406d80d91086215c43a86390652173441e888890eb2074421864f10ae21ec31a885905720bac30f865f113e0264016809b005e22cc43a85bd10fe09bc15f88530a4e151c30a861d08da46b2459c87b0cbe18642908d5f10d1224e19e82970ba5211630e90189087210c42c82eb0132026c42285a70b7a09bc0fa888526c6190c3f6874b1a5e214a422c843103a036c2e391608fb31ee43ec484390862114448c59110f521162c5881d1a422212421c859103a036c06c88430c7a0ca406d885711120c142e491409087216432f82eb0132026c42186170b2a21d42de826f10a607d480c4843903a162c3278884908318ec327c6ab0c9d20de3f09211058113568e1807c85d7216440e885709aa1ab417588370ca2036c06c863b0c7217341948893107b0c148a04837903a1ab49b080db01b2026c41b88410456194431c8329108a0c1488e4837903a1ab406c8837097e05fc32886390a02427441e822b09da246a41ec09b212920de40e86ad26fa20dc41e822b013a23e426b84d30c0a194241ec0db01b2026c41e911c906f0bdc41593611f590bae26a936110ae0bac40e80db01b2026c44888431166137445a88fb1f8a0ca448e85c9106e246245ac89126c2210c15c817f1ff62462459c8e3014222cc11589189167026404d8fde89ab0bac26a889110ae0ae432f881d11e6186c45a88d50fce1f1c48c822b11b624542da851f0a4624442dd890b01a222cc95a846a91b3167c2a848b3813a026404d843b11660dec22b88d891b718d429391ac91ab02742368471247223ea45ec2b9060a0b9a45ac0d108d2207417584d51122242c471809b08aa2464459c22b224122362908619235920f68e983288e0b136c26844d589aa207435580d901a21c1431c883d09f61a647628342907b026441cc4db03391c1640e86ab01b6036441e44d590ae207406d80d909aa13ec3828639065220e484e913f060a22d40bf8844907320e447b84eb11f920e627384ed121d1c1640e87049057036c412c02f0d6d1356355881d09aa1942382c6ab0ca1135606c809d0c0a18e427f84d485d70bac24f88b285d720ac252881d104a20c4382822b0572026404d82eb1fbe063c8584705894a240c478882b094a207441287051062027404c88d511be02847db88391f8a134448d88bd1119235635684b511aa22e622d851c907b0ca419f483ba32e1a0a41bc3052245) (ReplayFast.packedGroup 6 0x3fc97c534580824d12732c0ed1cc9487e022921ea7df05c416b4d4d84fa3532405c03d10150c8e30b8322900b1954402536388864d8a9dac28325454b0e02293b49e431384790438f82020e3a6ffc58d258537e6148930e9bc70c043f44ddd837a37e26e9c0ff1bfd1ff608087fc8e67039c3994d798126025c6ee80951ba635e46f1539d81ba01bc03a8c990cc619849ce85011a054ef635193bc9f6b01447da419780b2065a90ac6a324294fae9f593ef01794fc620083ff06ba133a9f7c02307fd4fb6267861305e94fae06b823d006e0ffa9f4c28d01c521f632c87e690a321f442853e78c3a197c3f353df8c0e0bba43ed3df10f94f9633c86710a2d4f8e0fd8252a7bf025c04a93df0b6d4f862ce864ca7bf196c30e9252a7bb1f9c3c58412a7b7468412853d98cb64a0a9ebc62f0d014f5618a869aa7a70a0c7104131890604c29e8c033003e082a9e7c1e104454f363088584a797057484653c981e21aca9e3c1511d3605e29e2c0ff017d4efe1238740a4470a342e346b3a4461aca7fdc1df1ff54e9e352869c9ffb017c09f4f2f9ffa3cbc7fe815f1e7d4e8e2cb93a299db165c2c9859919d9200e9d38802a757040415553a985ea095c3ff47e5a74e1f947c353a7876a4ea29d2ca412747166453f4a3b86da0dac51d4c7d8b1a165c2ca8c7c98ef31e42c88c76a60700f49814ab180de03ec55851f580a20f7c7da497f83b209fc10a497d81f647d209cc053022a05ac09c497b92f625fc1b6897ca72714cc01c5363869210241fc432985ea0ca2984c56b073d34a60f48d28a607039c9858078a54715b4710516f809e0eec29d8370a0f3257c4b881fb12c130f683c8c23093e30f283cc49b094a30a283bc1b9064d3fd6353833e9e6f128425384ad19693cd60468d2b804647a25f1c2b1235901967fa8065076a01c403783a5075e0ea479a8f311a564e945f1848b1e6d2f8e038806f1a0e2f8c8e4506189c2068282ec847042d415e10285568ddb4c2439a86ec9feb124c0324faf84b20a9a6f5c4190705263e14d833290370f0c767415983664232032c065274e206c090815900de01c40b9881e903701949d3803f074a01d4039807101de058c40d8faf1fea41e40d3905d20ee41841de83c908ae263c838907b0d9e1b4c38d871703aa01c403a807320ba00ac00d8deb070e415c29b81d9053607fa83cd3a700ca03bc01f807500e241e483b9363272541e69d3806502c603bc01f845725453fd69d383c71f5e206c9d3806500ea01cc038914d221e41dc085912106560cd49d593029f5f206c0328075031a428c1e393a69bb3069c0779392903737640d3807100ea06ac83c8dbb274e01940b1806f193204841d293a52392143c7d781732746068440d4dd9874a034c23593a700ca058c077803f1fea376438a4ff58a064e9c032816301de07347d7c07500ca4e9c8b78193074a3ebc69583c11fe13ebe03880751f5e358c0378c992392123c7fa516f831601d40378c9901a601c400d80bb085a10c41e08ecf20e24724247916ea76b064c07480a4a76704bc9d7c6f50e114e9e032806f00ea01c47998f4302ae04840b993a69d0b01140748e84a747034c2188466a73b01c4037849717c54e6e16587f6a7270574951ce7700f14a4612680a6a0eb14ac2a85065a2420ce433d4fff83b20852413c301267511463a982c6885310a47b383c1228510a61da83a91ec9019603283a50056006c21484dd09be0e0c013801b027e01d403784511e520f0481d4451876a0ea47934429874a01c4037842902e6209a214c065074a10a4069939d08c910a6228842880cb10a40328451a0ca01d403883b5078e123c83b4065a5220ed4214807500e601c4032848f20b90196214845125220e94069807500e2019401492a31ffe41841e083cb01e209dc838907b1f9a119c82b9051083201040b481ab20ea01e49a486cca547123c21447b18c861ec41615291a0ca10a28ebc3b3077e3dc2832c07500e201bc24591d688a310a403a807100de11449df807500e20ed42479064a4a30ed41e3914c88a310a42288339224142c61e083cb22e1114627283a501a601d422893b52522145c23583b51dc20ef47674451a75e139433d851722420e94858806f24a2209c1d782d527361142928c3a5216201d492893a927360b54413525180ea01c403791d7891e3cca228c3b3076a3e1a214c451076a10a2288c1df1aad10a69b584510a220e9403a842907820f1c9e2916ca2ff09ec9514f7d8b96454a695c0d3276510a622883c126d610a4287851101024d8c1d280df01a601d42338d2b218e3b3c7be91f923ae0a9a7bec07500e241c40d3815d01de3b3c039910b01a6119c04087f70596458c7be832b03a619ec38a8431256e377c7f84f7d80ea03746fc91729a57034c1d2846726d61144214850f0a2202049da842b0cf52066424829b10b510a628883a500ea0f041e3916f22fe10a428b4511876a01d440c914f078e14448a648198d521ab416c4451a6d64e8c1d2807500e201bc0148f7d10064f1c9c98f7b1e663dfc1dc8f711f9a3d3c0ec93c50d5a1a9435491211e863d8c07b8d2b08a22062695c06f00ea34ac44383231105206613b81a700ca0b2c1968215103249429e3c07500de200c1d283af07523dd49e286a50d52221c44187eb8c4a4b843f591970d01))))) (q (q (q (ReplayFast.packedGroup 6 0x195c1b185bb08420dec4e1849b097530562578c80897718743328ad1198e318c32c84570f661f5c25d8cc5299e52524e1c61d196633a44de865928cd1dae32b83510ed616eca3e835110951e3e6268c33231630523b5c3fd09b64fac9f6465787da335c93693df27ba1dac24d8ad1190a26dc61394d3038e0a6c32b878e8ed74f7c2dd93fb18f612c44e18aed189604b40e3829b0ed62f5a63dc5bb15a226dc6138cc5053617842c894d118f54f769ef8cb315c226f461d812d05364f7424f8ce70d464fdc9be82f7063635cc5e28e550b8e07d42ce8554a7bb18742dd93fb19ce50fca1e8ce30b22189c32187ed0e9652f43d9526d99ae18741f6926d2802126c9ee54d388aa028420953dd95a2331c64289b70cb2115405093dca98b35f41f25401a4da500424d94c4a99f0a6c2ea54c58b7618746638cc50cb241d43fd8cc1232e535aa4ac141184d49b666b8cb319d226f430e86590fc2484409691afa70e2f1266bccd7235e136c267860f0c261ffc2ab85bb27e146be20085bb27f646bc30e83ed24da525466c526d896249b2a0fc121033549b630e83ed298a32aa8d7d3df19962b8461d865d053610049ef861d0fc2484461d84e123720bdc0cd926d05e1335e66b8e4b89b64fb49f585bb28f9335ea6984011c96188433285bb09c219ec1f68cd70d5646bc6624cd78c3a0fb43579075299e187432c87fb232e1e94a6a941f19ae535e2759426a9ab32aca648cc0a9a7392c20094018c3a50042588cc6a80316eca00859118f612c4a68d43d1981533ea628cda9c9718741f68e4b199552965e292f5a94a066a2f0c1c70c3a0ccc97a85e10ed131ee2c585990b2215442958c7aa99b1874a6254cb85ee39545e254c989d2509a9fdd07527f54df6351937c9c9711cc32e8ce9100213b472553fb8d4618e49fb86990636171a9efd3fb0d4e4f7aa63c6250c562f62a62c65d298720043d69192a9830a6c970c1fb1ca93c4e97091a70fda17c478954958cba5252a38c1fb28e152fea4f8bc48d8f0bdc36354958ff61e94a4a54bd8bda0b0aa5dc08b02ed52e60fd89d6a96f2b6ca3b8bbc9217484448554b5977a30d41808cdca96713a46f154b183f6527a299c5330c2952be0fd89dea95b0bd4178828b047952ae30382f0a9530bdc17952f5838e4bd2a53c3c5077e0ecc8b654a582424e1aa51c23704dd52869c682c6a4db0484936549f8c3a51c265cc30123712b3e30e8cb9291a2b3aa4ec8b30f964ceaa09d4130479526e0fd8a5c8d8f1b1c321549983f60c0472a51a5a34a23f2a4bc8b30f96509aa4acce723263362a49c1fb139947b68f688fca873181ca1c54138a5e504a8d7c61b096246baa48c66523692d463d2879716a1523e2c5948d83f6516aa45c5f70bf615faa44c2af05e92d464598b49283e2d42a43c4971f4d4fc633c93f0a7bf0c549ef5485804234caa41c2b10c6a1b02935c5590aa60dfc9355481a8ea2ebaa3fc4a5196151f626c84cf0c1e184c3ff855708460672a3dc6110ffd51ce3329472a8f3126c673537d8c721a622a0d37d0a81163e313858e86170ac4185547783f651d615882c0a7db136c9f6500986ba4022228c4510ccd4fae9f5819ca8e7133c2fe867aa8e34a2c333546f80b602eaa36c2b1204951ae0e38dc8a8d30db4a33c12d10025184161879b28cb17cc242546381fe02ea29ac35f0a6926164c285b8a04b07d41605013a02640940c78faa8fbb181c3ee458f8b1e190aa30c7510ea61e6c33385eb0909517e24d8ce0a87750ec5b34dc786ae0ffa40acdc710294f7e9ef869ca8bb0ac423991aca8b7196c2919459a3da14fa4d9c65b0a4626caa2bc63b0b11515631784ed1aa9514e3e687b911f9514635193f691af019446b544f8206022aa26c035004604f2a25c46f0f91500e32c940288bb117407154498056212aa23c61f0d5219eaa22c63106021a0aa1bc65b0a4e189c3f19436a6db197c30e936ca88712143cd87bca8830a34a2041f183e2078c2a95441848600dc4255425966e509459f543f896212d4638543d86f62362a1dc30115f950e635b8588a7f70c549fd54018cb25002a1bc7ed0c8546be67a8cd90cb246baa12d425168550862ce852b284150d63cd8484a86714842c69006a0eb167483a5431a50e12128d7d1af283d50be17b87c9055e0bc2a16c6bf28571f5c2e8542988ae1742a13c62d0d01509647b8b38a847126c66354218c7615fa8c5c4e908ae462aa0fc4711169200e27692a08fcb200c3f2476ba70e1dac199541d89da44fa97ac33325ea190aa0dc023041550662fb867aa78f4f1c0bb5417854209c29fdc6a727f5050630f8140a82b0ac446d541383c6155aa08c5890b0216848f4540f88ae3202a06c0df0071502e3a99386a8131f1c4088682a80f0dfc1018556a507196494154058c2e186c5a054038b2a50063d987ed25c149e632d92788bc317843d94c5f8946317a9ffc4a318c54ff60f4828904854fee34f869d0c7a488a9fcc3d30b12169a9fbc6390d394fd632d93f4a49b197c92653f58a4649e2832d39d20c94e462c693909c3b03cc70e400584f20012844c66521113a360748e8c9cf703cc73d519f81fa467a098c04d02614de633a9378a7e718b42b0534780d64d1a4d0c0ef134104460798110956302645585291808e4a42858c3b5216140660d89018a5f3) (ReplayFast.packedGroup 6 0x1552363c61d19d219643f09211294910560fb82390c3a23ac65984150cb6392c65b84e5292908e60fb823919ce136c24d8cc50d8e2ec29f8c3272425415e32c865b19e9339e11c861d03ee136c673865b0fc2484497a8bc68473129424f82388d8f196c2f0c2b129c508e60fb94fb09b618a411c833711ce23ac5668c2317520a6c1588f3712a61b1c82b86710bc20bcc178940d2425178626d82f7065e1da43a585e0a0af1884332867b03361a4409a94e106ee415a363c4db099e134430993f128260bc42c586c6a9f707dca7cc8ff1c95538ea0f91ea9c97136c72584d083ef07dca7194f916991fce3f987c50ac553e624f8b36a9c707dca718b4104722ccc5aa940508e253545b254e3847207dca02916b29d2538c25894f59652530e1f994c2a9c712c459f54958ff6465c79c516b893e2ce2484cb53165a53a4482c7fb232e1e5c8c544158fba52520fbc239082a29b466c861d10021e34a7a847128f207dc52a83f323661414208848322d5123615891ea83ef3364a7a947908e218743f0921110021eb40c582e3192a24244828ae323662f1ca3a82b103f207dc8f5848d29c553d666c861d10021eb465a8cc5190e464e1f99192882b1054a7a84b114b153de3388558a9a3078ca6854f5893e329a20ac239066e127c20a47738d621dcc1b854f383ea1552a66c52b0aa95226114948891d3139434e48e5881617523f7c61d0fc21fbc32191eb0b160484a69941288ef13b42624415882a2924530847587e6533220ac65d0c3a0e940c5853705c623a44728acd1966320c1f988010fc21e343d6921117520ac431582c3058207e40fb94e30bde11d423b92790d62092c3b983730829538e32e91b30f92131c0d88529021a538aa78c2810681538e0c1822d0d79534e33c819aa8fb2ca459b9425967e0fcca125449804200dc1c154378cba196c6655413a3a61ffc2a948ef8cb623ba862c52f0a5a4312a00d1d30b7615442a9837924064312655c65d0cb632aa9b8c4e10b76008c059837f29a54d4e15d82eea5130ac431582cea3a7184429794ac8d170bc417988ad05761a2a7d6c4e10b7618843328615109610f404c94df01ba037c1934907827a066a11cc8b509c216ec11c88f5120e1a4417882f30c26184415e809b09a64d4c059837f1f5a067a483c23911ea23fea7584fe91eb16eca3e8704916f026404e80d126e108e611c837b066d22b601294e0866f0cdc24d84a5289122ae0378176914f537c17748a1866e126c2528f3712b10cde19b849f11e91a2ea7190c4866f32d42548c5c85b700bca5642398b760b6c82b83370472228c45584b111390cde2dd94f320ae270c16d863f29e201bc03a88a1114622ac45688a707c613a422791d285b722d427085bb066e1a9c34589c320ae534c11c80b3004e22dc47f813d05b63c94252882e91ff01c403782d902ed1a2e19b84e10b7620a434548f5893a31ca414c0d328251a2e82b8239916a13842dd94d329e2026405986070d1608e41774337916a13842dd94f313861abc82b94d301660cdc31f94f1004e22dc09e82dd1e4a126c41443378b76415c27094d3013202cc11c94f5138622d431f94f1280201bc0388177066e0bbc1029288916f187448388e711ea240445b88ff08e20ac42c89436a9e313842dd94d329ea02640599401218951262518c64a8275124a784239a826037c11c90c4a9eb183c30987ff0aad53ce2dd94f320af00dc011852d20ad53ce27085bb29a602b442594f188d610da452c8a511464312a77cb6709d22d2aa76c63928ce13eca75c0d918f553a632e865b1695539e27584e7169d53965a28b2d16a62d5c409c3f31025538e06f823ca9c30bc4179809b29bd45ae66c861d22d647aaa6cc09b05e545ae2f982b129b14316a6f94aca187430c8b5850b2189430e28385052185537e15d82bd0071537617982f10136181ca4a51eb8c3a47aaa6dc315067d336632e865b19b153665de8ba317ae535627391b29867197432d8c32a9a7212c21f54d1850208f2a5fcae1199630ec14d865d23715036303940ca92b1a9c18a921328f70bcca06c28d0d354d4e45a83fb0d121a449a9940d2425519e35383150d3950fe1a883fea87b0fcc2dc54018c42199415d852f0c294fee1f988f6a7af13ac9eb53ed8a4e4b7c99d53dd85ee16d49c1c22905e549b62ce8652a3a718942c89208a35f474c341519189da4f5a8c5c3f3235226f44d54c19983251145cd4cdb8aa251ec2ac4cd7a3d2161263dc0e1037a484a4e1c5bb287922d631085bb292117962c585d28b73196c3fd87a50fce1f1c27488b50bde17942dc8d55137b08a4a54481388e613b440984c2936f079c10249ab8b66178c34148ef8cb2197466d4657a41a038a129c61d0fc21f9c908873b058a094c04f93828bc3507c16144bb8bc212ec24d86568ed749c434246578c3a2b446638cbb03f61dac26d93ed0cae4faa3b5c65907da530c655465789c223bc56893ed099e08a430982f105ee1a14906880d260a1ce41899191184d178625d8ae119d2337c32c81fb297d12ee32b83510ed612ec4de83ff27be0d8c31085bb08420dec2f0861d135604b4a30812d270e12bc5ca49ab895e26aa2f0c66515a226dc6318c270536178466286a30cf517862cc85e0937b0d8c30e8cb3137a04b4a3091ae8977195c1a883ff0ed6)) (q (ReplayFast.packedGroup 6 0x136c46894ad0336008401988f50279234626d86130c0e0af4269864f05aa0ffc011890684a308e423b94ed047211dc0a0825111a2126c47a890c91a323bc46882510c3a1fec8cb87a523264f5c53748d1847211dc0a0825129da1aac45a88ef11a2328c6428ba1191e18c415884e908e218748d68d550a3e0bdca55890e91eb0b5469048d18d5622d4477861d0ff6465c3cb88f5173e23445cc84eb0fdd2e7e30e88ef0ff6465c5cf8bbb29ae32325ddd1d30c3a1fec8cb84e9121e188c3404b9f8c3a2e946488ca1056211c45dd48f58d5618ec3264141882a11dc35588b504a21874332858b0b46167423188f509b60504363854b1c9613945e186c717a6196c5cf4bd388aa391c32c8ed319020d9c6634bc38c3a2f0c32d87b3101a391c22b8c59284e314a5e1cca318aa2e8431892c491eb1aac45a85a30b1653b430e88ef0f661f5c40688f50c3a23bc5cfc7b30fae257622a85d091eb50a46288c59171e13a43f74477882a11dc9de8251082a168c47a849b0946304a47ac251082a11dc35188b50b46162c30e895d0cb61ecc3eb88f509361ecc3eb84550bb20a6c4e9495d89364ffa4abc05d033d2436253895691eb17944e848eb87e6187432d87fb0d171e5c4594477a9f211dc20a868b0a5618ec477890e8d172434477847704a2187447587b30ff61f5c3cb895d11a21a2c30e86670ea611c45cf88f517a92e7e30e87fb0f2e2eec1588b9e97771fec3cb88db173f1e645d2495d8c3a23bc3fd87970f6620344ae8b9f0c5a149c9ee8682977321d42a84b9f97725114618495d8b7213a41f99427183a378c5cf468b99222b743458c3691d711dc4754829a6e213842dd8829218a1542486c8ef08ee094420a890d0c7614ac487c61d0cce1d4c48786710c99243ea098553055e4092486c8ef0c3a23ac3d986670fae20343a9890d189a2bbc3458ca2921b243c47ad1d3121923ae9b885bb11d51a2e22a94ce88ef105434584770b46162c128865b0c3a1ecc3eb85d108aa115c60885e5157d23466448caf19861e661f988b28d1710542d185bb09c222dc34588f523a653ac46887991c5e155c1bc882da9be1e3a3ccc4e1016606723c7c2f525620bc2345d371082a22d4325864509c2168c2dd88b723a638bc2ab83790d161e3c30994df105a3eb23c7c4e105ea52b4145803320ee4834a5d89068bcb0a6c2e94477882a0a942ce85a30b16094430e847708c6179472584e517861964a078c4d15de0a6c74c45e5882a168c23b84630b3a162c128861d11de1ecc3eb8799101a17942e28bbb121e1394180878e88ef10542ce85a304a2187445a864b08ee257447a84e517a6196460a4bd38b3a168c2c58bc38f661f5c406879917771fbca138bd292bb094420a859d0b76168c2c5861d11de4dc48e98e2f0aae0de434582f70f66179640685e515b22af457794b31555179640687d70bca243c3188682921f2eeca648bd291cf00cc01b847c8f332bbc2f2d40f232a313223bc5c5054a309c568829b225d094612886c7082a09449de861d0b1629d4673865b2109094653c841504a21aac45a85e514ea196430e87b30ff620343cb84772316239c32c861d0ff61e5c3d9880d0f322ed4158863112ba1a0c32782f7295511de20a82510d5622d453a86590c3a1ecc4068c83173618c43f7868309ca0bdc72582f3191608a423b84c1250520ce30284d28bcb10542d1858b0cb2094435588b50c3a1ecc3eb85d1149a114c51f4251a3a6187420a85e504a230fc64b8ce915ca196c3d986670fae1d4c4198bc9121b0ac4a3a82c303ea0484a6985529067162c2d1919508a631d2128c5e50c3a196412887b30ff620343cb883311cf392c27286810d0e178c9ee48339832462c65b47999906462c65342518cb2179430e841515c2324c61d87b30cce1f84406873d0f320a6c47382511c9613946f18bc484a32b8461d829b1966474c30e8ccb08e2243411491a304a207d404f85530aaa19e41b18833033d243630e82f305ee52fa473c58b0b464a7c2298c708bcb18748b5865b0f661f5c4738c3f121a179457248e7882a18748b5865b0f66203447388f509ca4daca13837f0b3a1a043188bc291cf16ec9b888e711d7336c1bf837901ba037c193868a91cf4dc420a861d22d6196c27085bb0f661f5c47387e10f32199c39e880d116a474c2ce8e2f0aae23ac1b1837908e21214345812105ee067c99d84231872243c56f48e791ce2b3461185e586fe0a6c2f2516b95c224046748c3b05360dfc79cc6590b1642121bfc4e10b76336c1bd837f116e5002673c9d7053628ba4aec2d523d604a44ae44778c3a20043d6847108ed32de61694451769243e14d85bb0baa174c227858b087a154c04f81f504a923ae56b8c2d0536167432582a50b8a44ba3f6c7d70faa1afc8cb86810d0e178c96f4415847210542f0cb4109362d5220ac4a522d608e60fb82390d8e392c27284150fda187424d85e08fdf18c434045e1a0ae2ec42f08cc88fdb415c30e8bc719d617863188dac882b07dc11c8e4b09ca105436384db096218742f0865b0f661f8440692111e724bd45d945e1998e2ebc32c85e0882b08e420a86c7862a537220ac1f709b6105430e91d31c961394363865b0f661f843f6880d24223ce45e4890d121e0ac431587ef0c860b0425a82bb057a162c0fa8c7510ea) (q (ReplayFast.packedGroup 6 0x2aba573c61908a12b6624d8b42959f0a6c89e4acba8122afa562c6ef28212afe29185b4921f0a6c95048ff9132184c17a88ff29d61e3a47fc4db27d6134225dc8ff0662226448786130f1e226430982f51a5208a416d860508f2183c30e84db028231ec37784d128220fb425d9279156b149c53d4a9b8c26109a487c3311132184c487878e9293196c8f6490f8662226430982f504520b6c47f861d09b631ec26883ed27ea12ea486c1350166067a47fc33109b62264302860f0c2611e416d82f505e21e3c694828b05ee31ec2e484d128220fb424d88fe920b0a6c9ed48ff96862cfca4e8b3c884f136c16d878f18f6109a44cc8ff24dd109e21384d086631b1c0a08331121a242444c890f14622ad44ec861d120a1874635865d10520dfa487c90f1292128c4e74949853607ec30e894908ae165c2ec8ac5253d252656181fb0c3a199c3a994751401243e4a48c33157d2266a74890f16262c8c54d845711322a4e30d8b3a921f243c5658a9315292b2e565861929d20dfa565c59713d12426351861f12125242562c7d70bd24afa561c65d0cb631b24a4c949156d2afe30e81fb0fc248443dc82c10be20ac429f859716f90cbe14d91950b720cba55dc7d90bb12a4e2578a92956b197432d8cd0929f113c21c4949895e2ad223bc2bb05da11da4a2c28d2429243e58484af16192436351861f066252449de85a11212243c06c80db1219243e351890f01c20c6c27d93f6921f484c18e890d89f6171c9be490989c2195c3098907a472109e213819c8caf138416d94ad05ea0bc4014828b063a195a479c0211cdd228e804884a8d171eac2d9454180ea038a198c5410d160cc40a08c5e913b0b042c5938c8a831a2c198889d18c6242448388f30bd217b464283690a82050433286a30c3e228a2a0cad903f61502479c61911e5241e351861f0282241a484c6190cba2cfc479c7e124222b440fd9480913b1a2c484889d06d2196c30c87e10f7223ca484c3310d16186458e93bd291e2b0244ec65b0c321f849088b29173251dc562441187e61042345c33102821a2c2578a408d17187c3518665113a1a2c4518a6a920f19944518b4a8d1712bc32d861b0fc248443dc868b06da23ce41488fc9147136c47a489d8c36197444e84af172a2b0ca388b24913b12bc238865d0c3620043f0878d24221a2c1b683f323661414208468b957e2e3ca3b8b1a86631b1c30f86a3028219949de858b0b42170433d84db066229ac3458b371596227465447ed85624e42345c61b13de2424533865b120d0cc69de858b0662298432e88a30d16187456788eb12111a2e5948b3b152a115430c8898866319749de858b0c360cc434587e10f72294c22a929f0fda2b9c14d8c428fdb0db49cc853d0a422baa345cb3116b62a741b6845511e50cc6238861b0cba1a8c9de858b0fda24241f9868b0f6646cc3b484e527ee0bdc28383308d17186c3458b87282a3102345c61b06da523447e8abb0d161ed2484c9d1291a293a3f6c61b0cba27ac4f389070fda2a6a483c61b06da47b247ac5c10cf5229623994d4914730945868ab7113b1864a4646df8d4618e498a4477a42a0a3411e44158336477c0ce41f785221b7a0a0c14108ee2ce423b81f702821054a7c84a309662c723b6c4a3094e253223bc1f70282126c20a94f9096612745904239893a12844a741f7847211dc45a86a303ed16e6364876c88ef08e40a0841529d216e45a98b45165a2ce4238861b29da2a643518b11053611da2dcd4ed29d216e45988a9d167e2c5422a829b0c364a7c414c58b277916e620094e90b722cdc5868a9516520a6c1f9845529ea3bbc9a68e8e8fdb115444c45b9a9d227ac30d8455095e16e444c84b3152516e658484b38b464ef223bc7b323661da4272832f05ee4fda128c29b145508e60a0825116a609440fb82390b460504a778b3f08ee23d4259894888ef050459f861b16ce23bc58a87b3101a378c57e4251828209445a2823908ee09440fb823911de05042d18b371656186c22a85b911ea12cc4a245b9952e226458742518472050412885b926e207dc2dd837b0b461544297852d114916e6128814116722d5c30d890884a308e4128847786f616ec0fb85a319b5094612881411686050430d8471166a539c8d94251828251f4477861b08e213a43fd91b3232e1fbc57b423983ee0504128858b0b3a11dc35588b528fa08e45968b53168a2d5c59083f308a62d443ea85d0847316e44f78239095e4fec58d447784a216742c588ef028211dc5888b391532186c1bf4477854a17144778477161a2a5458e845705363a8c94f45b9895e2c9223bc8ef095e186c5498b0906ff402c2f242518282094423b88a306fd11de2dc825126e216ec27088b710520de40a08477152a2cfc58e8b43166e22745868457053613a4a6f87ed0ba911de23b8250920b115c44cc29b26ad11de257814111320dfa128c251028211dc59648d18f4a131223bc25102822ca412881411656186c12885b911de050459a8b0b09d21fec8cb8de315ed09460a088ef04a22d5c5a98b39168a186c482425188ee50942578251164916e60a086ab116a16e4590849d167116e62dc8b1b095e2ca22dcc4770b7212bca1245b9964e4fec5924477966e12bc58f425187e6186c2dc8239895e2c9a0a0c23908ee050435588b504a2) (ReplayFast.packedGroup 6 0x20de26f851c8fd7117c07147ab8f56131a3e8c53127251cf6938945482831cf40a0849f14b51dae2ca87ea8e7b12940a042df83f60ac439e425397b252c45b3424f82aa0b7a0a0c24f04a6050482b87d119e6338465e8cef0c361dac30987b3101a20dc5e7926f09ca1fba3b5c7d104a60504127905719e6338465e861b0f6620343b548379226334a3e8c253049e415c3e88ae316aa07eca4f8bc690070ac431887c88fa3126c3e847d596d251dc5ed47cb8fde1f2c2da47d184a6093c82b87d1168111b60fd861928ee0ac43188aeb0e921b04272846d24dd1f4656981fb293e2ec2127c24f02821f543e8849f19611f563e88141049e12c452e47d1849e05041298a7e8f3b165430c87b30ff6516c3eb87970ba6091c55f4739a8a62afa376c1df04ea1bb2340c2b125a1093e363824f04a61a0424f825314ed1a066598cb5159a1a0459c424f8936094c61e84a5049d1a060fd85230b2a18a48d3424f95a62d040fd829b17623954a3a82f70e9e0bcc39d8229049d12ee3ce848488ef23443a442ff913a4ef2129c2ff04a60504538433390761f5217fc2530c320bfc5708b5303f60ccc5e282b108ee12eca1b883689771aac30f814109b6170448d447784a60bfc5a98bc515c207ec23b94370562186441b447785fe094c19986c7241e240444c861305e20bd418993048667094c17f8ae116a630ec199847719d2332c0fd84ed15d62f1223bc25305fe30ec570829b16a607ec4818bc5056239549c882f719c648542e1921286670ccc30f88ff0282199426d86a311e90cce12982ff18762b845a981fb05360ccc44c861329960bc2199c25305fe2b8414d8b5303f6195c5e284772952395217fc25305fe0ccc32d852329da12ec39c86190c5e11cc27687d10d02203c2d88a088fa3094c4f847398a46196c5a28bb50c5e0ac430c91ad08de329a25dc619199e1f44572433384a612ec17f85230cb61864482873906662b5c554830128a90cce12982ff0976186432d852306662414a7281fb0536229432d8619293e26cc1f98b9a8e73333c4868ae48667094c25d82ff09c2148c32d861912120ccc54c8ae515ae2aa423994450b62203a199c29b114a243440181fb2322148c40688110f6e1ce435f86c9265209542d983330ba9200e4018afa921b148c32d86190fa32f243e88b56914b2d145da88a525c1242632d8905987e30b45888b850c5e5172452cbb50602333a3e8c1fb056211cc39ec6371c2251d225dc2530c32196c29182ff09761cf454c8ad7155211c42d887e08e7b094c32d8619277a162ca46837f162112ee30c8ca716722ea425d84730d0b18dc1588e10898b02cc83044bb959a51dc5d44405813a1012198c4db07f62434a6f42ff89b6187c0a082ff0d561b1c48d88990b82184c16dd20f05b60bc4a568313062236f217fc3311132184c16d82f105ea0a2c17f93f088eb1ee46ff42ff9132184c17a8d2904520bc417b82db09b60bfc23c860f0c0a094c63d8ac5033a134404f83ed248e1f4439e93e315ca527456f433189b6187c0a086650d4619ec48485c085ff094c17f88990c260bc417a82f704522d5c3178aca85ff18641298909277a2ce4596858b06da2522129c14104a612ec17f8331098a11d431788ef0c3a13ac6d644758c5e13ac355847505aa0cfc59d82f70c363552262c49b197d12ee12984bb0c3219643d9880d0d0a0bdc35588a5013653c490944bb89760cc417f88ef284618643f08523098a126c5d984730b630ac431b87c8898b2efc65782b10c6e512a25dc33109760bfca73862f0cb218646d644bb86622b6223ac4a7128d0bfe12986ab06622264302847b2556136c20a42538976050412982ff066223bc26285b108ea13ac482894f0c3a4fec5ad494f8f6650f44068de317992416597862f0c3a35541808b9c88eb3274678847516bd16c666a84eb0c5e2d1c30e8d5506022eda262cc43188e306c9fd8c2e85ff094c19884bb11de131417f86190b6213a44a789050c5e35541808aaa929f16c42748619053624143d9880d1bc62bf40fd91a304522296a5486848b6318642d88ac9114a2bba2d8c6190cce1d4c2d8894f16ce07eca3a8bd8929f1864a6145b1966a07eca3a8ba485ff0cc425d88ef05fe16c456e44c58c3223bc2628c21186e2294626491389d2186c3d98913101a4b5a482c6190f661fec406879709d2148c482491389d21ecc3fd880d0f2e24169ee86868b6318644778b4f03f6199c9458bbe8667027c1b183ed129d0bfe30c84c484a7050425d833111de094c17f84eb06661874262c4eb0c5e36b2199c62f0d02203454987b285ff101c4778c4716be33c4574891319aa187427384730ff61e9426284c307ea2f4430e87b30ed21f84908829b0c6e2f8ca3a931b066616c40fc82ff1aa22412129c331097613e45738a970c3213844778b0905ee0bc417982af04522a8c18087e70f8e094c55f8aaa95471864275825315462ae455e863115ed2c26573861909d618bc6aa4aeb9bc62b3e90d9474952f539c4778aeb05ee0bc417982af057608f4140828d161250ec5678a96961318bc30c8b0f162a2bd457bc5230fde11cc9ae4aeb8c5e539c30c8d54952f148c30c8a97151e18c46f18473101a1afc3f19489157d2b9e19884bb15ce2b62129c1fb04a52b9e27088ef0336048457381fb091a)))) (q (q (ReplayFast.packedGroup 6 0x54260ec1db048e1cc2489c037006a244a60dc1a71be6051a60cd1990a3930563bd86e2982701541058205182316f42a84c018d5214725f6c0f71ca10a260f482890d6d2f8e08a8da097c317e402a80d724cd2f661ab83a28023490c1cb8011002e355a5ebc3af1d3d01a6034806b05a52f4e26b84f1099d2f361488e20978b0a449a8420d80c608bc106489385ee1f5c4494bc3881217422fac5f50ac12efe99d92a91bfd2eee2be83e683f307e46974bb781f2111c9224bb5a85a16ca5d7c41f25592ea6354864c974b01c4a704ba184ee4f225cfc2f10bfe0bcc04d94910b7e484a5cec23502812e6e2df82a48d7b0d2402786bc87e3019c1f84b9581360264134884c971f00fc086818d01de061457d807a970310248b74b7b874600dc1114b6b879a4bea5b3c10d034a06125b2c3c1081a3b7a5afc50703562682379c03f0de52d6e1a383a916af120c1b74b5581fe107c05d802307f9143622a850c91d30bdc4744b5381e201f25a8c12d270d0ba615982e8915701c44554b4f81de072c95c807a96971a9ca6d451b816e146a47fc4dd11fd14663568518968f16fca034ab1837a2ac25a2c0eb25212d0e35492ba967f03a490f46998d461a62340c4db0d012bc62de8af09673198c776817b193e033a59bc61d17c5236e32d88da966b056c6e64b3180d249f221dc63b27c110e621d867908712cbe1de804300f52cb639486d3165701e40038216964f0a8414f80e28d3318e434c829327ed2c960298088964718f42e1869a964347c434f4b1f825a4b7258ec06107052c6e11a82f2962b0c6418b80e29623095c19a82f2961f02aca0b4b0980ae0232581c0d70b912c0604c809d087d047e3028607023d22b606c80db064e22b257ec0fb01790016075800495f749dc367448588e2121257bc4e50a2d2bd61fe80ce95e314bc1008552958b2b146274ae785662b9a577c9ed13d20d9c4f54aed845239b2575c09b05e92b7604e8adc95d306f41784ae785fa0ba2572c2f916012b860248e6495bf00cc91d4add86a200e256dc3fd0a5a0d442ab4aa5954a2a7a56cd299019d2b5e27684eb19992b3e30e9404959b03bc0d293ac95930a3c1104ac5981e0be45ed4ac189b611ec1ff84d292b711cc2378cac91df23bc4ad4abd85fa2daa55cc03f00f528965098a2505f228e254bca971c2e27fa173c2b305cd2ade08e8614955f035c06a8324954b2c141158b64954701746ea4aa1837605da54dc0d70b992a5e18083051429217e032885e95230a441104a8f82d239ea4adcbed060a2e324a8c49b09462c724a7c0b71801250630e924c8edb126c3b64913857e36fa487c0610279241e5f08305170123be18082fd16f5235e26f94468fab045c08c86148a37138428d479d959e51123b5ce95253d1c16055819c8d0b038c055935e8d0311ec267462585fa279225ac49f13d911b624f8a2a883b127c502433195ea0c145814323837a0c9a185c3111d6d0b6e185849d05b50c2e4ad84ab18cd0b6e250895084a711e41ff402b803600ac037807507120f9a059c2530282137c356851d08be0b6c0ce85ff016610c484442df83f65282129c41d05be18640a0825306620c2ca018aee8617186432d852308da1a0419185950c4a12d4291865b0c321dac8d284e508fe145422d830a86472a441918a8e8d032a845578add0c561a02236cad5156e2a9c191c59506450cc616f833084a7107416f814106621a1454b84b504a611b43828b2509ca1cf622d851488db531c2364705921e2c52129c8ef04a51a1632d879c86470c0419143318282137c332819d066210c420f84d30e0a17f48e4465785b205d2236c5951571109e25484ad12810b7e0a086a509be22e428b846d0cae13c4213849f09520b7c58e4657893e12a4560446d893e12a46314427893e12a462d441d8cae241c0a0866508da1074338866f0662472455e861324dd1076236814109be199454d845b11ae109c30985ff09a6107433d44278282109c489446d929e148c82b8619154611b43ea8685055e0ac439e8bda954718645a68aa316d20abc39e43318282137c552878f0c26134c04e93f101be0cc2552c14129d6145254dc83702810c2e1858aa492130dac4a4490782821aa426f8665288e195c95d94eb12122a6c483465782822b2435284df0cca195c2ff8ac50cf52b2644c8140958b10c40ce4abd8282137c3328427033a472420f8704957307ec7894aab849a4c0a4a7cbd7189633d4180894e953b035c06a8326929f2bb45b28bd72982312a16dc2db129d243e5b38a9d121e2bf2554c285064d229632c865b198d22761b6889c8fab30d456d8bbd296a5302198c2bd0c260cc426946858c321a1423987e1235a484431787d515e10cc6198841488db415c5698cc5176230a44528cc90a4611b2342c46f0d09229666c8ad3198a2ec4656847311492a8e66c8619169a2d9457f84730a46370a54cc1fb13a52a5e6138cc715a22cfc5d7829b29310b7e291865b172211cc16f4a938f6e50aa4a3c6310602251a4a7c1410d5a137ca56819d00424a7428e4947853646ba489c4df28e60bc417a920f09e64c12486d3430f25241631d890492131aa428092ba920b1aa4480c5a10c9923fe35488b891eb1aa495548d1901a1a0a452c52305bf186416f489d86d6315a342c619177a1a14a5b48998d4a) (q (ReplayFast.packedGroup 6 0x21320e2c2fd06022dca0e1c1c3039207144b241c3945e070c4b7484d926a24ac0e3891e907f040c5924839893a248241ac301157920c65d98bfb05f230aa415c9e7292628c2410c1010993015c0454421884213243704807804200dc1c3475780c24caa25cc12d28ca47aa154c3cd0aa10096012937f100e208425c865d004a185c06d80d10b16164443f83f30f661fec3ab880d0f2e20e442682a9100e101c4188835004a197430b87e1242216442c5883f0a5620ac42c483f91da22ec5a8883e90b3197430b87e124221fec3cb87a507e6101c018801d10a618f488e85b30bde17c426182c109ca07d42a985550ce219e41b18383079a1f3c2898870906b222c44b829b1069214e018801d1159213606d8aeb29b2181c30886c705ee17244d588bf115e245c94482110b0120e6403865d004a12e441086170ff61e5c43f8859107208ac4264839a352201a418d3610281208625c8025003a00bc2c585990b22219410285bb19024e7c1bd88d2897312e42de858381b6034404c809b055609b225cc8310972162c41085bd0132026c136826f1072236429580db01b200b401786b70b060f440a981768b07036c2c285830c7a172241ccb11103920d604e80991152226c41a83f301423f9a418c83110c1201e04c802d003a201c09f883910d920c62cc8024900f21fc01280990332224441886170cb6201c42987e1242222c4434889510b122c6465812d270e22c244ac12d29b20c549699012900f02640cc88911062196c1958895100e214a44ac0db01a20aac9c74807804a4d94012861726360bdca6c8895100d224604c81991062197c42982b310d2221609691ea9043224401244b9804a208425c8868900f47ac15988588edf137c559468b81f230722e6c76f1bc50c961f9868b09850096442802500620e8c01280310b160c943558806864b3bb431d89b301b60364068809d0132026c2c593bd0c9a3c5419284ff0ce219cc26882ab0b993bb62c58eed1e2b036c9de85c89ddb18ec06d8031013600bc17a86110d6e50424d9c0250062221447cd1e9120a0e8a444c619136521762df91b490af181c308857e804b00944424841a702400a327cfc12102064480a4025804a036c06c885d10ae2104418864f10520c9c44483011f9121069c2864f8242215c42e858b10a60ac41618749277a465ca2288888b9b09b406880db05562174444885911f22132012c58b004a2074420883c804b009406c80d101b6162c4128099005a007404d94d9062a0ca43038eed0c9e0b542e6937b026e214c4108831024a404a45bc5bb116e0dec5804f138aba3e02777c1911f8531567de8c549d2b026404d89039d2a240c78a82471e31240e124824b1e9523e617e809b0536448c898890309d223e2776c60727993b7e7c9853b1f3d3ade1828d549d47063c0e642cd8f060b3274fc0d909fd3a5678b8f49049a3d62747c2ab04d13a362dd926a857f00dc01a82be9cf716ec2a84ca18a563282299c6610c7a14ca559c661156539be220843d06c60fb446a4e69856e048c1614e6586da23f2728cd3f1ca23bfa72dc2591af91cce98887329c97392c5a04ce387620ef467142eb8bfe19d404d809915d609b41754e55825a258a671cce31dd139461d88ee896b316542c88b589c970db45994e178ab6169a708c0f301e23a5a6f9d2930b0108660ec82188feb18ac3fa94749bab018c72d838691c752e45384543882e238c2a14dcd8be20b026e1c07b257207526dec9d30c42526a6d0c34105b13566310861f0b5d348631080550416078c10386751f6a342c1364cf58906298a679c41f19e303fc2334ce9a4aa14f2671ced900c6331a3c0c78103b209dc82e4cdb84ee3a9266ac1d919a709dc10b4cd188460e2265fc3e707d232fc667c42d246d33361e683d31db1332e2909006965f03cc5974cb5937e04b465a4cc78c42373a662c9b90252261a65fc0ff01f60fa265bc6770cde32ce230851c96b701345ad4cb18926123c7724caf8c6219641828808995b1a0c95493a097872f0c4594ca98cb6148c59b4ca785f2197c8dc4ca3856639a2650c2890b1132761ae84cb1095325e11b82f4992719743f04c918b7a154a15ac2b50585323e03380f104ea0b22646c32d04f23562645c6790339314e0f0922c981b30343684c4b834a3a32624c67904d92bf60288afc8a4b016c94e436595b20d4406740179892312c6294009849a005c00487250db61c6c5a281ff0a4a0d948034c818b76156263dc119099d31c62c68c6d8c5a4822635c677033531260c98c5297d3064c0c68fb2971331245f4830517111b2e073807c859b06a407b82cc8bbb0a3412145db8cb6176c3e385b31356177436545db90221f9c2ed868290871a9c58a869c8edf1dbc4214c5998b206440c68fca98b33eec0c9908a98ab31647d048c398aa3e5244ac8951185318e8f48c5f8046022a62dd00d031e407a62cd021031e403a62ad005031e405a629cfc7031a3eda628c1bb07fe313e01a8152989b0ea424189a8989706448434c41988229fc2c68a84988729fca5789f8988316542c88a7a987701544db4825904a038a61cc04100f530de0e887458e2e1d1261ac169203530ce01e80a29863079c9164c2f821e0612616c1e90ada0882606cc0d053930a61a58449072d309e01e807a984b03542334c238376) (ReplayFast.packedGroup 6 0x68c070908d12fe044c0788f931f2e3e6412b91dc8023004410dc0ef1f21004610d81ed1f2a068c26a8fa10aba0edc008827f17f72fec7ce5005a4be4b3a26acfc309a9400e0dc931689ab13547d1809704363b060f68f951d823e9c1e592cf256e4d1c7ce81b9091e3e3226ac1ed1f2a3b0410d8d0f074a0f347e18f9f259e010c36686cf0daa1bf43ba87af1f563f9c13d82771f2e3e6426a91f09fcf3f0c0f68f9500d6068c9208f4b81263e3a26ac55b079a3e7c1d28dc7193e101c20d84d503c63b7c2cd849f06e9135625f81a301c2090c1718f8f099e0624309810f05e206e47c643c383de090a10dc0d5018e3b047d3844b1f46086c1d283c309a9086e0638ec11f4e11347d0821b0d9a3f0c9674ec183da3e540d181bb037a3e347f38f9c843749cc37e80cd03da3e547a5855b22fe085c10d8f9703ae004c7608f8d05963e740de8ff9891e3e9a760c1a301c206ec7c78fa708963e8c1ab824310960b8c7604f4b818e07b47ca81a31e963e746c68fa703763e347f3d3cb1f213d2e0de8fa71b1b112c6b2cbd91f45327607a8f9097f706e40de94871f1915ee07886d08aeb06e47c88d651f1907b62ba81ed1e1d15d62ba80e11e9615ec2ba8f9101de3e3c0dc8f9d01aa038403c86cd0daa1cbc3a386b70512075c0f08f971f264efc6a68d8d1f3115ee070804117f515d60f68f911f1a3c3c0ae8fab26ce15d42bd8c9c83db038435b81ed1f8f3e846abccc70376122c7d34c9d993a3ea20e0c0d501c205547e18f0f24ce00840e086b71f2907067e18f0f1f223e3c049819902aa035493380551f26015c0d1827f03b23f1c7d48edf1fce355c0e08971299a25ca7f3cfc31e1e055406a92671f223f1c7d480230ab615747e4c3a31f413f1e0b48f0f02aa023c1eb848b1f413f0e0b48f909f8305747c84c9d81c24a8a2bdcfc11f563c3c0778f9d034603840338d4b1a8e4b8c7c98041179a1adc14480790ab615ec2be8f97256e48947d08ed7245211347d18c9d1f4d35966b28f8e9f8303847cc8fbd9e1e3e74196827901de17e47c98c0d048a091c7cb81e90479331e2498f8c8aeb07a47cb81e11f2600bc0148fbd0afa15d46638fa09f7b00dc1d18fbb89263e827dbc57d074508867d582751f3215d41104dbb9b763ece2ad8bcc9f5b06e40a94dbb818a3eb47cc92e31b763e4a7d6c2751eb30a247cb4f4b82aa1adc019814e9e7f0d2c1cb400d801a051a78bc3d518be47026a7c3d51f49135626a846696ef0a447d54ab79e2e074a2bac56d1f52035406b80d10aea3c3c0818d77186e3e922bac1db03ea15f47d0856d1f52156c0728041076e01f491486cd0d9e3e8c2ba871b1f32091c0ff8edf0b9e0d447d2841907fd15d60828fa50aea111479f8fa08aeb3e440828fa501ca035402080951a96351c6a78fa107623074369871716ee032413e8f9d1f5615d42bd8ab71f1a057424b8fa70d2e377427f832b0a06074a55bc15302362ada5bbc06716ee1e126a7c1051f4a01042b88fa9079230742ad86cd24e6353c7a4cf951e7f15f47d54d4f83b609ec10b48ada4ba01f2110c1051f4a3cfc07281011e1e04147d28f911a9e3e5406b8f491f4222b41104f499f220404787815d034e019c0828fa501ca0ec424b8c391f4e4adc76b8f9d1ce63eaa79fc443088a3e8c5ec8fa09a9f02540ae81a704f6353c84684471f363e747d38fab1e330cd46ee4f1782aa057478ac14d1f1937e60818fa502023e641eb8df89aef01bc6bb4eed835209e43c24ed7812a09f494d467f84ee09ec7cc867f1f2d34761ab8d1c9bf3173c7d44c2d84e609d413b8f971f2a30b47d54dc1808230726ddc041245126ce19a8f9a8e3f069c1c7c1531f1907b601781e11f2636ec0f4802101160f5c7d481ed07a2155476f8dc125263e7c027926702aa0f540eb838f048a07fc38f871703463e940f581e91f2203dc2858a7103a6145427a81bd15020bd44d98f9c871f07840f480211f2636ec04583d71f5207b41e885551dbe0e3c6e0cf971f263e64134824713b136ee0f681e91f2e07d40808f9904d2091c66883d707a23ea42aa8edf13b1334601b91e8998f3a9ca434cb187be023a61bc5cf1f313076079807c981706a47c84c09a90a022a5fdc5f91f252f9e1e884c88a2302542884be5a60a3e5a5eacf9f17a31064a1f44d588323e7a007c003001e13525d9c5cf1f492e267c693171dad2e1e0b783b51e1d2e167c88b77834a3e3a5bac08f0ebb05bc7cd42e98eba0ba25b9c741065a06a461b456984c22a8a2b2c5690ac9223e1e79308802f005c4474b2585fa2862588cb8918160be45ea4ac597a2311c17c8c08957b26cc5c3830517cd26ce18082fd16e926ae5c4830105fa2dda495cf3f02c2413a477c8ef158924865c2830517c9247e0b0816702d23fe248bc0ef256523b668c832d1a45234e239832491974c7481f48bf917e410c2068fa4917f103c2048fa2917736942498e1a9163349c4488d308dcb188437248af9bf215f4456c037074522a603183889137039c9b4489780b204fa448c05d0c42224244ac061027d22461a88cd0845f1884010822e9117187c1708d8890e3187c438887f94b6127c53b48718c3e21b624d84a514c521a652e849f14fd2196249848b1b8121866588dba90b339642ae8eea909b187c16c8eb28393017466341c38386))) (q (ReplayFast.packedGroup 6 0x3e54187cb770d6d08ce1198f0f0023009c01680030022038c1498faa802337e40084233823a3e347e08233018e00d4394423380ee062408e8f8d0d9a49cc1878fa5088e3eac7d3823b1f2a0b2c1198f9d1f363c64083430f806a04747c691e900ee000c1e9848f1f4e0c3c23084ff02e64ef41cbc935093612944ac430f8d9a49cc10f8f490467087c2ad8189023a3e340138003059645fc5f28f9c843f00d41d14189806a47a408e83a5046647cc369830f1e1e087c7ca81891f324c5c64e92ce847708ec7d5418980660a0c0c4421f861e3c3c11991f30da61c0442383a5018a1c1c2b98f99018e087a187c2330e061d9c1d283d507a23e447d28f9f0a160c3c1cb8f99047a3eaa2b9c3a5018a15cc03e470796a615ce0038214846704747c68233061b069c7c84233823a3e34084814702be3e4210fc439023a3e340628109004e00b400180e31aee03947878f9102ba069c7a58b3083134c3c7d5411d806a04747e4801f043e035c7d582871f320a447ca806b1f1e0a4c7ce828d1f2e0b940ef8c9d170a024c06281091f3615cc787870702aa2e1c9678f910d9a1b4c196872f0ec21bf43c28717061a074c1198189089223da383c00302a115ce0b79266823b087c7d582911f2a0a347cb81df050e3e6464e82931f3a3e3c08e811b018a352c6a3855b0ae63e843b28707042d1ca6967871f874a47a2349c4bf1095087e7d585c9005a009c00180e301ca1a4c7ce821f1f2a01ac7c78093023a0314084803500661a5c7d381b10e523e8c22582c9045a406417182431f2e14442ad85c68da346fc7cd46938e3e08b47d586d11f1e0bdc10f8f95023a046c0198d4b1a8e1d8c2ad85731f421a4c3b2c1af018a042401a82e50a22062422484bf10963e8a3b1c5c71f551ca642583ff09b2133a38fc11b1f56087c7ca872905ee00cc2e3855b22fe1a4a368c027005a000c07280e28d273e5c33fc2f10485031613980330d6e031211dc0351f6d03160628273021200d400f8027005a000c7ca827f04ee3eac7ce8f990cfe3e940718d771f223c3c11d82e329be3e3c9d48f9325d617242e380411f4e1a4c284871f023a11ec7c6884b02ba3e8c3688afb20311c7e2ad80cd018a352c6a386150ae615947d08fa9076248a470e8fa3080e35ca11dcf9504ee3e64001802d04e609fc7ce802701c609ec7cb803304760a8418f467f800619fa2bacc0b1f3910e61438faa872f1e0c7cf83a50a16036421c8fa100da11141a38493072e3e342458fab0ab63e9c9118e731f2e3e7404a81a9065a3bb438881d302aa308a21cc5cf1f523eac1ddc56b17b10c3e06c844f1f4622fc2218458847b000c1438d77003a00943fe8fa8843b0a1c071421381de07b60b4807a8383156c8f88faa801b09fc0388f8d03660b2c8908f91065605741878763267a49fc00682c8802347a401180111f52397c009c0230ffa3e646168f9101ea0d5c7d18097069e3e7c01a80031f4a10e445f84430a160ee422c88cd0f221c7c3c24011a3d20d5c7d1834f1f3e0d140088fa5117e110c7d283bb01b23e4428584590f2a1ddc8b78f931a1630da008d1e90206317a001c0131e1e000c1d280111f4a035426483b91f3d004e0018011078e3e92001c1ed1f2a00447d28003088e3e9c0de8f9d03763e341658f9126020364285815f043a306a001c0031f3a06e40de8212800700447d280d900063d2c7c881ed1f2a01ac0d1827f05921c5c0098f8d03763e9c284821d0382074a10ec0d501c20cac19682ab1f3107060dd81c11f4d004e0f68f9500d600447d280d91e96068c13f929b257a0b2c10e801302be2cc2109cff91f19036607b8f908007156c6ab8fa100223e940018f0f1f22084c1eb83d11f523e7c28580d91aae3e845ec80111f4a07b47ca806b034603847d188bf069211643ca87910eee1e145c0827b04ee3e4c7cb8f9903c6095c11e42139aae044e1d08fa08007000c0f68f9504fe084c7ce9003200a15d2001c55b1aae3e847e181131f3e3bec7d48ec100063f9a089c0431fcd036604b8d64802303640088f0f07aa3f1a06cc0111e1e03540458023003e08c40898fa923323b7c7cf80dd01b2309474683bf1481044e0088f0f1f2207b47ca8d4b1a8e13547cc827701ea044a26ac3df01aa03841538efd08d62314612411380223c3c1ef80d502260554047411380223c3c1ef84d51f4e25fc7a5811289ab13540dd8f8c89ab3e3c0de8f9d03da3e54165876524c613524bfc44d20163e8226acf9d03da3e540088f0f1a1225fc7c9411380223c3c1ef81ed1f2a01ac0d182c923e6044c7c6848f1f4e06f426a8f9c822703545ba401183da3e5403581a300223ea40898f9d037206f48018f911f1a3e3c7d380ef012636345fd8fa120163e6c8df92fb1f323e7c13b80432481402e2258fab20263e8a5fdc11317f536361e984971f41044e0088fa903da3e540d180e104fe044c7c681bb1f1e3e9c7c8809301de3f0c6c68f99201e4054388900aa02b07b47ca806b03464d243c28fa3089a3eac7d083d320270d5c984500f86563bf26c6cfc302263e347c880ef03763e9c0d1832d1b1a402e28381d29b1b3f0c0898f8d1f2203bc7c7809303763e9c0f68f9504fe01ac0d187110e2e1e14596844d0ab636347d041139f8207b47ca811309ab1d947c741138e02211c0f68f950596) (q (ReplayFast.packedGroup 6 0xb47f48fdb048e3f8a121c45b23b50886356833e843716fc23341c18b1a14842e887d90a7906d661a892a836716f42ab418985ea096c0cc411385a2123c3f440d986c60fb428d40cb837a13fa062c5bf129d01ce0c98c8c805b00b488d824b21c900b6126824921b5004e07b8ef4801f31f463b400781fa096499a400380e63e540078f8d000e000c00992e31f2608847ac401380e63e540078f8d00263c3c7c8815d000e033400180e51f32041c13a802d1f563e5c7d0841b044e36ec2ad8fa323fa2f52039cf9b001e004c003827f1f3a09dc7cc833500cb05cc16b402d800e09d47cb8fab04ee345c7ca4007800e004c0398003020e00b47d180651f42003c7c68d0f08c203147d5402d801e3e34009844b005901ce00380cb001e3e3400180e500263c3c0828fa51f223eac223807302ba3e9c7ca8f9b1e3242347ce407380ca3e847d5857d0da101960078f8d002611142268fa5005b01947d54007801e3e340098f0f1f82003c7c6830d000e3e547a5800301ca004c7878067005a4902003c00f1f1a004c7878fc1001e3e347a5830d000603940098f0f00ce1e1494d92410d9a4af400392cf042e0e941c9855b022500b60208f9303c20c3a006c0d70d6d000e5c2800d1f2e026c0168fa100ea000c071828d1f5500461d28d0e801b03647d28073005a3e8400680111f2a09dc0098f0f193a019c04a85112536156c95b81111f3e0d3c1cf80131e1e00341d282628223010c1de8c1c81b301cc0168fa100ea00340088f9504ee004c7878c9d00ce000c7d5841b004a038c1468f97012a036494d8511256e156c90591c51f3d03667d5802d1f4201d4001841b004a038c149857480e701cc06c8fa480e701cc7d3800d00223e5413b8c9d00263c3c00785731f3a00b47d0807508863eac7d1809d1d4d03667d580731f4e00340088f9504ee32740098f0f001e15cc7ce802d1f4201d40c48ea680e700340088f9504ee32740098f0f001e15cc7ce802d1f4201d4001844b1f563e8c1499280801f003c0018152805b2e14007800302a600b47d2800d00223e5413b80131e1e32747c680730ab63eac20d838f089a0192039cfab1f1a00b47d2800d00223e540098f0f083615741db887917422fdc032c0651f4d00b600680111f2a09dc0098f0f193a000c1d884451f561acc2ad80731f2e026c14680e300e23e34016881700ce1e1494d83f10d9a4af400392cf028a0852016c1b3005a3e72039cb8500e500b60da802c80e700447ca81df012a11140098f0f0762003413b8c9d00ce003c001878525361b3495e92cf042a05540a28f1480232ddc0088fa500e6106c001802501c500460068297002230dc7d440118022000c48e400d9f32003403a81c104363ea4001843901c621ec2b58faa801b086c20d800c805316fc48c400d9f4207040018fa5001a3e8c06c8f9701364cb49498f95005201c47c680131e1e0c34088827f0eb903667d081c100263c3c7d2800d1f4603647ca827b170a044206cc00300e60a0c412400d9f4a0034361402980064484996400d800602749498f951f42111406c81c100263c3c0338fab050e038c01480711f1a1d847cb86ef048619f418a800d1f391d8622280131e1e03640338f9b066a3e742ba82cb1dae4af47fd475d93663e72390c28925c609ba361c6c31f551c7e0ec8041183a07fc2a0c7210da908ee14385408433086410ec0411159086e7cd821d0436037c997421b80263c3c0398f9500e2086c7c6800f00063e740d9823b2119087610e8faa871f0edc359421d804a0872009c0131f42003c0018493071d0876001821c847b015c933401380263ea47d5823d1f321c7c0818bb28e5f0154990471f9f5608f47cc80131f5200947c8806f0006038c1398291051a0a4c7ca8f971f3a077c38f855b042e4af43a193bf1f26173c6a782308e3f3eac11e8f9900263ea45d9870382063c5a009c71f1f561c0c7d083d700264c22381c703198d1ca61eb857107411c7e2c5841a8e0f0a1c6bb4703801e000c3ae814c8e0311141d38e008da30e8c01b8a911f55098e64e800f00064adc13145739f1a06cc5c4441b889e35146a48e46818f06a40634263a59e08ee0aa814d262d08ce1a7888e823b119c26e846a818f0cb40e940c580ca3e9c7c88f0f02ba050c0b98507126901967c88f0f02ba04740328f99018a01d47d084491f46031c06680731f2a3e6c06f80d31a96351c1658f031f260a9c13190652392106c234411d8312000c08e821f850e300a0c4c031013a00947d18fa908923e842b583d3073d01960ae80c70196003c00180731f2a4e6c0328f9d259e3774369832b0e2e2adc2818188823b3e447878f99043e3e541198f0f023a05747de42339f223c3c10f8f951ce615f47dd421f82ba031c06580cd001e000c9cd8f9d1bba0cac0c48503156e39cc38b855b1659062634b84fe823b0a441498f9527363e72007c00f1f42047466340c58da23e72016ce731f4d00462b68faa801f04747c6830d04763e5401a802d023a3e340c482cb1f3a031410f855b0466004478785730006003c7cc87f91f4a03647c780930e3e4c9a007c0111e1e08cc10f855b018a00d464e91e9074a003c9934573850a0a2c7cc8f97193a1442008c189023a3e3401980110ae63e72119c70104663e72380c189023a3e3401985738596) (ReplayFast.packedGroup 6 0xae013801b273a01d403783e9191e4dac22d802b1032034e2de88d6804f006c42a80dd01be034c038806f05560b6442782b126d624145a18173105e048444384f123d61974435401b80e201bc013801b1e1f04fc0b94c8f85b20372417c0df00ea01c433e85cb191d0376433849f01ba4e5c038806f02ee20ba776c07100de009c00d813d1e5d0c9e31d865081bb217c6d8888710aa216c77685a101be037419385cb1e070c048a04ef5a3863d82776c65526d53b9e2ca86438c56190a3f9c5210fe53b7e290858d0a793b5e030895698371864a194857962a3fd20fbc6110c0e1834309858503ee215a1e1c28b07852fc622b845517e117ce60d82c30bda17cca184ec18b4653dc2d18eb78c9a180c2aa4eb18a5e07842a948e380a6022a420c8e313e1193e327884083233ac40c8818f20453ac6001818d1f9d193e3278193031a3ec2002c18f00093a8e26b847c9c0b3acc700ce010b2a4e92700d3a3148937f61e8839c9b830d3c08fc3d123d102560f08055023e0032049c0950126425a053c4430816116497e80a697c30a6c4af43979e6e0e5a0afc48f092645a208fd3cf023e057c9e742cd859a13ea1b9c483009a0dca0afc05502bd28de3528b22823f047c0f08055041614ac609415f83c249d208fc11f17c1051e0d3815f028d047e08f93ce859b1404352869a823f07846ef83d1146e07841ee806f0d6e0a4497182cd004a152443a857f023e0f446e0411f946e047c0b88dfc9b83173c647d063092644e251bc3dd059a46640f0922f1b82380497186b706760a442368c8f22820cb4897446d88da28da700cd25279d37f60f091990d6e0a448ad4df993be0a6c51b42cda33237e4166907f233237048ac42cd872238041d283d11bf237f48b093cf0ab6078435b8273245e11140368dc120a641f48378097059a3cfa700c1e100aa082c1a8837b07fd37f683d8dc122a137e61e881e10d6e0a4424991849bbf01541054dc182de2f8208cc1191ff90c9629383249b771a9428b4db79ffa22542ab4d8d80b6082a6bbc6590cbe303a57dcb6715f601e26b9c68d09fd359603e86cb007e000a6abc61d025a11426a7c09b27d1267e0498db693270ec45d0498b9326262c4cf4d4b93b2274c1b589ce9a9343647ec824921c5351e18a82ee801b00340454d4582660662416c82d064101e601f80ef02c601e268bcc1b058533b633c86710a39337635383150681205640a933a999f122c247906a998f205c2c449498c322522662c62b0f612fce41a8bf29963167c9cf4bb98a5606ca5b7c15f1e3d2bce04c8268934f2bc45dc42a987a60aa223bc17f08ee4b724c4caf3131204b45b7499580c637f24c9c98b13291d1607a829d0e8a074a4c5c9931316269a64ed2051129262e182898a9683039c6ef4b07874a01f24a5c103196124964928cc5024e04945a0492592b22494096894a95cb2b94583499385fa0be44c94c8fa19e173c85d4c8d8c3618745864ac58c3618744f6427d84fe09f48794abd957a2b121e1c6070bfe183430983c298fb046c7d64c778c5e18dc5ed4ad795ae33725f2c1a517c9211e0d288468d87010c3614917834e245a637c095191d200e07892ce835f19644014005835e0012634c3c91b8111ae082846a98bf1ab495d402989ba00a2604c10118111c1e04e8706854704141514c5d8d2e4b4a61bc09925b5309e0738c2697c705ac5f146cb807a1b2a5b3c18d16cd30d633086010c1217142c28663193e4b4c0674c3381fe333a616d3f90b5d307618d947a966b042c59a4c1b8c36518260bc63b2821200e30e88028b6318742d84c1581e248a245cc4dd1171302e63784eb18d12fee103820b03c631225fbc05f24412f960748ea2921b112c204850926c624346a1483f82e220fa5eac4dd0a3a19c421b4bb3849230ca146c28d24912e3e5c783b5075e0ea47ba4b8f971e0f041dc8f7a971f45b41e38f70971313742dd845b06f610da5c3c3df07ba3c825c2c28f1c412e065c08140859f1d6416745cd89d617325c0c5bf29212dde29b85a696eb13ac75b4b318c76508488e8391273d2cb61f58e2907d117360e385cc956f14ac88e8ee70afd2a4e35684df1d6208824a9c4dd1565190e98c864291fb16fc48d47258c424e5235ac5a11a490ade0fd939080130764035824d008e024439280090db61c6c35a86f703fa0adc09191ea84ab02848d082548edb2a4c47e43338666174211cc76d047231742558952952301841c34a4fa15a416c0ae8f50947743cc17290f89367152c2d447ab87e61eac2d9497f8a4209ea4a7c62b1257185c974491d8936274a47bc04906de305405248cd8c3a1f9c33387bb0ea6373429f48c5a4561a1a447c1a7039921ee0b28bec90f30594719484782c62e3a412c56d17991f661bd8c808ec71d8c3ec8a4e902f0d648f447f9851e3afa3f4c033006e512474683868fb34d543b1836714811d96126824921a91d8e51d93548e5f095c39747618c7a1a723aece050d391b4617c8305182d1b0e1e08b5f2572084a359c16517da496c7194575821a1bca2b9c44b2625146e0ce80590335144602f805b033d10e63f085e90a79106e02c9462877b016405d438f86b20e7a187cad719d5003e676800e805317dc3008028861b015404642d18c3a46e213dc36d0a79098e3398440826f00d40118136805b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab2128c1771f823eb20d7c25113a5048e25a81231e9616444b98a83095a2832091c4b90b323a9c0918617035e1bac333875328ea07d46768cb08dd7197432d8f4900de29aa0d7c4b90c2e162c4b18a05141e196c94381ae8a531ab428e44b98b2a297453e8971141612b609684878cb6123212ac6ad1171077635383150ec1048e2cc8bc103ba048c24f89828247077475385910246127c59e412393ee196c0128599024612b430b885f1f7a121c0fa849f16522a54586829b04a907762c881dd0972127c4da44b98b32048c75381dd134e185c7de806f090e07d4a3a87530cce197432d89ba83bb3e342cc81231d4e12b42278fbd00de121c0fa81dd093e32aa0eec6170fc220046ab92110f1a51d40ee44878a5618f4012858b1962533433c83cd1b7615fc27a85c310cd07765078aa717322e9c05083f3082506be6ab8fa3097104ae25289f08247378c2cc812308b632ea091c4b50b2212b46f1844f0b1618a420e8123093e25aa091c123093e2292091c2b10c2e1fec33387e1091a22148cb87550f2e1d4c095812328ea07d424381af198232140ee8ad0890f2b546448cc303bb3e8446f41af8fde1a0c9308307056201a4243848f035e0b4c0ee85290dd5269e24f898c895b166401284ad1d4e11843568a370c4216f44d38661147e217c8e48b210681269e2cc8a371d4e16f425684611e3216442de85990c2e00942c589f513f6278c29589a7195e27941858b109e333d2420e85990c2e199c7c6875328da32c251bc5991d4e12b432080251bc6310442fc461147e217c27a8a3710cd378e3208f49259a165452e89711bc6282a5e0c45b178232ee4e18f189783165465d86410c2e2f043f092111f324b325e0cbc109622eaa65dc65b197512b62568f8c9f871ae461444ad895a166432082d9004a162c7de852b0b7a269c2a891991f8305e408a81769f7b165424f8a5c9ddf42fc85e8497209d2fa61f483eb07320e22588c035003e22724d5c9ab162107de2ff81f69187230c5f48eef21053eee32f865b1441337e24f947e997732ec2588cde904711c44114fb797b25312512ca9714493ec602f803898430db46104f498cb23d227d5c7fb101a1e5c9f64f179e2e09aa6f1c2b1110937663fd91971bc60c042838dc88b3316646ec4fa98c4216ec4a94fa799da2a8c8ff4fa589ca113c28a4fa383ea3e861b194cc9f3f244c1c14f9d8e921d549034f9b88560e027ccca5d16a225c27cbc3791cf53e5652083409f2714ac88e834f19ad3e4626f89189f1f16f448c4f8d8b22127c52f44ad893e12b44984ab7a73e19e433894cd0a3a0f3455b4f3f806e3cfa7bdc5bd134d3d662c889f49e97164452f4f498cb62a2a79fc0350046489c2de8f249e33164478c8a729e6f035c2344f2f8ce60672792c0250b1621d452185509e3f0f4404a911c9363127c4d84f198962297a78bd46f04d933962738ce491a7148c4694f158a3602f40ce4eed82ea05dc029944e9d4f127c2528a5a9d1b09ac6c6826c9bb3127c51e4d5f9de605da6a7c1bd01c5345e3528c03198f219c28e4cc58b86038a404c6591011323e32d8a7c984b137428e4bf389da302a5eec0b709c206725bec6ad06812a4e26e8c24906b4d845498c5e8da320d43688b7c972f01046ec46d1906a1b445ee483597e60be441a8b9698f309b40f38d8c98cb18648034c0389ea145a5fbc5c70d352f4e5e98bf7081610247f54bf7a28a103c7f64bd39fde455420691468d3f13d42e3869e8d0b13d418b86848dd31ba41354b27857e205a58ac60f0c26331a522ca3d093e2912435cc5f113213d4435492b8c5224aa05fc0fd017d006e00d8d4e90af006c42b4add80362fda416c01b1059269e00d89a69527006c54947e980361fa23e8c01b0fa12b0e00d9280843f006c10f4a43803649a2421c01b1085229e00d88a69483006c5934a3f80362c5246ac01b15b90c2e00d830a8fd7006c3f5468580361a1222ec01b08b922ae00d94de913b006ca70488780363a3243ac01b10e9220e00d932c90ef006c982487380364c92437c01b1d4d21ae00d8c0281c7006c07148678036466a01cc01b0071218e51e8a411402290c4f4846f0c6e32a2278c3f31111094e2788bd304a6134242fc01b0c7a210a42dc2f9263521562df80b704dd213e414836d10930fcc46a482f813e066240fc36d183517962f28659148d1ec626c88fc8bcb2b0c03785b9947e126c51e433986da07020afcc65113a31e2037c4d700dd01d626b851680e3263c2dc85e480df13c46dd402b8b76476a013c65d2361006e00d802700560b540af402ba72e22ac40f401b8056006c95a402b8036207c79282dd0037220c427801b10e601c4037885502e618ac15881210f61006e0158027273a22ac19c801b109221bc26f8725276100ae015882f00ea01bc6af885f109e21541f382b110b51ec62ca87b090b70d8c42781211a2e219a424c4b110cd20be16e8eed103d00ae2c5807100de20bc0b98883109e04840158854905f4dac01381d585ba073e35683428187075406181ce903312fc0c24027804e057e40f84a110cd009e013885e81bb057c836402b85623312013c867004e006c42a80dd10b601c4037802b0b16323c30f85a10b46192c0328121273a0a6c4278877109221cc9c3885d0a421d3c43187bb04f5037e05b85bf04e1) (ReplayFast.packedGroup 6 0x3f6e80483fc9f7b3ef45184b3b8c322cea7ecc1030a390e3e4a18b8f0c920e3a7ebc2852429203e35186391fae203a788cf1103220ec462a4fd789ea2c927e7c5cf22b53f263398342889b43f4226910285cf18741734fbf85362762592cb2526f91dce62c8c55074e06460c8908f03223efc808452f98b20ea462a430fa89214ba049c4f90b8a0c3c049917d209642948939117009a043403581df0ee514be2de852f0402155a7dbc61f0cc21a8c42e44178f161b2420b824d0bad2e264e1845b171216ec1bd8fb723b517d629385f49d33149c4d3476b9d321daa125c24b2231286e2708a1a9677186c30e8b3a9f8f235421e4bb5825a298a3b6cad3025a260206cc76d01b22ed27deca2b06d6289a7dcc9f703f62772497c92f06da24c27d1c6710685230622783ed1181311630c8c449f4318bc2768c848f7b18643de4b618b1a2d82665c6591c8d1ef63198fa08bd7343c97d843e8a7b148430c853d19961ef42f594349f4313ac6424f998ce60cfa252c49f0949242e0fd861912153e5e04d809904d93d5e3e0880d1ead2bce04d8af29f2b015c1c344a98952218a5b9d3110d95242e3f0890b16e53e36099819a86774dbc19d4add962a2b72435c1e3245913163009418826b04d426246858d0a0a7c4354b15806e506a342d36118be1a145be492ba83e4b72315c595125627dc507862b162a4ee27c3c6190f65044e3a491970eaa044a7bacfbb1c8d3d6624f8a649eaf509c24593f29eab0ac432c91ea9ea7040c23343698a6e0da27a5c6690cda198433184f90a3a116c20092c1019d376632c8dd899d318646744b758c5e2dd2790c4df03353c7e0688f949e330f7478f486ba6c221aa4c9c44513251ee63f08a0f14061ee45024f1585620acc4fe4f1395d213fa747c59513b10da61b48862814f03b40534957826a255a732c55707ba154a6fac13f02f1378e26f8f149b6f1f546db4adb95b6033a55bc59f156d36fe1be8377113936b61ec8512897704b425d8b509afb13d407147338e662d023a2c279065a1d12016c09b004a02640164bbb8ada2eea22ec45d07d1338e04d809901a2036c7474c8999122442016c02d1729338669c86ff04d9330620784091fad02864bb8a550142277a65dd3d3068132ce11589a684c3016c1304caf8a4e0fcc5da43178d4e0c5c59149af88de11cc4d747ab8a4e05fc3d54ab58a462ad2655c49b1929326ea2f8cbc988b0db466549c199c227040e38c44991332cc9334be197c2259253bcea714ee126c53149bf82a605ca34fc9bf093626e218cc6a701c20c6434f42b98572223223ac4750fc12c9634c85c682bf2c940af4c5b8c3237d262ccc5918b6000a490c41b0a39203e18f8bf68ac714842b141c5901e0714490468b8d16174a13dc36d288609ea61fd24905e910ae21585c0980f12744dc4bdf87b214725e4caa1278d2dfe1e083a91edd2db65b6830506022f7a5b6cb6d05fa2dfa407cc07187e0be45e442cf8c621a0c167880e990b19646d64c83a94e320c8bc83af22e1320e1dc83a923012c966418c85197920c64188907964a241a642c36706d6326a641c36906d6321a606d18f18192dce30c945895af18b4199430f861e139c56b43658cda198c33580cf06ca2dca63bc1a516f1230e46182cb1f71250e4a183cb077e0f147ba4b29a162475c59448cb98aa3c441d68c59000631dc0c7900c917f22fc465903c98ef407c1d690209287250c1e083b91f0d250e7bb83c722f1109e213894298e700d41c34c5788ae114c5264c0d98ae11546394bc197823d42193c6ab064d302e7aa83a91ea5300e883855d22a52fce7898f5697af008c1cf45418a824d125e0d0fd076244025d9cd330e160d02257c4af14bd2e9e8688fdd049643ca5ccc251067d2dce2208400965703c413b829d0e864adc95e8b2a96cb1fac2e0425784ae534259acbf31816139c63a4b3181de074a594d0b1276d250e2558942964333fc5ff83a71931253e92893c2811f040c0474497892e454a0a2c1451409242630c8908883b253c20e492b8cb624aa58ac975025a2982588c4e50a292c367da8270929f127c4a78a608f731ee473244a5894a320a121c5bb13860dec5c4845b04862f646be83e295ab3ed48f3827095a321d40d9494f8cb6048c4a74ac1a12a24440d040c59e42235406247378f061cda553c0ab01c52a5633f82ee92e3039c4b84a378d4a300a314c62918ed27960738bb28fd300bc3f4485f874a217a3a6c0f70e99221e4d888869377137c60049b5806a2b024d8c52d1f2d0f0e17683c2822718bc08949a78cb64dd221cc619087125c60248b6491bf00fc59a48a78b3a2cc2452c04123c9062615e81888fd300843f4457582ce15d2009c1ab002521ce07a8b7290bf0f24671484581e230323f7c61d29051d362228bd68d7b025c35e46f382ce1bca375c65f1089185ea6c88a68b3312944d845918c0a2c522aacdbf1fbd12e628e8396896b0c7443944ad863a2ba43b044818d4e0c545fb412382461072129c65b141d048e7de8ea70246166424089c3095a137c32e865b1e92094c53544ad8902048c2c58617096a1d34158852b058651d409081f5299a4e7c6488fa68903048c2c88a830cb63d2c7ac82b10c56162c30b8667091a1d4c090848128ea46b40fa851f1922154c7d38554855b19c4135426184c2)) (q (ReplayFast.packedGroup 6 0x424087905b02d64cda0e8c44500da142c11686fd05921c4414c81d088fb174488090ad01f63f7406a874d0f261b6c961902d0926416c0b58d6c877742b407d8fdd0ba24404072840f00921d343ca87930eee1b6c2498b5b014a416c816818b027103262e790f48003174488091030002142485640018002029e87e80798916440a000d103000201e487f80a71fba03f41dd90f4814f440c000807921fe1bb406486dd256e0eec87a8101215a3d4461380a702c640b2064d103000201e487f835701a203247a8810121ea42b413a90f307fe101c64f8b4525861364868902d18f6078c7d840c981921bb407290ad08fa40b40b181931cee309a23ed0ad014e1b4c38b863516bd029e03b86ed01aa1b2c61340798ba2440422386ed01aa029c3ca8793256e4d0c36d807921ea03f40808fdd215a3d4420592c308fa309a365c1551ada293a03cc6ed0ba2440413c90f900f23f7438690fb0d9637047a8470da6c6130484940798dda03ec7a890ad100601e40aa8a4f266240b2053c6ed0ba244040728459081610247ee90fb01fa029c87a40018ba2440488180011fba03ec07e8f5121ea1c342e783bb220e441487f8233123e43ea386cf5100ce1744880844701ca1e444cf90928777174488085cf220e0eec8824001a20600040f6c48f20b5000600090ac814f173c88382332209000604885d12202440c22386ed01ae07b4009806700023d4408090f50e1a43fc0538245049a0924868924921e51c360338f511a1e02140a741ed8dda174488080e50d9a1e4422c840f081643ec87f8d0f07a23d4401e81ec8ddb1744336d101074a0ee41d790fb25f643f2306c54f1ba9174607f81031fba3d442e8860d168119ae1e083cb076a43ec882823321f9183636786db220e040c7a880ff1fba00f4856810521ea039431a80a30dee2794122860c8c6b063c849460da1a20a34879460996d643ea2e8c1031ea242b406a81550ba111f60aa847d149d1746527816308fb35b481644058c321fea201c6a30c724df475f869a86f336746cd867a81b3148c05b8e6f089e03621b0c61f0d462e02166d22715be11f2112c635060246ba107c6ef0b0104964b589ed024a24c20dfc2fd118103e626e85d0819f21dc00d82cc815f0f1c70e4093812626c4331884b2592033a049c66d0cca16f404980af0402153c12d85dd200a1102057c66501264ff46bc86630c1a1824300860b0b7a19ac1bd837915aa2de40578271041e51043c340af8cca4ff45f7806b0136198c203870d015e10b412c80cf19f233fc5fe844301f209dc3c3930910de3264681834b0ae606c497940938c122d1c3318bdd0b7a024c13792e5118e1c348f380cf041e0bdc1128402812719b42de854f200e02bc5ee92a5012616f40df836106821bb43bf84048ddb2f7495285bd012602bc12281bf06c20d04331866d0a9e10dc64f83ed11f64a543bf86ed17f91dfe33086651f6a270c2d1841d0b8a23bc20146ed96f22fd45b88cff0efe34545f782e5088a1bb247dd235012a1e1a1b0c66d0a9e10dc1b0817a880b31dc5f543618cc60a4c20241bfa49e34240df80ce812716f4336854f0cc6024c01a8ad9109610dc68481bfa58e1e1a049c5bd0cda153c5808bdd0d3e402495281bf01260d0400289c311f506fe304860b249e0d84067838d258e2ce2049c54f254a0d1406a80e10cda2c0433186610cca309480581bf1de6024c5bc8bf517fa2dc46818cff17d60cb49ad40938a9e101c29b8fb5027202541d289c30b46107404941bfa01619943308321037d402e331866109f140262a7866d0b7a401e1368441247e40166848786a00704842f94cad846e02ca495c61d0cbe24ac33345f38c3617ca495c75312551a2e31884e924110cce34188110d922b2c656868b06653ffe30e865b134e17c48f54cb98cb232e2702ca710936297224bd15f092e41a26e1c0ef1b8519ae31085570cd618525e2c56d17892d862d78e048fe719841ac462796c22d722c7c6270fe6163a679c71324ee043c0c28c35897e13e25c1c76d153d1b461038c431c55001636880231ffe198c3308665006a00dc80190050b8a30d496985dd25e22c0c2b58b71019e2fd420288d516f20a1c5908bfd19e62e0c0028beaa00b008c7ff8786a007008c7ff80370d6e0a443c346d180463ffc33186610cd219943c392d325e22c0c5b880cf080a1b4414383409fff19843328fb50116040c91883649437188433086a714353fee7e485289ff306f443b4fef8d5219427f6c63b24d93fae295859d0c76335c2fc829123d250827f4c61d20393aee54e8eba9f7f3efc518469f8406080401c45998b321a7a655ccab190d3f9e13b8ffe96ef103c1b8c3a70dba1ddc94b83470e020dc42ad8b7684c719c4131400983b200246694ecd84de09c414093aa82a30f74584414f82a2053c06a8ecc9e333c6446c4f2d8ce20a9497f888304dd2ca62ce8c908ff320943fc4ae7873e2ca2460c61d0cbe176c80e87fb101a1d6c34384c115cd17462e888c10b652c9e0fa86ea8a4b2c9c8f444518c3a1142133c52504ce4722791c56b07412dbe4428a3c923f110c2048d4291cf239c0f3415b923e2dbc0ad81651e592dbe48f8b6f1e450d661ac83a2999f12842538a5a81bb333c06e47f9a42a1fe49be494b929630027f1c28927a609a2639c01f18e5) (q (ReplayFast.packedGroup 6 0x140c0c580f7039a1c5495b8b2f1ea21c643b383b9010e08e404491fb08b2102487f408782ae065c87d8059220242b484981a50026140c0c580f7039a1c5495b8b2f1ea21c4c93b8001097e30bc04340898886371c87f407982ae065c87d8059220204dc7ee90ad212606940098503031603dc0e68715256e2cbc7a887190ece1c4c93b84df080e147428a8bd50e9a1a9487e910715621bbc87c90f305ca061c25f8c9e80b3065c87d90ad21260694009818b0a06055c02c8f51008603bc0e68715256e0f0403d4059826e3f7402c8013000201e41ea808902d6416c2338e391c7610c48e4847c80f304dc7ee80131c7238ec87e80bd086201e205ec19721f604dc7ee90ad2126069402c818b0026000471c8e3b017a099c6e98079a39201e2133c2450a06055c0008e391c7643d407a81cd0e2a1c74245910304ce4724868846704be013c1ef90f3220a076c71f4197826e3f748569093034a062c009819716d60a64222d1991ea10a6687e850302ae03bc0e687150e2e4adc14c90d1076a30e214ccaa3085a38e471d856904b6099c87a90f3089a31ba0cbd0ad212606940c580130a06055c88080f7039a1c5495b819705323d445e0934a8533065c11cc78721f9065e000819717ce3d420cbd0ad21260694009850302ae062c88080f7039a1c5495b8197269507b62038423088a11620cbc3c7220104de04f935f0025021e043905a821f424c009850302ae0f0461386d30e2e01265f290ac8027055c0008239074a004c08790fb026e065c0c58299080e107c7ee804905f207b47a842f9984e039c76a42998e1a004a095c12b0bc1065e09b80130002065c20f83bc832f065c7a880010472004c0f6c3d50531065e11c8fdd0026065c11c83a502ae004c0008469080e226c12287f0832f0e947ee8157184e1b3c36d800121a211a4203889b168a09145d3933521e904de08790fb000204dc0438f51008608e41d281ed05f23f740008137010e3d4408790fb21fe0d2436686d30ee21c5c0cb81bb220642b48498b5f0ae6062c20383bc832f0be47ee813707f200040098137010e043c17c8fdd25f2065c7a890fb1c7238ec0c590ad0cf61b0c8818d73220d0fe608a889685f3000409b8087021e3d4487d90ff02ae18d44b84137802608e482d813707a6124c87e4137a0b6004c11c848f0926440c87e83d505f205dc09b83971a4a0e8a17ccf5121fe043c87d801302ae062c4b88fdd032e05dc1cb88051066194a0f6cf5102ae01fa087c01304720f340f6823900260f3487e83db0eae122c5e49102802744043bf810f21f608e4000801307a20a6604381eda1fa031e249905a8123101c21190ff0886060c22c401382ae154c08a80130fa6440a009d1010002004c0c5848f20b6021c7a890ad03562a3a009d0ad03da06ac88080f7088e141408790fb04720e940ab8001010e3d4403382f908b2101c91b8fdd012200f461380c70d9a0cac14c801285f303dc0ab81839bb61e52087d10102ae000408791030a0a111c856848f20b6021c7a88b2f0d861b5c0c5876707f2350a087d0ad021e416c0dd8e9a821f424c0ab81832202142c5f28fdd01ee4eec08783f9047215bc7a883a50f221e543a6845921fa110c1eb910721fe2ac45ec8ea705f21ad45e347918002043c0ab81832202142c5f28fdd013203dc9dd856f1ea208e493f84931a7a43f41eb82f90e0f21bc88342f9a20a00041de836321f20be419690f5254a396c8688c8105e614ec6024183a202043c1fc82390ade3d4428580f7074a38e471d87130e321b6c3b3849308b243f422183d7220e43fc88285cf21ea1c1c9b7824523c23f742bc8896821f069c880815703162fb438a871324fe49dc849810f19e634f40c18c2f1b6212fc27d81bd21f23fd417c8c3c8adf050c880850b02ae01dc2a9c17712690fe60008407081e0ef47ee429984e60a6415590f4866f0ac47ce938684730cdc0008db107f208e44718aa109fd0fe61fc910288cb238c7a843f99b6242b42a990fb02ae000424590fd1a1e43fc1a4844b0ade3d4402183c101de01ec59a86cd097e1dc448683f92202101c232456f847205ac0f645538aa643f403c83371b62154c87e849320b606ec27f455380c238e471d8dcf0aa622541ce852b0faa18ec19b455380c20d3c1c18dcf09c222dc030834f07062f743c88adf00c2373c2a9852b0739154e0308dcf069e0e0c2dd8e391c761f542a9856f073d1e46030834f00721e443f48233220d1e460008995220a13247a883cb0b711e1e249878702d6416a3c3c48b0926440c99c905a8eff142c856470d800211a20abc15721591b865b590fc8d974ddc56e415782aa00043658f510dc2416c0ab8da720591bb620788f68dc31b840b2902c8dc31b2c7a88001010d1b2e03b8163205a266c52746358c6a42b22e8d31123c111f624791028777014c09f41d1883a24f2063c50b02d248f41094001a20e07447a890ad02d21bb49a585d122020eec7ee81d11ea242b40b4850b01fa43d400080e50da61c5c62e80c721f1111622190fe877742b40e88f51007a1bb42e891010a16084c0b486d30e2e2f9484941d18ba244040e890fd020243d42e79107220a0f5c79141d181f63f7404890ad020243d400085d1220203941dd90fb08fa101c20590ff0dc212fc849818f034a07445b38185205a) (ReplayFast.packedGroup 6 0x2e2064c06d21fa004c8168b6b07aa43ec24188ce814b440c009902d02ae03dc07480f522023f7487a809900a2087c8fa8dd3037644148cf8175233243442ac90fb0a76120c4aa4049a20e005487c8013205a01240d4805921fe025c98f86db0f0a1c440638fdd25361ddc0ab8e4301122fb428190f5220211ac8fa83db220a029487d40c78352004c81681570326004459f80890396091487a832b054502f60339233042502e602c90ff0692004c816804d02ae0dbc3bc817d009204ba053c40d1d09029602c90ff0692004c8168483009a0dcc1b7853b080e09848684015a206016487f8013205a000405290fb009a120c1a480151ea20f0405e86cf0eea0dbc20680a6802b004c81680a521f6120c881805921fe055c8838ab11fba103400a8e84814b02e422280b9014a0ed437040a581de004c816803f220606f400080b910ee43cc10986cf0db602947ee81930146279412290f5050a4772052c001014902e688180010022029e7ee80a581321c1a008c013205a064c008409189a613e202cc0911fba029402880a700b243ec21183d1251d016602c818b014e0d5c84980b9220606c4009902d021a02447ee81571c661bc437e8185097e0ff420f91010d6642b202cc0a701223f7405280510172440c8498013205a055c00080bb083e108c88090fb0772141424180c7097a190402c80c90b31031e009902d021a055c3d09259019238ca053c0b9014d029605c910301223f741f680a501da440205cc013205a424c08680911fba047c20f8423220243ec05c8f5101e6032437940b9823e02447ee842321f6107c8808407002640b405c90fd16b61ddc3ca816a8173047c0488fdd017202dc009902d084643ec241804d083e44041dc8407212604340ab80c721a204c471989a90df20f5c3bd91050a760dd2098c013205a03260c690ac818f047c0488fdd017202dc20f910100024a946c180c88173004c0488fdd023e108c87d8001205a424c0868407083e440409880c7017104c6009902d090601341dc815700a2016c7a890d1165e1b3c3ba925906ea2a64098411f802640b409b90fb212602447ee811f004601441fe8f51097e0f0442390ac823f04dc87d80911fba000405d80c7831642b4009902d212604340ab8e330dea06943599101023e06ec063413781223f7400980010842066c91b410f821a06349d98996814b3d4407980a481db107c0764091a12642b40489103002640b40c98011021a069406381bb023e1bd443c810f21f61c4c8de92771031047e38a813681230fb408f8013205a064c008848b0121047e7a880e7014b43fc009902d1ea200fc0ab80a522020f1c282844700f61b5c3b38459080e03b62458dc721f902967a88001014a11a4009902d007e055c203841f08323f7487d83c105f2064c85640a5802640b47a88157014a116c20c90fb0782120c0bc894c814b004c8168f51091643f48fd84bf21262bec8564011802640b40088015821a424a008c0152202004c816804502ae04e41a88011014a3d4417c880b080e091408f80ed00c608341c1854f07d1047e009902d008a055c8808139002202947a882f9080e371a076c245013e000408f9335174d029600a800117ce02942038015287e04e2052d10121fa03b4009902d008a0294371876702d71d348564011875e004487e4139802a44040768013205a01140ab800121fe102c05286dd0dea04bc09c8f5102d60e94264416b802640b4022910121fe102c07680a50dc61d9c221849b08b104e61e382f8802b440487d83b9220243ec0ab8013205a2b8436e86f501da120c71980150dd9047e7a890d102ae2aac87a410f802640b40c6810d02ae043c7198f51023e43ea09bc0011586004c8168709132e04dc87a8883050a28ea09bc013205a04340d28709030a12fc0ab80f5039a140c28384fb2205047e1a8805707b637aa087c013205a069443d910101de15d487d8b6b237a43f425f83b5108d031e0d28013205a043482d80c71ea203bc46f85750e1243ec0c284bf2379031e82d84930123347487e408981ea1cfa02cc00100b22f9c02c834f23d244047a880f3002640b401f8157074a0f3c03d91050da61c5c04480250002173c87a823b220d02262818515010f004c81681570376416c8569093031a223a02cc0131e4242b487d8013205a120c4b58013205a01260c690928027016408f905b022a004c88081391ea2022406340138026047c82d8115010e43ec02c81391ea20f040874013812243f400991e900b23572009c00100b2004c22d83bd1fba1b4c38b850302ae012208fc11f012243f471c8e3b0af2441a08fc08721f6000408f83a50782119208fc14300b2424c08f83bb1ea103260649104823f42b404390fb00b2004c281815700ee02f40bb86d30e2e2f943958fdc821f01640ab8c27018f225c7ee40bd8086084a048c05901223f7424983f920b50246063808721f6016409c810f1ea1021e02c808721fa018409f8115018d021e1a78087023e3d42043c08716d64402043c0871fba02260ab83c7184e1b4c38b80130a0601260249092810f01640ab8c33220202247a880f3078e060c043408980c200041e8808a810f0164619910100020ef4009850301e60f1c0f6407982ae0e941e88f5101e6024202cc01300f2055c0cb90fb00b244048569093034a)))) (q (q (ReplayFast.packedGroup 6 0x2a0c1998a7a824f049400b86ab23aa0c9c6d881270b460c4432c818106223d5424e8b928623330c24e8c7e824f0c9c6d88a870cb2049400b8327024e06062468bac824f049400b86ab23aa162c3288327030220d44b981271216294401489da8303049400b8327091a2f2a093c61d28d1049609283271679049628586ab064e36c45b18125024e0a646d8832716c61aac8ea858b1f323f2417b8297118905e635586510c060c9c8ea93e50a2a2e641ef80a51a121352093c4e509da145c26b8b48824b128449340a5a3ce0d0a00bc6ab067e049c09080a5031604940c083110d56194430381790686040400b8faf05e906066d886ab030205d2052c0a5024e25aa052c127024220d40528a5b094e24c2093c509025204b409381211b6224fc05289788a13049c6d889fa824f14242a088350d5604848ea8961024e01d40bc82e509ba3f244be91e7090631622a0c509025a04a441a86ab23aa162c03a82e509ae3e647e4896d05ee0a5c27688c48a131424285c49b13e11426090812d02520ca405280748653126c4b7421b94b61ef42848baa814b1aac32886071b62086c128834302ea029414281010372007c6a282a717ba4cfc19445098b46128c5c840a58d56029419f450790de0d0227dd2dd143913e62ca8a8489ab155c2d444c78a8215ea25ac2871fad125625a82ee88fb274414d8a2888ef199c62d87531b9911966978a1c88b32cec642444da3f23bd2225c63b1201110e32d87b28863187416886eb0cce0a5c0fa875f15da09aa213c125024e04a44b041b5836a01d64988075093e24f203ac42700ea24dc4978431129224ea218c075126e18642c593bd127e19643d9880d12624abc3e287fb088610c420444478cb211163d9880d2889110e32c892700ea24dc31d8939125214843f7858d284e12549f94427884e0742218c58b1751108e26f872480eb074403a893f0966108a213c40911fe108e04b849d126101d620486590d5224c430d849d012e1ecc482880d1272509c27284ed00ea24ca210c65d1c8d107e24e8096881324d424d893086b717f41ad41ed8d5207b217cc03d05f102260d4808887f30b547fd43ef9e3232c21ded3cf1fc50ba635682e887773cfc58a43ad8a562ca20d6c1ad185d0dd60298c8886e705c49b9435b8c16164217fc3a5084d0ba606a8f1e82ff04b4238817f08ee23a417442e58d520a6632a8c010a2e2f241ef8e5f1dda007c3e9426185aa20d204bc5b905ca285c4f4861d04c229142f286a909be025c52386610c72218c39289cf053223d4500885b144d025e04b8299853224b204bc2e5142e09845228a01060a26ec5a184df033a025c7da88d717924b2c5b842e584c2291433285b909be235c04b89ba84370b5410d4299894228f213ec663000a2bd2133c1b30b7a2b545cc4261940227a415889670bca2dba049c6690125096630e87e10be648441b194f3058d08ee1bb88d884732224723840918c9086e355833e841b0fcc0bf92dd0e9e1d243e387a5098e17bc2d94205853628e20f6c6a30d5607120e6cd3f03973ba41d68ed88363039c9858d64832f24943158922830f12345e341858fea249a0c1c65d0f6505f626e88fc82d70a24917826a82af1aa431c875d1526145a0a5c02f003a4e3c102413993120b1a09bc12d0be504c6330869d18fa1852097c12f244e0e7a097c39f238a0d6c2ab411f8a5a155a086c313068103de0c883b918b103ce601916081db278c4e481fb141502d613882ad016a08dc01c40d989c216fc06c40c9a5ce066a063c61b0c3a2be204bc19d0a3603fc04b40bd8c423e3a05cc23506220bca053cb590c4d02967d68174810f1f6c9f340798536279a02cc41d054a37e41038c4305b24372024c5ed05fd006e78a82c2802b1a9c9ea4013a22a15748c1401180a605c409e400b81ae0a1c6f94001a15a021c87d800125f6012487e40018016006c880850901ee016487f844b002640b41d2800121f601341a4840908b21e543bb8b568003012487e83a5003600447ee800b220214240d58013205a00041e88f51002a01e40c59236812f10c410d929c8037006c87d808780b243fc009902d0016424c086818d098221e49d78b668093122c005401ba332424c7a88013205a016487f800b09822bea00ac03f04264ae44d0400b80b243fc0058449088643f4880860900b243fc005844921fa441c00a8013205a006c7a8803f04261b3c3ba848306920dbc1f788472125006e881805921fe002c22490fd088644041ea92fb21f6006c0dd8c4f23d1006e009902d0906016487f815720b605d40859095014e3f7200ac3a525f643ec1df80148017002c3369107001619ac7a8801b233243ea00dd10700160e941d483bf21fa005679191048017441c00a90f90352440c02c90ff012e004c816800100163d4401f80ef042602f436786d304f209f436d871721ea006c06380871fba142c8498259220206342ba8aa321f5002e883801521f2440c02c90ff002640b40008e391c760294005804904f209f487a801b0e5e06ec868909302ea04340c680b909aa052c88290fb0a760d2443c83730ef61be205cc013205a440c8838001002a43e4052800b009209f400d9093031a04340dd905b03524404359849321f6370487e400b80b243fc009902d001601b487e80c92202370487d84830812) (q (ReplayFast.packedGroup 6 0x1d245a88707053e0d02383cde312ed1bfe3ee80a689431074250893c880b107437e8863093a1be215cc63901f310744fc40a7883a1bf42af806f0c7233644ad863d150a1a9456786230bee03e457f8b5d169a27dc58b80a706fe2a7c20284dd0b7e246c15c44059c96212459940f9883a2a1437a806f19b203e459b8bce81f3107454286f500de336407c82b1111903e62c6806f083a33645078bbd171a0dfc37f8c1b080a3e1c5568ba306c61e5c3eb80f88dfb18e44fc855f00de18e466c863d150a2b3c37e8a0f177a1bfc7d48ba28dff494c3cc46fd856218e431e8a850abe01bc4ad8acf11b62a222fac3930be91be631c83428deb14842938cee85730ae458244a5894a32aa213cc57012d004e009918c8813109c20446f18cc23e7a19acfb51a163122128c33504a10c5e7e08df485d3210423241dd862e0c540ee94d905d235f2376ca41054213d442142bf8cc20afa371ca3f0d351b865f98f8a859341dc5d2401b8ea6006a044c1a904f2022438b82c88dbf19844db46b38a9e3e4a358c30d1612155a1b2caaf06c91aae3108db68cdb214493243f190a20fc2335c851176d190642886b085932144164463590a24a6a00cc851003118ce34b80ca8c572fc450e4205840a2782313c9f119462872304c0170b4d17b66238c21185517963d384c2812716f40498ada8bc3168c1bd8e7b0c06194a2d6c67d0b59175e27a85148b730adc24e8a588b5b296415b8597121229aa2c8c0170dbd0ade20e8a6f14da27bc04b86a3277a12cc225858b14b2299c5038a6905620adc4ea8591188a22145258fb712d9164632d8a6a8aeb092412690d6882b105409d435786ae0d7c2c44457874a22b211ec3af012d04a61d48096824b129c6ef4053802e01d422b812505421bfc2c8823d24ce014c9668129204e40cc29d8868825304a41a1c41d14c5049622b83431f4604943538103160615d222bc0751a7243042d680d101aa0a8422b834304da1a9c37791608b5b499c0298165206d164615086ff047a447a2bacfcf225d15ce145809b1abd15a631e8b850ad115be6488ad10b5915a6353863d1975157e31c8a7688cb11944f8455d976a27e22acd15d0aba453a2a9c0e1062604340cd819d173e4d0417945418c36199a284d3db255e4f6436488e489f7186433342bf91460afc42544d580de100225bc4fb13e1061e0c389f0895f26b460f81c7192912ae63c826a894f4ccc1384499807222ac64b445794823e8a214d1eb0566288a1bacd891b1619ea1accb7723c10c960f08d8c85ab0f5c79a42d386160bc20a2c61f0cc218e41ac40c9867a04ea00bc01705aa01d4667801705aa01d4064842702762b1425584a1012e051450289ed120a4e1c31b82b114be1d24908875505a6485c17b8325250a2992192ca0500ea0514037945114b211cc3cf863709ca308c24c8d750abe1fba064c01705aa01d435584ab0942025c667814511fe137c62f89050192139452f8457289a0dd41d184290912067452491df136a29841928a5888af005c16a84df019247fc69c815a885341440b48f3287f318cc31b8a0c867b34e40ce433b896e025a193c169169d086e3f2839d128505e65c28cba824f536440e41259a7238241384017802e36c44fd86ab23aa086c2d18017024e249c4f9812502f2509c40886c9002e1aac8ea858b18e2174c227829707f20b6e4f88267893627b20bcc01709ca13ac0bc89f08437025c00b849d13d9049e00b84a113d902969e892f6805340a41dc902a802f049400b802906c6086c16d833b09ca049c01486ab23aa02942d184eb09da29c419e8a66814b1aac8ea832700520e7405281510436049c09280170b164e1c3a787490d92465c99d82f704ce113c4a7809684cf099c2eb433b824a049ca13880d0e96086c00b938684371aac8ea821b0b460cec505433d89ae36b219dc6ab024a049c8ea802906c6162c76f87b50f6e465c3eb933b0ba60bdc133c2970679086e00b812500520294193839d0436280441a813b2069086e3558127024a475410d8a00814b00a435591d5014a099c19d421b893a086a19dc0290676049c1b181250cb2306c505433b80521aac8ea80a50d564754214802904cf153c35591d50b4619443018251278e099c19d44298052115c1b18125002e381416dcedf28161efa093c0291b620b6c22b812685b7049435591d505b6168c6d8842900520d8c2538835024f049c53c44a780ea25e4540938927163b7a16dc2db1b62129c16d84a3093a296a253cc750936319a16dc0291b620b6c22bc6ab23aa05e40528bc8885336c450940299b6200a4509861d0d5647542c586510c46196440487b3112500a601480171b62123432c812789362992014c125002e1aac8ea858b0ca236c409385a300523d5453c402985623d545328a8108de148413d82b714ae00a44f0433398160f041da910a830306048b983b51ef106061d483c11f01049e35586510c06181c30291d50c3e474400b86ab0ca2180c19381270302342c08081b301163b14029903883031aac1a14127812e0e842144125864e049c53983330d56475419381250b46126c6304125824e049430e83271b6229cc5438a0d16ea1aac8ea86510c460c9c0938a731b622a1c2758a0d0b16181c1958a1f15062ad40c092d90f950cce19384ae8623115c04b4181950e) (ReplayFast.packedGroup 6 0x94497b81151b8a37840b08d3d030a24f2128c00b1d4218846298e5704ee03c4128832b1e0e0a72128c00b1d4205b46e2862118a6395c078815502b23b242478f051bba3c2a085c1cd0286014c00583d3199a34fc75080f102161bcc1938e028217042c1418dc482870734128814307cd087e746820682d717ec2fb948b072216120a1c0530c42187c2d3816b05ba014c10f814302e5087e31093d1040e4ddc00586770bf617dc337861f0cea314c9168ffd0b12129c0f1889f01fe11a428b886f1b4105ae30f862100a6169c2ad8207048a4f449bb800b0cee17ec2fb866f0cea05ac0528c53245a3ff410f81550b1236a425381e3113e36bc6d18b2b01fe11a428b832d10de36d20b5c61f0c42014c2d3855b040e0914005866f0cea0a9c6c382d905ba0cac0aa8341165605ac6c042a78c3e188402993d1001619bc15382e1067e382c1a0433f8c3e36e42418167083a2562153c05302e60a0e31093d1001619bc30f82d91f5a0d02128c6211a5a4f442498d0709161f4c69d421f8c4205b405241cd812e35640e68621162a47a20dcc0630016188433a8207162a48641c4842d094d014e0fa800b0c42187c58a8e7f1a3e014c75985af0b4e0f4c1d2855b1d5a06e40008ba108923abc53b845b07fd06e65e28eb480a7187c31092cd19fa014a0b1ca7f14c60db452a40538c3e048c007d49f1421002e0dc800b0c42187c2d7800b001e0a0c6048d3e801f0a0c00585fb0bee003c1288cd71a7e008c8e7400f801e0a0c029800b0c4217dc30f83a10b563ba469f8fb51a16058c10f846b25fe4dbc37691ca801f0a0c00580970c42187c15385ab001e34fc080882101163b64011839f07523ba2153c251054d0cf620e8c42854f0a0c00586210c3e522c1538e011a7d0a9e0808c6285070a9c00582831ab20b3e04b8b6b059d0a0e00582a71a1e19dc33a833d050617aa19ec251001601dc04b86210702250a17cc5af1dfd0a9e0058d590016025c15383b51dd10a9e00583cb012d072e03b82a703950b3e1e583c11db10ade02180411c3107360e682a7854e206c69642a787560edc6934283839210da128c00b1ab106e6005817f8c42187c7004163812e19dc31086751dfe34fc1d38ed9070231cc3f480571f8d002e0058053803a026c017809926f24d62005c00b02fe4ed4144821102c6014c33b861f03720f7c2948a76837317dc2ff866f0c3e094434d82ef083a27e45088a8d14460ac418282ce82ff002c0bf81630cee18842fd85f70c3e21c468b85290b9230b20cbccdf193505fe0b1800b0cee18842fd85f70c3e0a0c1438c2d056d058e0b182830c3e188433a80590d8a1c820b1c1630df20aaa0b1c2870bee17ec97f80530016188430f85a70b120f5c16c93c680a719dc0b1833d0c3e0b74029807482c704ec33b866f0c3e19d40b182dd06e9058e310861f032d014e68f8df10cee19bc33a856302c60dd408a8414801710740bf82f925fe187c49e82a70cde002c2058053067e06e42b1440b8c3e0b7217cc17f054e0be4071829f0d290be60bf800b054f187c33b866f020a12e20c7c2dd1c2505fe0c7840b02fd0a162c28c4082ff0a1420e818f074a17ec2fb866f02fe16b47748245053e2904153855b0b0a522c5d982890b9200dc0eb8e75147e1a7427b8ec91096378477b8d4d0e6e30a215bc52910e105fe0c7861f0c423104a4585f70bf61614142841d00160a7c9668a63074a17fc3378a410b924b8c1448d330cfa215c3768a3f095a1a7427b8021056e288c0bf82f918d621540b8934d17d1102e080810507d10c9e0c68de0831f107437e832b02aa19dc31085fb0bee17fc337861f0cea063c005829f01c60a9c43881a30a52095468b851707aa17240dd8ae902e616040908c530e4224840c58327259a4db4511432787aa0e947018ccd1a7e38ac027832685f3187c4bb42a78c4217dc337861f23e231043718568801718842fd85f70c3e4dbc15385ad001631020c7c3a50c42187c06a8101020a03f415086d11886388c6888de51aa6063c6e386f50816387a0c7cd53080e0be40c78dca8dfb0a1437cccb710e11bd630f8a54850b4bfc31085fb0bee19bc30f80e3050a0a1c005869b188215a2368c62126ee290410345638ac636ca34ac5f70bfe19bc30f828505020a1c177869b11de3b2a2d6c6210c3e1b422b4c5c51e15158e68f815d1be1157e30f8c408a7f310c6bf44bb89be12ea089c3010562044c161427f888627da0dbc62d250a20247c38e47190a1f0c3eb81b70ac6174c13f866a89771994a2342398a4608e2250c61d088d10e61148e98880b03ac126829c8573298415c8319883a2a2215cc829083a51e4351861f0c320ae43a7875324221eec33384390cba17a432f836d0b5a14fc7dc8a210f62294a15cc9f7057204b44ba42b993ee4e1c507422193e239b450e40a78c72107437e863d0b4e1be431c84a1080a157c31e80a7063218e420e86fd05722a1437a806f19b2256c37c860704aa088423087071a8e220c66e42218976157c053840504aa18f431c841d05721be435288370a2a2cb434a83a312fa08842b48d5d02de28444bb88c3025a3fda25dc55f014e101412a863d063218e420e86fd05722a1437a806f19b2256c37c86a50dfe1c1c1f0883706c625dc25d8a108e0f20f454286a508c2219c51f8a110fde))) (q (ReplayFast.packedGroup 6 0x2a8c23480e3031609142818d0d0a2e21cc0de8d228373059c0b283cd1a5a014c688800b1a320e9403986210c3e34040bf818b0dee1b7494b8143185105fe688800b1a323404126867504e218841fb861f112a10745c18d0482cf05941e68d2d00a634440058d1900f60e94203842d1a022d1436e929718523ecc6a0416582fe01ca075cd110a76349a052c16100e501ee039858b0c4217ec2fb861f050901ce0b280eb00e6014c05281b9039a0f640ac81db074a084c366877d24e608bc1d2800b00f63a2c71a8e87068e059a03dc3a519aa01ec614848b1c92394c04e82511cb1076e02980eb00e6059405281b9039a0f640ac81db03d21c2a0edc1db0d9a0e94109c21300162d4c6f641db801619d4135828f07b20e943be822f03b6399c2458c291ce239ac0de809d10ce18cc73c422f874a386c614848b1c3e389c04e82511c59076e033800b03b608bc7458e87068e190424981091f5a36ba117c3a50c42187c0788275048e01f436a8747053a0cac02c41cd874a002c7508e2b07ce3ba4078804100fa1b343be8c2917a23bda0dcc0a502ca03ac1d2805300160f4c1e68ea11c560564078807d0d9a49cc66a8e57115e3c2a052c16501d60e940398053001619dc33786750ab602941e983cd199a3a840ac80f100fa1b3c36987750e2e2f641d18ef700460d140dc837909060dbc203840d1ade03fc0cd80ba837319dc2fe8d5d0316380c6f084d30d86069478289a1037a3b0a0c7ce2b0016188430f867502d709c419e40a581d605ac1f3855b00e619dc438845b045e2b240528e371ce636ea0b5c55b02d5059630f86211a7e385c0758d3f07a634b40298d110016346403986210bf617dc30f81651a2630b41498781074a30a424588711a6234ec23081bd158505960298d110016188430f86750512042e135833c81d7014c310861f0b5e34fc71582cf037101ee0058e8b19aa3912039c10b0ab6014c30f816501d60e940398d111c56386c1ec81590916389c03d86cd0efa30a470f84931b4a29dc22d8c5080f7002c70680f10c3e01ec0aa818e80e701cc0758d3f07b2349c08581651a5a002c68c83a50ab6113c31085fb0bee19bc0e585891a2633543968783091630a469d8d3109261244438809d1a0e116c23081bb06823434662920911da17b20e5c56d1a8101ce07583a502ca002c310866f0c3e01040398e8b1d7a03c403e86d50e8e0d040e58df680e703ac0e683d900e63b220e6c0410216059407583a50ab6002c1f381cd1d0e03c403e86cd24e63354720856d1db907361a381cd03a701041d2855b0016074c366877d24e6059c71a856d1d49074e1d2800b042637b20e6c34700820e942ad844f0bee19bc30f80f100fa1b343be9273091630a4249849110e211849048167039a15b434d81d19eb22a320e6c00b0bf617dc33785891c7a39247298da9013a06ec66283411bce0cb451c416783b24272075c16500a6025c0b3809700a6002c31081b91a32348c696827900da0ea46938381083210b42038d311a02112402380eb049a1c8c0d48d0c8373025c00586210c3e19d41e083b51d9e3a2c1c0842d080e09c46b1824d0e66055417f41679a220ed470d416580a60594310861f07a616ba0b2cd3f059e0f3466688711c5601040058ea101e20e9403e86d50e8e1b4c3d187170cee19bc33a850308b605941bc848302ce107425e4165824201040058ea11d9219bc1a081651c0506165b98b4481cf002c07880e71ab5042e005816b1d4234fc0298e2b01e23b2408581590c4219bc30f8e03068206140dc86d50e8e072e3a0824500b106e603e83a5074106160058ea101e2072c03e86d50e8e3c2c9df92231ce905ae310861f0b4d05960b480f10c42187c13c81a9065a47940e98a2b080a062c28184b102ca2704257847f0a7209ea0b2ceb91ac247943a0818b048a4f120acc2b71a4e013c688410b8c42187c8e2810b07b21692085c0531c563b2477480739a7e01040058ea104f219dc310866f0cea380c0d4810b08923bdc4488351083235bc7ef807306f1042e69f800b1d4203c41da83f080a706e402940a590b23c2a029c0530506042c09081730149042e08586210c3e31040528155021600942c581cd00a6002c2fd85f702ca0e640b58581030a05b40e88d191b5e37b471a80ef02b23a0c128848f1d3907460528053039a042c0b2839902d606140b685fb0bee162c2c0802503a2341c1468251091e34ea146cd0d1a26341c005866f0c3e348c1a088ed059628ac24f8b8c84a319dc3378293037a331c31941d1814a014c0e683a5021605941cc816b030a05b42fd85f70b1616042ad8155004a07d431080f110061b3436a92730e8e3b8c0e8886b01e2002c33a826d1c6236ac07f81591cc221bc2478e7083a30914012800b0cee19bc30f8675045209d48bf826d053a33dc6f380ff065a38f4437851708a204aa0c2c5fb0bee162c2c0855b02aa002c6828d871b1e360490586cd0d9e49cc36d917f1b0a0a340058d87048a096c00187332402101c1ff8d9282d718842be8c531b3d05962c5816a82c318842af41438ab63102052c14302c2029468281651a19029631080a482c31884052814302d2059c6bd41438c3e0742085c1cd074a014c0fa800b0cee19bc30f867502860f4c6668d3f1d42010c085837916a61b3436a924b0e8e) (q (ReplayFast.packedGroup 6 0x4f444540af80ba19d400586210216081c74681d704da187c039855b00ce014c69a8d130b9e334c69f8d410e5a16bc2b58783074a0562052c3a51cae156c0528e41165e1b343be87011c8a15ac72c40a58c42265444888a91c8a392405b84ef027e1e0c6c086d71571017602e932300a6078c90c806300be00ec3108207048a01cc033861f014a02bc69a8d011a4e173c8f0840f1a7e35041b8856b1a5902be33a86770882188430f80af1ad23b446cb8763074a06c4066c41d0ab902be2ad85cf015e3b647208edd132615ac76740af8ab6044436686cf0efa1b6c38091e11ade35c42b58d62814b002c74b8d191ab63a1c2e8811080bb01cc2ad806700a6002c31085fb0bee187c33a810b1d2e34647068e35008207640738585014a3a8412282711c024e8c634871f07321b342ca853b24e6298c743821700ba03341c48407093602ba073c00b021638340338e3503b234640298e1119f63a5c30f80730ab618842c585af01ce0e9412291d904321c7c36686cf0efa49cc38d8217268a336c77382b10ad6298c74587010d7618dc237834d19d1042e30f806700e6156c029800b0c4219d408581431a6a344c2e78cd51a7e350439685af01ce15ac3c183a504e205666968c290e0222c20a1c0730c3e019c085855b00a6002c31086751c22050c72685cf1cae39642d780e70ad60e941388e4523b21b343be84ef0e0239244488e40828701cc30f810b0082156c029862119aa49cc3668b53074a4e8c0ac85af1dfe063c08881c91db1042e2ad806700a634447038e231326173c70d8e2b0ad638b2073c0730ab6188430f85af074a039c2c5806700a6002c0858d191c1a38d470882190c86310a085c55b01d634447038e2d132615ac70d40eb8c42187c19e40e780ce014c0058d351c9a039c74b40a580e6156c03380530016188430f8143274602942e78d351c9a039e7118e11043a3352052c61f0c42002c7068c430b2a039a039c06700a6188430f85a7188234fc72b8f0b2446187c3108c410b4e002c7088e7500e6077c05281f5083a2a1453f8dff0f7e1d4c30f89f900163a84426832b1a5e1cc2052c00b0c42187c33a810b1c55019e00586210c3e19d410880670b4e31041138073014a38ac1358c4313b6163c4ec40a58016188433a81e1043d01ce3108245040e002c7508e2b048e39d2033c067014a01cc075415980a6188430f83a50b5e3942075c0eb0ada050e20e85ac81d7187c31082071c5a310c24f8dbd13d9029603385710afa3c2a039c06700e6072c69f407380ce01cc774856d1dd501ce03980670ab6014c0058675028615b477f8e51012e0f9405282711c5622440208b5301d63bda0a1c0730ab6014c31085fb0bee187c2bf85af074a050c7808edd00861c043c186d716a5050e0058675014a09c444881431c463bc40208fc316a5050e7168ef900822d4c075c6b909dd01ce005805300ce3a842b88e8b1d2e03ac6ad80731c1a014c0058e971a323a2c1d8809707c62244748834b03a503ae0058ea11d2e01cc70686210c3e19d404f816a80e7002c310861f014a1b9419282071d0e00ec6ad824506b1019e00580671a32014c74b83c9012e162c752857d07d1019e2c5855b00a6019c2e78f010afa3b841db809707ca01cc052c0630dc901ce0058e110c42187c33a8e23008248a477888911ad209c41268e8f1885019e02985cf1a69014e029807300ce029407580e6814b01cc0338053001602947068e8701df14ec073c6210c3e21a2052c07302ca019c0298159074a188430f80f100fa1b3493980a51882156c53b845b083a29fc5318a5506da386466a8e40814b05941d2805300ce0564078807300fa1b543d780a50ab62eec7168edd0a76048c2cd40898b1a13e203dc48326d9019e0b283cd0016059c0bf8067034603bc6f6406780a6039c039858b02ca0f3465f80ff0c4206141fb817f02ce01ec0b083a5004a019c0208b5302861b4c38b808903733c842344089831603fc48781551bee22945af8ebd1a9e3b92033c0f1031603fc03383cd02c20e940128e1b0892050c01f8d7f121e05546f2880301121b4c70a87171a9e2d7c71340e7830a05fc0b3805300e605941e680e7034606e470d8d53007a050a0dcc675001609c431083f7074a187c0208b530d9e1b6c0a18d63049a1bdc0c58895083a2e0c6c841438c42187c0a18c148347014c039800b0c42187c7458e0d0082050c914418582fe059c029807302ca0f3403d8161074a00942c5800b0c42187c203845b085a117407381a3030a3a2c70680412452065e2c68196830b039c0c28e1b1aa6112401e83f1182a09e42ad848b1c5a38547398e26830b01045a986cf0db62d146b18c150ab6171c6b8417f82ce05941d28053001605fc2038419085a387c74881851acd05fe0b3805300e605941e6807b02c20e94012858b001605fc07f8cbf1122062c70f8e9100822d4c369871708d2038c28181a3134237ea0bfc16700a605941d2817f00a6107433a800b04e2188430f81b91886354a0dcc41d0c3e02820bfc0e70016062c0bf8e1f1d22359c8ec93110ded05fe33b862106a23f7c0d0416780a601cc0b283cd00f6058433b862102ce34c41a8889108323f7c0d0817e82c3162c2fd85f7052215fc0b0416782ce01cc0058d1902ca0f34012858b0cee19bc0dc80ff197e) (ReplayFast.packedGroup 6 0x40415080d50d5236c49de8899184a33b4137804b0896045c1d18282822f36c401a8d5d01e9012e06783a125f6012a067c0970d5230945c79205193a054c788817302b620e2035c01f096a005c155401f803e0a3431c826900d636ec054c06f09ea033a035c01f051a1aa47ec93bd0d5202a422781170876162c59d806f00d5045e0548461277a005c06b801f051a1aa42d485bd02fa203a054c107003f36c400b801f0cf209ac57981a50bae06a400b8db115e6007c0d285d70cf2137413584df12fa063406b80a9022e05140ef81530066046c33f41df95e6007c33c84dd09be09ac4be818d002e36c40d280a9022e01920a2cdb1002e051403241179b62175c9de897d0c72198444b8d5d022e0e8c0ef41459b62175c9de86390cc231f40a281df8506025c0c7821e8353038c43b8944834b137c26e897d0c7203fc20d850f274e4df47498064831b1aa4482843b070233c4025c905012e4ef431c8661171e15ac2b38571242a0d6c1e1813a803f1aa400f806f0cc2108c0258181889e4ef42c58b3b00d7108402e404b8d5220dc00fcaf30c7236ec27a806b01ae1aa460e804b012e1aa447f892109ea36c400b897d0176007c07ac15300c901ae07180ff1801012e354804b18661472025c59115e618e41d28dbb0cc208649de80170ff201bc7da815509ea36c4122805d0a062e3c1998b5501fe033c071804b024205b4226806b278211347a18f7103522dfc149818080d719741e083b5224a43a484f90711bde1234263404b84e60554281817302a60424226804b07820ed4863903b21d2427c0c68acc8097012c7a18f291e7a3dc4241818d12d5012e03583a91eb63dcc7a08f271e9a3cec0ef834b089203d402581a50cd906a60d48744851b19e413842859aba47a2141c5a3002e0f8c1fb8153112a019213cc06f00b9002e00582be84db002c36f425180161bc2127c00b095508be0058fda8263002c098422780161fca10fc00b071d087600588e68433002c292421780161b2a109c00b0aa90846005876e83df002c7c841e78016254a0edc00b1701074e00588fc839b002c40b41cb801615920e4c00b156506e600585328363002c61841a38016244a0cbc00b1875064e005885c831f002c8dd418580161f520bfc00b123105f6005891a82d7002c9124167801607ba0b2c00b085d0586005857882b3002c8fb414f8016079a0a1c00b239104f6005867a8277002c30a411188a21234076410b838a189a077c4d900b9039e00b82d681b3164c04b40c986120c1c33540af8c623fa418288d0814b18b4404407d88a6025a02eca0700ba16e425089ee80e70dac04b405d80ba28b2033c00b02f9017600b841d14d900fe41d874880770364059400b8cee19bc02e803f00ce002c01d86210c3e0f7c1ea948b18823ba42498dc4807f019c01d86770cde00fc1ef805d8a3a21c201fc03b029e002c033803b0c4217ec2fb861f02de3acc4388c4124f600fa005c05d007619d403e8621040e015490c800b094e1b9c0398067014a0f5c4328860814b0294039803b00ba19d403e8621040e015490c800b094e1b9c6e2848f1e09029601d807d0c42019c2fb80730cde19dc28b8095083a17ec30f858b015e0f542c28197150901ce01d805d0cea01f4310820700aa48640f18ce102e201cc033407d814a019c20e803b0c3e01f406483d707a233d476c40c9814a048420e861f019224941cb803b1a7247fa064c0a5083a0484033805d0076002c33b86210cde187c33a816f010a22ec621887104e2147422d81b912f901f607380a500ce107402e803b00fa0f6c06480eb82de053a064c8bb01923b3c2498db880fb039c2c5806707c200ec33b866f00f9039e0528067083a00ec1ea83d101ce002c0648e0d0b9e388a073c00b1d0e173c76840c98c42187c241853b19790296033803b014a0f7c057c03f10e1029601d8677014a032433a800b015e09c420e86210c3e14fa057c0a51a7200ea052c41d00ba00ec33b86210cde187c33a81711afe0de453f853b1b1e01f660c887080cf00ec005867500fa2c34033407d9a4200ea033c03b1f6a00ec02e806702e2025c20e86770c3e068403e80a501d637946a98193180d02960058d7f1b0e0934001407d812e187c24e8ad280cf107402e803b001619dc310861f0cea0c3484a8ac104e22494033853e80e700ec042805d02de002c337861f0cae0bac2834067807605c409d405d90e200fc01d86210bf617dc30f805d07be0f547598285007601741ef8eb307b63aac04a80ef1c250176310861f16c1014e1dc8096807f19dc337851c8077019c029800b0c42187c039855b00ba029468c8e5d1c6a38448bf92730d9a00ec1d293a30b5e3a8201dc00b0c42476403e92cf1c1a00ec01f815527a204f46c340a58c3e0174039855b00ce014c00586210cea042c10393d1048a3a3401081d7015e38440528e4d04ee334c95e92730e861b3414e832b01ce0e949d182f8814b002c70886750c42081c74681d7004209149e8855b0cee19bc2e78111014a0cac0a1807d259e00fc0aa813d1b020de46cf89930ad636420a1c6cd0daa49cc3a38cd3053a09d471840a58222025c30f85cf0cea002c31082071d1a075c010826d162a4f442ad80e70d9a49cc6698001049e0292088c6210c3e0e942d7885e81cf01f4967803f02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc38a929718be20d434284df0a5209541d286ad0182023c041809b017a18241e9855b1ee230a47b9840118a212fc79881ad1e7503061d286ad09be46645e88bdf079a3dfc7c28c290ab605e42e286e0815320d426f85290d5a02a4060919917be3d1a060c0831e8102a63568255074a055426f824503160cac040880b02fe02f40608fcb02ca099412f90a7216e02a485940c1831609141d281551016137c4ab8bdf07123f4458a826504be42ac85c90b5015309d4422409b848a43247bb880b1b863fcc020816521d9020e041816f07aa397c839849322e1023e5ff8edb0106397a03cca4116f901be30e87fa809716fc26e817e808b45248a284c1213100a60d18386803b1234502400b8c721aa400b8db1003a011401a835306aa002c8cc802909be143c44a813100c900a69de801d001616448cc80450cc218e40d18035146e054c0b983d9112a12ec2a58f9a8017011401a80291b62005c00e85d702a601bc4dd93bd0016017432e86a9184a2254060806507ba025c02593bd0b16005c562895f06fe2592025c191075e3152022c029003a002c3548045009626ec2eb8c250706030402b80ce8097011400e93bd0c72198402584f500f2054c7e2811b18e6151409d4079803a16448cc804502e62a447d48b1c809700748cc80451b62005c31c86a9274e055c28b831d09ba481458e80f4808b36c49de801d00520f642eb83dd137623fc1414029803a0d3c47c401d9b620074073401f83f601e200ec01d277a1aa400f844b00520f4c2eb89bb074600d401181531e1d00a600f93bd0b4600740378028806320ac4ff8a3113ce1fb451940298302013200fc01d003e4ef400b800b012e00a40189451242a139427a82a31e46113404785a91f7e170c022800b00de017402587eb13ba234c4e8408f80de0174018801700164ef401492150546025c79184730b161974354843b07f2171c06d804b138e27244ee89db0c3a0ac42fa403180524ef400586a9011e00c434b856b0a2e16a433c812e8063002c31c86610d524df41d091e9043213d421d803106362d940a1408f805236c48df8097003a005c005844d093a06ba025c01d089a007c6d880170c72012c07f81a51b7602a4047809b01d6091c1da90e881d70ed4892409b8782023e04d808f048e0ea47ae409b9e9a091c7ad404b889a012c04d8f4d049a3c6a04dc08f049a0ea478e408f87523d3a025c3c1076a43a41268ff0808b026c04c8b951d2a0ed41e085751fe100a600e85d71376013447c8035050a26fa00ec01f277a36c400586390cc21aa4281801d07ae025c7da806b0096055479183a11a1e485421d91e9039a008c1e18e5f1132309407b907900521ff483c814521be3f4c84890a70eca0114625404b85aa4ef200ecdb1277a012c1ef808f1cbe20fc08180971f6a05bc00e852f0332002c08e8a3708ce3ea483c800b002e025c227801f277a162c354846701c63ea42d48b2305ee257c197815b14560dac4d1404b9b62005c16b86a9184a300426f811700de00d41fe804b00162bf46d88171032d012e00580eb20f212cc025809681d7002c57e8db1277a007c08780970b4603ac0c6414592f605146a44117801633b428a84e51802137c3548c2515fa36c42eb801f00de017431c866102a6004408b8197135e047c83c818d07da08bc26182af0f5248441608960832f1aa4612801f277a162c00b800b00de017432e852f0322316432780970b462cec0cb41179b6230040088017277a175c0a984df00161aa46128afd003e162c037805d0cba0ff408b85a3167606340c88c590c9e065e41581970006120c1bf89d2832f103c1bf89d0831b41e40ad814521de124c82c415ba1d2124c82a4145a0f233044b4411798021aa46128db109be002c57e809700d614bc025410f821e43ac1d490ee821f0ebc1dc90e880d705c4488404b893a25aa00fd3bd001618e43308adf244e081c2a7801f021e01340cb8ea31801007e00f800b277a081c2598097002e0a942a7854d0d5210ec91386611a120e7c22688d70fe2232c5f0401f801601bc31c805b059a09b2005c6610d52007c00b8db100d6002c04c81a502c9002e00f8db100164f4408b937d242a06f4025815326be005c7fe8064801701ac08b937d0a1e4ef400f806f0c721aa42de854f02fa002c08b806b26fa143c35485bd02fa12cc90a80171cc6119a08bc06b003e4ef403786a9022e143c0a2843b096616f42a7817d0c72171c06b84670017002c21f4145803e4f4458a806f0c7219840a291e3042d051600f8db1022e13d49e881530096005c032411780d6012c00f8db1002e18e435493a70d32145c8df8679094e160c08b922d028a11847798064828b1aa428b806b277a36c431c93a7237e007c08b8b1527a2312433085a907863a8c0e541178d5210ec592406b80d6007c0878b1511f1043e354843b09660e82035c04b009a007c03193bd0a9e082c03786390cc20872026cb8f07c6025a025c01f1b624ef4122806f0c72198435480551a123094600851519da175c26f897d043a082c21d84b30a8e153c1d08097061a08c419a86ab02aa05bc06b80e500d60b8c5fb869709aa1dcc025804d075e0ee48639071213e3fc436c8b3e809b45ec1d4804d0906428c08790ca80d7035c00b85dd0805012e45f8968803f007c03580fd020a) (ReplayFast.packedGroup 6 0x8bc007832b000e0c642de818b0cca22840aa8f8d021a255c46a818f161e4e7c045858b01a20fcc8789187219a3e0c0d580411331043610c84630a56043418c418f831e1bec2a781f6833f0564117800517ba001c18c85bd1962236411d859f0402080c1b18333094a0fcc107918904f6067a107c20f1961003e0078159800e001407c861d06322f7408b81d1015f0fcc15f80af292d003e3398005000e0c645ee85bd045e003c100820302b2086411d859f066612941f9820f231209ee276815f88aa057a107c59f11b214ac7928dbf04de48bc1074159800a2f7418c85bd02b22364135c36304af12940cfc47307e610443c487a506c2130a0acc2010a56001418c8bdd08c62ecc359810d9822162c08f80d1007a043208fc15714b61a2c0c0410d87e60cd48ba400f845e0014003831917ba16f43328bb919624e7c1b182190b160344007829704d609c41a080b105da063a068c1ad03aa1a2c0b8400f8b1610443c687df0bb1001e2de800702b20b84053810d28cd001e16c800f0b7a0344003827081a316f40cf810d001e095c5ee833501a2084405880ab08d2038c18e889d023e0ddc10c836f22a9001e2de800f033e043412b86e9042203e418c8297000e49c432d82d11879001e0038237001e067c08680d10c220af4176856f1e5e1d8212bc21101ae2e7418d826b092a0a1c30386a0801f07d418c865b001e03e2068c5bd01a2036c7cb93df055504362de810d06c6139410880f90c3a0c645ee84a50cb60fcc98687cf14b5043612b86a7062a3374a6c8379148247c40868bb884af0c6413d83f317ba16f4108865b01f2095c04f828b0432104c3c5828485172364475822e84af09ec5ee83350b7a084416c8bd3269e471a0cfc0f906322f7433282e10e4a06dc17f86910d1a1a24a6c82f305e208a411a8613055e1844071830d01560fb46e3943f033e32840d98121045e07d41628527130906de17081b70182017404e860f06ba095a13dcbdd022d079e55f88690b6a149c11785b707da147c170830d0c260be41758aeb03ce095e2de84990d3e3b5c2ab41e78c260bd4178828b0c0a05043ff8d2904f2172455b835a836f0b84193410d8626043412b82f282ff05c416581de809705fc2d38c4105be012c0f385c51e1905fe4348c4105be08bc29081dd022e05fc13c834308e209ea0bfc17f048a1864117832b03a219640db42df83ba21a41178521188221a407b82df01f10de6053869a86eb0be41864371823604ea0eec371002e0dca061c0a703ba337418a829f01850dce06681a486e30484790436fa2ae130484d436b8c3211da1b3ca0d0b1a282a1b2c0d914190d8627684e702bd01fe1d2807e86b30e949674097876a025a1aac3c1012d0d4e1e2809686a30ecc04b434d877e025a1a5c3c7012d0d1e1c98096868b128c04b433f897e138a19ec4bf0a010cd625f8400866712fc1fe405d899e0172193c4d100b90c36269805c8613132c02e430787f60172182c4f300b90bfe27b805c85f311e402e42eb88f60172170c4db00b90b7626b805c85ab0774363409b8cc2026a049c66301250b3e0058360859b186423a42cb8c363e820e3c1c70a190afe293862d0cb21e641f984710f9a50bca4e41838cb2060c7d542b7830e09a44f842a78b6a4b6434142a3891a0752125d3d702e10926124824b1fc2091c7f2424b8aea092a14ec597012d0a4e31788088523281424d8a08850b2b3c3f3428387c2320c04b421b8436025a014c661005109d648a808e84e732cc07b4249a1ae3f5412490e083cf16fc0f3426f857a0bd2136ca5b145651ac0734269883a32d2007c41d001d098620e8428830f10740c3422f883a2a12050c41d0141087e20e8aa4843b10743b64219883a303210bc41d1aed082620e8df883f7107482b41df883a321a0eac41d1745073e20e8ac6839b107459941cb883a307a0d6c41d192906a620e88e0834b10744bb41a3883a26b20cbc41d1301063620e8b16830310745d8417f883a22020bcc41d15c505c620e8ca482c71074607415f883a33aa0adc41d17b5055e20e8cc8828b10745fc4143883a232209cc41d16d104c620e8aac825f10744d24125883a2672091c41d1445047620e89c4822f107452a410f883a2a7a07bc41d13bd03d620e898681d7107450840e9883a2642073c41d137102ce20e80b3116a29fa067cb1b01c5030e3538bf681831a0402e40bd8512088c5c29352815f13a452d40a99f6a342c09240a3a8ea34bc09c409b8cca0d92047cae7012d020e2888e2e80f3133402e403d86ce025a002c03d002e00140ea403d807a01e47a58c5e80f3137c0bf826526bd00f600b84df000a2b049af82dd09be073c104826502fd00161308079000a2f7401e84a902bd00f6002807917ba0e04356826102aa137c281824503160cac70085af21923b6c061817f0e2a1c4c95b86db010647fc7f980e90146011c01e90ed06e63dda041cedb1f6a05941328f7721da15ec89b400580f2025c26f80bd17ba4d7c05580b11f6a00141c1846723d22c8203cc4df18be023c13084df0a52118403c808302461a149668a23142202bc5464079a6c21ab426f8553061601e2041cc5f09be020c047cf4b0179020e041825504c210740b14083874a0554281818b065602a40618715256e4d2c0c581550a060cac05480c30e26)) (q (ReplayFast.packedGroup 6 0x18bc341406f8632196c08e85410ea6056c5a88138800f02ac003400580de0b8c00380ab000a0c6432d809d01f201ec05880b9283e05c205cc2e3000e02ac00286290632196c04e861d01720a6c4a381d50a1226f440440b98632196c00380ab03964abc40988090f8e26f40f340b182ae28ac4a38180814318c4404406f824603e403d892a80cf04343528066809709a425b4027801e1374352817d05aa16ec025400f90da003a00ac37323d5003e007887f06320054434811709e209e200ac6a5000a19842118015039a05649b640158cc21a942118279000a0c6400a822f159e03e429585bd0cbe1f9c593878b0aae32c41b1807d0821005613c83f3000a197c45987c727ce1f9c07a85df0f55003e00a887f000a0c64013806f039e4f9c9b6878b024209e41f9861d08e608740cc809f001d01be013827906320014115861d0cbe4f9c7f4894105ce199c39d87c70ed21d4c8d485b70352072c1fa82fb24ae263c0fc8d50804f09e418c81cd07e60014171821f159e4f6200ac87f0632005418c80f9000a08ac0ee827925ba1d3c3e391a9022d00560ee8279000a043c0e792dd07e61d3c3a4820d0f8e1e940cb85b309be17bc26184e50161003e0138fa5082500160028123022e005466e800f017e03e405080eb0182197413c887f269a11546b5400f862a3374353800f05aa47c41bc4015802a02e4003800f0ce20c6413c83f30cb603e4236861d00de46e423991b30f2e0bdc27288b30ec208ba05cc2a5002a0b647408e7d0cce1d4c07c80b901d5005614b8cdd04110016091831901f218740668cdd053e030c002822f0902181c21c8d46800b03e40028b4b19ba0a8418a81270cb618f44218015071633143e382ff05e608a48d481588187033418c80f90cb612340c080c30936061a066c319019e196c0028279056e03e430e86670ea6039c06680050b31039e07c849b270e0602067c0f9000a0c6432d80cf01ce0fcc08f40e7800a03e430e865b0fce1f1c19f8661111221a4392811f01ce1a3c9c191a881cf196c00282b701f2187407384e5014e1a8417b849b04d9039e32d88010f5a467415b8a2b038e039a067c00501f20c6432d80cf0b7a21a4278811f82b20a8a067c3190392033c08f80f8819f033c0ea419f9e8a08f47a1418f9d1a0784156417f89da33920bcc3ff0619043607c817903f604320bcca2b02ae12840c0410d800a186c3fd87970f66203407c80e9025a47ac086831882e312340ad415f86c617ca074c11d01d21284097415983be04b40d1410d8be20abc2f382b1054e056a07bc4e5064d038e1a58f6681a3240c04b8248819f03e416e865d00f6030656786670ea602e61b9938680f70d0c17080c101f202e45678679000e1974091936d00f6048441788dc8173137c170865d159e1fec3d280b90182033c4118318819f115452d40c189c2045a05cc0b90ce61394053869d05ee2b3c26f82e10cba19e400380c109ce30f450e843113e1030632e86670ea61fec3ad84e7187a08842328179048e46e205cc4df06c20b82059c005000e050405586790ce2322c28d929d106d001e332800703de29da003c46d01d6001410483430c3632e400381d08163146c26f819d253a1462055c671000a02ca04ec00501ed02261b6836a801f00140a04007800a08440a0400597ba0014007831d0636001c18c808905c2067404c8aa6811321a42788116801f001c43483190a460bcc1148619134d001600388690c32001400782f305e208a415783190a4616d43e6865d0c5211cc3e4400f801e137c0cd812105ee001423986290cba001c43486190632148c04482af0d8203e43a482c28113001c43483190a46001423986290cba0bd411480f90b6a2b2c3e685b102b5001600784df033a003c002885309be02c4055809d01120c140674089801e137c00288530162027405581bd01120dd4416409d8182017417c84988113003c0028853000e2f74434861907fe31740de831903f6371c7fc835f01c61e3c068828f0c0e05c42c480890471003e5ee800710d20c6405c82e103a218bc00782f7013a0c3430982f504522b2a04ec00f01720b840868705013a0c2a007c10d063202e417081d105e2184c186805d001e0fb42729497045d043605c82e10d5e05f40ac810d05e5056605c82e103a20344086c25f0339034617b831905c20bd430986070c220c3402e83ed1b8e04346ee949d051e162411740b997ba07440038869063202e427881ac81730c6400388690a4618649fd865908e618bc125880d0d7e1f8ca4485b4801f0b8405c830d00ba371c2e483ff006e14c4a1c8f12800f0344003800f06322f7407c85bd02fe047e1f9861d0cb6324c3fd92110f2e16cc8d485f104520b040fa82f3260e1ba2086c32305e50346003800f10a60c6433282e1036e1c9427286af060a146c0ce80ab01c608d413782f505e61264309860718ba0a3c18683ed06ae08bca4b81d0801f001c00781b7000a0b843828e9f05a60c2c0ce86130c220af415d82f30a36096c18688d50365003e0038005186a00145ee80070632003c31180d1021a0d8c2398257094a36fc0af83f305ee13b42f2921c821b2f74003800501a216f446c863e81a3180c18c8219021a30442c5825701a200f408f410d843209ac18c400f97ba067c1878bdd000a067c10c846302b2) (q (ReplayFast.packedGroup 6 0xb4070811d008f005c037879d0521010e13b922d03ae527c10a402d800a020403b80a90c724ef44e585a30b4200b4916804703ca089c026402d9c4a416485487f71c0a527c16689f4804703c402084571fcd006e00280f1052e0024011801b00c200b4019803711e622540aa89bb06b21b4c38b8043277a038432c811d00da07a402b844b0ce20ab4758811080af00140048023003601840168033112a23cc0aa89bb01e20d643698717006e010c9de806d01c2015c08e406d8316434c85788a516be4424065911080af038432c80bd1e2a47aa021c005002e0d8c14b858b0b4616841c480df1f7e06bc018829b0a7a276a016c0050012006c01685a1079e088c054910f00ae05b4249905e805b0014004801b00c2008c078829700ee02a402190d3005a010458386cd0da6492c38b805702aa05b49de83e920be42bc070834f034e047409180390212051c19b849b1661015e03a890f022a417c0ae90ae8087088c002800900c2020403b863b0d6e0fa406d834f0aee061401c401b80ee0fac0028023003601dc00485a1009a088c88690d30086015c6ae83a280af42bc0aa818b114a1b0c88491111ce64452021c07502d242ba00dc00500ee002447983eb0b4200cc010813f009a02a40b68155004603c41ac86cf0da61c6c38b8b7b0b16062c0eb8037006600bc010910d21a6393c82f90af00862e5c4528917065e07f40ff891d09f6126400d4023800a01dc0118057162a0fac02685a10745015e00280770b460faa011c00901520a5c040807706c6008c0239113004a0eec02b911500da21d40b083e880db001400b8201096608140d785f30239015e02f922d040e4f441c481e3113e04fa023c0050c92192c7e685a30362079408b8118804700140f08c530a924f3c31d8185029621d2004c0090b1636546cc8e468013001400493bd01c10026002811d0246411c0018d9900122ea448286031376008c12c83668047005c1588113110a2592004c01700124114275811d145e00360898a08801318bc6ca84e51909000e0548125208e022c82080971e56008c0a8816f2002408c0d391cd01ca3ed400191e7206201b41b18d951b32003481782770c1a40ac023824d03b200241ca86350e3a07040ff400d800a473406b8057001a38842ce880681170494823802304664122011c125208e40fc094904106aa3cac011808b01ae41242b585c68047049c8188125208e40fc1aa8f2b1f6a000c09490410e5240bc6ca8d990046015481591ab0011049e81f8125208e0d547958129208234ac3fe4125824a0d448204125a5f60d3481f41238246296c00289bb0185048e00b811d145618746ec8a048187030c4b5411f8186263208ec26701e9045e2a78213236e081a07ac9f113c6001408689bb01ea186c3188b111aa9043e00286a9184904364f1830101f3005c4f340f7802e189419840f58186260a075c2dd0a2502a600280a91b621ad42e2915a80ff010403f40a9800a005c075863b1fda194433880f51f6a02a4766800501d63fb407a863b0ca219c405490e71fde0d1442040a98152081a07ac00501d634947b48097229a0d548a3823322b503ae07b80f501d63da207ac0051b6203d407b8bd7011503de8a68005012e3da40948db1228e132407aca9b22b503ae1aa839d228d03a601b80e7915608dc17740e194ca033424d8a78819b3d2400280cd14ae038454080e7120a2a1c40f8a6481cf107c53240e1800a1aa421d8a8714ca284c1fc846f1e922a2c2938b3713f5033e47f8004819b001453288ff083d030e05f80c3002e28ac52d85cd1409030e50289ed000a299406193bd0b16168c2d08a5d0c3a18dc52f852114c232a422187c109121582061c0bf01830d1452d40bf800a002c53289ed002e28ac2508a04802f005c00240b98a8a1aaa059c4e509d20b8402e40b181e605fa055d1750982428204ec61d0cb602ac0c1406f9456126c51740679c42088c0708b8a80b341a4247915e809f139c8af404b809604a41aa8f6e80973db404b9162804f001400b81c31ddd0066002864d0c76086a00ac4630099003e7e28370800f038427f400581f20d0c002849b10fd001600a8005000e003c0138255083e051200ac1d10cb200140ee848d01d5001e003865f05660052003c61d000a0064330800f0d4e286c0c988690632148c1398019001e001c09140198166006400281dd14ed006610b8260800b03e41a18019159e0c6432d80050cce1d4c007849b083e013c02586a51171013e00283190cb6006420f849b056e003c033824300b10066236800500de0d0c04e80f90c360c6432d86670ea6110c40680b100322c7c0b140198c36196c3338753025a0b1c3f387c70e1e02e417e83030286221409b8e69056a3ffc2f8804f0b660d2435e8019045a1cd497785e7032a406464240b98c3620242f3888481630c6408e812503460bf40df85db0d0e03bc1f680f6813b00140d283430c360c6408684430fae02c410485d50ba60d4c2c5806f013a045a058c10d00b1027608680050632196c5c487d903ea355c095406f86860274091800500de186c18c8443101a01ec2368319000a01bc30d8443101a511407c8005021a04c417b865b0c360a6c284822905de03a4055c2af11090276002806f0c364a14908809d025e2c7c0c6409d8632110c40682fd00f7) (ReplayFast.packedGroup 6 0x41a030c01b006e035400a839f09fe00cc06a815301ae0424025c1e501b9006e0a28037002a0e7c00d80d501ae042401b8015073e117ca24806080373094a24804c802b006c014804b19a2001400a85bf0346036c40380b9042e126c0d7404b809607ac017803300421f4406b803700d5012e00d80150b7e00a406d8207003600542df80d7028608fc01481a3023a036c017803300421f440f9806f0ae2012c08384350099012e06b80ff085603440db804a82870474091c021006e227200ac11d003600a406d8037005e008400a80e70b81005601480db006e00841c28cd1023a012c00a81e4823b04740ca80158052036c01b8021070a00146688014823b07a40ca8205003604bc338806d01aa047200dc03723d200a406d8807009a041407f84a70036048c0ca804b02860792068c2890bf203420a1c613005e00cc01087d1160605c414482f48247013400d86130052035406b8147000a0694231806f03b604760198021027e01960a9806480df036c103802f006600843e881fb03f213f40f9401b80de00a4668802f004200dc0dc88ab01b6162c59d801b089e3dd205cc0b902520d547b140b99ec2025c89940ab8696067a037c02f006600843e8812f01ae00dc0ca8ad902d601ae2e4817e80c30794025404182ee06d200ec02f006600843e8812f003900a60978169005e00cc01087d1003b035c01b91e90b9215fa00dc807009900662318f53028a023c0978150801b04440e280dc80130024054801b00d633fc0148d5d003a01040068019028601848f4804c808300740148009003605140028c25193a0102030cd5d01722a4200ecced003900a600d81cb0052107c52d402980360d1200ec01b015200240358671003202ac06d811d003a0384091815f00dd007600d80a9001201ac33880190156036c08e81430b1600a4026856b02b6007417b876303de0cbc2df8d4a803b3b4c0c3801c805301846398029027d061e769849b091a2822014c381040a00a208ec01b12a227c2055c01b015200240358671003202ac08e818713d90476055801b015200240358671003204740c3c5a9136616f405e849b042e44d208ec01b140a12344d98ed28157006c054800900d619c400c809b0b161d8c2de80bd15de02ac01e81af0ed502ae501848714a5026e2dd85a8808302a4004801b00d6013402081cb028a00646ae839f01b601ba020c01b01520024035800d00320104037c0a900d601342d4856b22f602a4035809a808302a4035804d19fe0864953804100de171404dc3551f1101be09e82e1186a01ba020cd5d073d00360a3800c8037010404d80e1003602ac2c58187158a14542728c6d0102111c50640ab830e2cb2006c0e1023a005c00680e10936048a04dc0050037006c0208d370522123416d404180820022037c0ab22ed005e00b806e8017005c04d400580160012018c0170061042e00b810a8443005c164421f89760012024c049000908762f08004835f005c0d742198876001210bc01719cd085622580048427005c23e421197520012107c2e50009083614c800483db07b40024065802e0192104c01715510816167800484030eb400241ff802e3cb20fecfef000907ee00280170ff107e600b8403000907de7f5800483df005c7de41e9802e398a0f3cfb70009079600b8a2483c3005c97f41df9fda00120eec94b0009076675b800483af005c64641d5802e338a0e8c0170b05071600b81c4839f005c5b641cd909e00120e5c9bb0009034e069800483933b0400241c7802e2a5a0e1c017131507064538004837f005c55e41bd802e26aa0dbc017073506c600b93aa835b005c0e141ab802e20aa0d4c0171061069e6008004834b36c400241a3802e2e6a0cbc01710a5065600b8a9c831b005c4834187920a00120c1c0170f1d06062c8800482ff305c0024171a8ae00120b6d075000905a69de800482c72d0c0024161a51a00120aec0171df9056e90a800482b3195400241579a4a00120aad1d50009054632680048297192c00241478d4600120a2c6a90009050e32480048273191c00241318c8a0012097c63b000904ae00b89fe824f005c5184125802e28aa08bc0171451045600b8b0a8227005c4b24111802e0c82084c017063d03d600b8b1281e3005c58c40e5802e28d206dc59d000903362d08004817b005c152408b802e28ba040c017146501fe2d1800480ef194c002406d8ca2001202bc0171399010e00b8a14808302a4016c01727dd007e00b82d68037001400d807707d20fac1a793bd01c2047400f88f90009008e00b8eba803f005c148811300dd006e00d801f000a168401190f723e24452011c0050b424f4c412913a803f00142d085a30b16006c00f80230b0e23c2011c9f513e62aec6ff401f802e02a400f871b0d9e1c9c03f401f802e0764020858b0036008c00f81fe80470764020858b0036008c2ec87d70e961864a5e929e8047005c0fe801f848a0a943b5401b800a03c400d802d008207640118b070d9e1c6c021858b0b46015c00b801f03b201040fe93871ba21d3a02bc01703fe09147df4043803600b40788041160e1b349398cd50ab601dc596402d802e001400d80f100ee0024054802d0a06002c48280cd01ea196409182d702aa05b41ac86cd0da649cc38b8b2d0b46010c82c90a91aae223a016c01b0012)))) (q (q (ReplayFast.packedGroup 6 0x37a4088857305e90086020801b806e01ac0d2801b03c2472c08082091106008400e82ef0c0e0aec036807703fe01fc6ef40218036040401b81e11106069410481b100d6472c010805104ca009c022804b17c63f140a9903905e600d41d1804f07be0f748a5848314b606a4861404f806606940aa80f30ce606f4a0e805c8097006c0d281e103620994013806b23960162022c1630e7a02ea013c1a5000e0cf40a281fd05ba131200dc037008a033c0228145006e009c1ef801b00960a3428e404b828a03ec02888370175011601b8027008a0f5c0304045806e009c1ee83df00360114146804a808b00dc01385bf07be0f741eb81a500a20114027806f092e30d406580ef086e0c1c44e406f834a044400e404f80d606942e2404580a201bc01b802707be0f7403f801b17c601e409886010b7e0694035813d084a03bc61a80450b8a069461a804e80f316fc0ea806b034a01b43348673055a10dc0b386ef00f214d409d4079823600e40a983070376452c027d0390906013c52d406f806e009c1ee801b034a1814305860f00da19c4156827100a201e45c386ef00de061409f407980361814036867104e203ec1568613006e069401383d703aa01ac0268079046a08dc2e28a951de6124c8344079834a044403ac5c50039009e01981590522005c25082da803701ac01081a5004e055403b81590ce219cc302860300ea1c0c8cc8c13094e2ebc90180910b8a044400d8079016244fa03ac02700aa00dc03581a500ea02141bd820b0b8a480c088801b22810216035802700ea37f40ac80a900aa07d401b81a5010e08a40f1820b06ee02340858505010902360ac815500ee1814339806b034a08d40bc85c5044230d424b408782b2013403b860709160bd4042c0330c5e069400d81111d52355203ac0770c060554338806b0506154458a83a2804f015401b806b034a01fc1eb83dd0416078c01386710cd20514098824f00c22e1c08c85c500df01d48a5402780aa00dc03f820b03c60f741ef83d7004e01bc41b80850cf2137478b4085806e0f7c02a83d707ba1474037c03700fe082c0f193d100d606940378c4900c2138421280ef027e30d402285c500eb40e424180c280df01b4300816500c2012e2df8440804f00dc02a807f27a20f7c1eb81a501aa03ec042815317f6067428e84ff004d00de03581a500963ed401b8009028a056403685a90c0616f4358820d05ba0a341188d0901aa0cf428a4037806e342c410806d02aa180c0d985a8809701ac0254029889e00a2010c06f051201d4010812f03be01b419282ac804301bc04c8223170a2f3401080e9003b069400e407583c230da037c289077a04bc0ef806d0ce21c840c7406b825e055c066806d028a0022032c23d0252025c054912923323d7a030c1a500120184026806500d600bc27f8493037641a2035c5c522bd0196245804d801201840d2804d01523cdc7be4061819a055a026d12b001206942e7915122a603342e240298052086a025c1a5074217148a980971ed500de0808d0b1f6a07fa019c1a501c1005627284ed05ba0052017c0070b9500a6014823d1df6038a014c05306963d9200dc155034a01340f6401185260382006c125140a28640d78ca6801703dc57280f08007008400180d5006e00bc4558009000a060a001c003000a002620f80c08007035406b81090016002408180370006036c7ca91e9001a107c0d4400d80c2459c094916480070024010808d009605bc01980110052035406b810901f6040c01b839f001a30940e594490036070c030800322ce31348b2406180a608f48b1400d81ae035408484ff001a430c026c49b0351012e0048021011a040c06a8037006647a40a98175027e072c27f804c8053002c00480fb0202040c01b8671028a052c25380a90052077c7ca8b3b04c618ac32f86670ea60c4417440298016052c06a80d70212172c00ec1e52281002e0308169001203ec08180d5006e0084046816f032a0074014839f05063e54a2487e90b76002c612806e801705a40ca800b006e19cc09c843d029e1a4c184804a803b05a400e8169001200840ca8037005e039c455810301ae0e7c1418c3f0fd101860b480090206035401b803302b2055403b91e909fe19c4303828302a63e540f882f5009b06941a2800c8037315411e8190802b051428b400980c200542d48009004200bc0198a4300ca155c00a801b00c200dc1cf804d0136118c002819502450196901801a80130084017803300c2019400d80372892153c2a5800908be01ac0a580b502820c5c03a833b018501ae01980d500d6053400f81b480d700cc010801b2892002422f81db027e03544df4009a892019401b8015073e0354019810700d6225c21981a7137e021c2048008810f06b4055406580c2006c01b8015073e041407e804d100e153c2a594a30179018600a8037011e512401980650042006c578802f01ae221c01b88ab187d006e00a806102d248c401b839f01aa00cc0a9801b00df13fc0254065802a00dc403808e80c300dc06a80d702122b64019802100c206040328b8b02e604fc0028463028e064c2c5806f143a27c432f861d13ae0dfc045406f8936162c4f68a19035e021a032c06101aa06940198065006e00541cf806100660084037806b027d01be02680a704a101ae5ee80ad017a) (q (ReplayFast.packedGroup 6 0x24744eb40038b160dfc14d8e0f1bae081c744807f06aa000c68d400980120014148400981c20024000858b003606bc56280268037038400480010c3619642c5812b06fe2722004c253001100660898193022d003e0078a0c801300244f14013a3de27d4007c0cd00e5002656280010b16002407080051412003c03f80118622391a004c0010b160024007c8cd1415002633e8009000e000406d807f17ba034c2e2817b04f90026000807f158a162c00e8bdd084e332a000c0230cb200240fa8011000e0044011800903ea1964a4f8019000205040088a050032004c011800903ea1964007802114160224501401380320044011800903ea00540b4801b003a004c58a802a80270054011800903ea0044000801d0032006c0b485c5279e16f4578820303a22f7401280350a5a3dec608842708c61bec8c6801306ca1e74040401d8cb2001e061861d0cce001c228401b80320004008861d004600240fa86590282199c22880c3000f1d4ca3a80068033004430e8023001207d432c86670dd61d4ca3a89fc80030044011800903ea05a410886230032000426f82dd003a006c0518749232e13b490e401d8422181c938800105ba004430e94550045000600c82110c0e05140088023001207d40b48001003a05f412e82f4803b0844311801b005900061088601028a0594097801d03262c540d088a9000209d2016c14501461d248cb8af72439006e32c818d0036355c0e1401b842204bc0de818d0c02051400e81cb032606fc2278339039d006600481f5005a004400c80a30ea6187401186590ccd00660b4802d02220024108812f244e006c990904d017a4f3c0a284df0396058c01783050b8a0a543f58cc707060062017c009002200b4108812f244e07d40118f210242000416382750ea200bc1b1879b090a0632016c009005a00c426f80828063002410882f7002207d405f802f28ea001c163402f8c4600fc011402d80120844097922700364c8430b401b80aa018c13a4011958a008c31780111011003e00480150b7a05b40e081d1069e006c007402ba406009402f805b033100960cb80390266062200ec2110c02034a007c2030b7a05b40e0834f0706003c34f401b938607da005c4e101be215409a8f8d0502057465680c48013002400580230cb23e1c406807a8017002c0118009158a028456280230012005e0528a0c8017002c00d8b3b004619642228a0a8017075c0118009014204aa004c00b004a008c17b8009003a00b40e3802b002e036200ec023001200b400dc12f273e19c40a840098036002c0088023024a196414e858d025602041588215110a044c24681210011006e00580230602006c29b8367025e0844148401b80460c040058011004a19640e3802d005e00741b2801b0a5608040a0800704b100760e382f7002f07241be837711560bc2008c10d0045002e008800b0422180c097802313da278c07c89f5044a209c00b880d19221edc4f98edf12fe01cc06789ea8023002c108812f0046187400e8011005600b429086590f663d5a017c12506022812016c1270602282a015ca0d06020202008c61d02d2004200ec61d02d20044005814503b20d8c0b082110c063244011802b0602007408f813712c500760118301003a2812015c12506c604dc089801d86c6400c7d3400b803a002c0168245004618c4158861d250a1d64034865909421ecc4068e47004e321406486828017002c0178b3b0046028400e400b805e2cec00e802b02d2008c32c800b060203d44fb803b04720452017c9f1005a008c00e8631005605a41008c910b8a183c78480b3190900b6011801d0c6200ac0b4802d028204440058ec7101100b630e801d0056008c250814100ae039445e8042803b031c0158023003a2f74504887d0d922574501401d8256031c011801d004d00ae0148023141225bc52d89f1025a3d52014c49b0185009e32c9084804705a40704021802a2c540b485bf25aa02dc09a922d113a008c253400f8a560864334812f030a0fbc0b98149001d00060168000803f052c000401d8536272200dc58b06ca04bc10840178536271a00ac01f00010026339819a800f39544f1400180120004003815880030024000800780fe00842c5844f00662cec665400180d6069403b8607002a0e3424580070002005c065802f1e26007200bc02700d6005c2ac80292259001e00a848b092601ac0d28e2100ce001c83340158012009c035801700660054026821d0035005603b860302aa19c4004806b0042005c01982a90035002600a8008804f005c05e40158042056400a850f004e07746118040802b005c05e806b002a01941a3802993b60a6c040401580d60e848a780150065009e010850f041d008603580a90042009c03e8017017a00a40048159028a3ed411e805300563bec8958c25042500ae00b80bd0056084c894402781520084004810f0ec60e0411e83a12285000e118904d244e2b7c02a800300710086019802102b201fc3178459028a139427680ea8043008401981a5004e01fc0aa807707d219c43018e6503ea02542e280f3008e27d2013c017003600ca010c017006638a41d192270392006e59d8031052212846ec89f0802f005c00d806b034a01d200bc01b00d600cc0d282f105e6181c12081fd05223c0c00b401b8042006c0d2819518fa) (ReplayFast.packedGroup 4 0xc0fa80010016049c4428809024a007c2c582f7038e1994072801906da0bcc1148738801704ac15881250cb2007c2c5807f01b616f4040800b05ee071c049817d01ca22140898019043e02bc170400b8c620494341880d0e962d440898bdd022e01f456b400981c22b1400080090016004c0078a0b01b6005a007ca0501c21964562858b1012178c316800f18c9004e562832d1e720382005c0010012038432c8ac50b16002c506862d102a01c40e392ed1392004c505807f1c8e3214227831109ca14545044013940a038432c801f0b163114501819303a6258c507809d01dd002e0008003002a002450280e10cb22b140fa858b019a036c50580ed00e604dc4b18dc9038e002c3dc400989420382001c0090006038400d879d0012000c070801b06021964000858b13da00744f98bbf0025007656280090006038400d83010002036c4fa933b04fe203200dc0f90006038432c949f0011000e0018007824a001424d808a800700140048001000600744f88007000a006c4f84007800e008632d8a74803b000c00e81e700510076014800300121984000801f0b16006c4f689eb08aa27dc00e89f301b61c944fa8caf05c100761b68543039a027c170819c8037527c330801f0cba17a432d804905c21c9453e4003800a2b1400080bd0006))) (q (ReplayFast.packedGroup 3 0x4a008c00b0b7a000400f80110cba3eec077817c8023079c00080050016003c3338753093628245a8896e801f01fc2c58a5b001e0042005c6610002007c00580c314ba064c524800f0f661fec3eb879714c2162c4a48bc306d2033452f400f8cb62982005c00f0002002c0028661003e0ca40c9849b1499003e00080050b16003c1b689490027126c53a400f800a3812005c12d0016282c647848c801700141488005025a062c246865b0571001e0038009958a000c000801f0b16038432c8009024a04ac1588631001606ac02b807f110a044c40481c7116a045c01e807d082e4aba005c0e1025618c415881250cb2) (q (ReplayFast.packedGroup 2 0x142854003800e002456280010016000c562800d000a2b142c5849b13ae00841bf400d818608140064003958a002400580bd000a000c000858b0022126c54c81af1492297422a807f001d004605e80030002162c4208a4d042e01fc03e800f88c61daa005c0050002162c005807f001e00442138e470cb6) (ReplayFast.packedGroup 1 0x189ed000200140704001800627b40008007019a107a003c9f5021a18b45628808800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36168 : (runProg 6 (evenMask 217) (s36168,get4 s36168 0) p36168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h44 h46 h54 h55 h56 h64 h77 h80 h84 h90 h91 h94 h103 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,Z7048,(R u1 Z3 1)⟩,⟨Z897,(R (R (R Z5090 u20 20) u84 84) u91 91),Z897,Z897⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5562 u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6340 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4181 u20 20) u84 84),(R (R Z7293 u77 77) u80 80),(R Z166 u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5182 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2140 44),(R Z5704 u117 117),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6495 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4658 u117 117),(R Z7592 u28 28),(R u71 Z366 71)⟩,⟨Z1560,(R (R Z5326 u90 90) u91 91),Z1560,Z1560⟩,⟨(R (R Z2453 u103 103) u107 107),Z5954,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3428,(R Z6686 u55 55),Z3428,Z3428⟩⟩,⟨⟨Z615,Z4935,Z7825,Z615⟩,⟨(R Z1759 u106 106),(R (R Z5433 u91 91) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,Z6118,Z2661,Z2661⟩,⟨Z3649,(R Z6868 u55 55),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u20 20) u84 84),(R Z7075 u80 80),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,Z5607,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6380,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z267,(R Z4282 u90 90),(R Z7372 u77 77),Z267⟩,⟨Z1222,(R Z5207 u90 90),Z1222,Z1222⟩,⟨(R u44 (R u43 Z2246 43) 44),Z5746,(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3263,Z6526,Z3263,Z3263⟩⟩,⟨⟨Z440,(R Z4741 u106 106),(R Z7647 u28 28),Z440⟩,⟨(R Z1601 u91 91),(R Z5356 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u57 Z2509 57),(R Z5992 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,(R Z6732 u77 77),Z3495,Z3495⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4983,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5460 u91 91) u117 117),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2700,(R Z6168 u55 55),Z2700,Z2700⟩,⟨Z3726,Z6894,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u117 117),Z7153,(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R (R Z5132 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1976,Z5638,Z1976,Z1976⟩,⟨Z3071,Z6418,Z3071,Z3071⟩⟩,⟨⟨Z298,Z4369,(R (R Z7451 u28 28) u80 80),Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5248 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R (R Z5779 u106 106) u117 117),Z2310,Z2310⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4772,(R (R Z7740 u28 28) u55 55),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5380 u90 90) u106 106),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2585 u54 54),(R Z6026 u55 55),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3546,(R Z6785 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z769,Z5045,Z769,Z769⟩,⟨(R u44 Z1833 44),(R Z5488 u91 91),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6222,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3786,(R Z6932 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4144 u20 20) u84 84),Z7241,(R u65 Z70 65)⟩,⟨Z1114,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1114,Z1114⟩,⟨Z2074,(R Z5667 u106 106),Z2074,Z2074⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6458,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4545,Z7515,(R u71 Z330 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5294 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z5841,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,Z6634,Z3378,Z3378⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z7768 u28 28) u55 55),(R u44 Z555 44)⟩,⟨Z1706,(R Z5410 u90 90),Z1706,Z1706⟩,⟨(R Z2634 u55 55),Z6070,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3606,Z6831,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5072 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u108 108),(R Z5511 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2938 57),(R Z6286 u77 77),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3833,Z6975,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R (R Z7058 u28 28) u77 77),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z5576,Z1925,Z1925⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z189,(R (R Z4188 u20 20) u84 84),(R (R Z7298 u77 77) u80 80),Z189⟩,⟨(R u71 Z1167 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 (R u43 Z2191 43) 44),(R Z5716 u106 106),(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨Z3243,Z6503,Z3243,Z3243⟩⟩,⟨⟨Z387,Z4667,Z7600,Z387⟩,⟨Z1572,(R Z5340 u90 90),Z1572,Z1572⟩,⟨Z2463,Z5964,Z2463,Z2463⟩,⟨Z3445,(R Z6709 u55 55),Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z4952 u91 91),Z7840,Z625⟩,⟨(R Z1763 u106 106),(R Z5438 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z6130 u28 28),Z2665,Z2665⟩,⟨Z3671,(R Z6877 u55 55),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4010 u106 106),Z7087,(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5116 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1961,(R Z5615 u106 106),Z1961,Z1961⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6392,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z285,(R (R Z4300 u90 90) u117 117),(R Z7406 u80 80),Z285⟩,⟨(R Z1232 u120 120),(R Z5215 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 (R u43 Z2250 43) 44),(R Z5762 u106 106),(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨(R u126 Z3302 126),(R Z6533 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z456,(R (R (R Z4753 u20 20) u84 84) u91 91),(R Z7689 u28 28),Z456⟩,⟨(R Z1605 u91 91),(R (R Z5363 u90 90) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2524 57),Z6000,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3503,Z6741,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4992 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1820 44),(R (R Z5466 u91 91) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6182,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3737,Z6899,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4122 u20 20) u84 84),(R Z7166 u55 55),(R u1 Z42 1)⟩,⟨Z1079,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5646,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,Z6426,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z314 7),Z4413,(R Z7466 u80 80),(R u7 Z314 7)⟩,⟨Z1353,Z5267,Z1353,Z1353⟩,⟨Z2323,(R Z5788 u106 106),Z2323,Z2323⟩,⟨Z3335,Z6594,Z3335,Z3335⟩⟩,⟨⟨Z520,(R (R Z4795 u90 90) u117 117),(R Z7745 u28 28),Z520⟩,⟨(R u1 Z1666 1),(R Z5392 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6031,Z2596,Z2596⟩,⟨Z3563,Z6794,Z3563,Z3563⟩⟩,⟨⟨Z777,(R (R (R Z5058 u20 20) u84 84) u91 91),Z777,Z777⟩,⟨Z1837,(R Z5493 u91 91),Z1837,Z1837⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R Z6236 u77 77) u80 80),(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,⟨Z3801,(R Z6937 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z7256 u28 28) u55 55),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5167 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5680,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u126 Z3195 126),Z6468,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4563 u106 106),Z7539,(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),Z5302,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,(R Z5849 u117 117),Z2404,Z2404⟩,⟨Z3385,Z6646,Z3385,Z3385⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4910 u20 20) u84 84),Z7779,(R u44 Z564 44)⟩,⟨Z1724,(R Z5417 u90 90),Z1724,Z1724⟩,⟨Z2644,Z6082,Z2644,Z2644⟩,⟨Z3615,(R Z6843 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u108 108),Z5516,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2942 57),(R Z6300 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3854,Z6990,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z7063 u77 77),(R u1 Z14 1)⟩,⟨Z917,(R (R (R Z5100 u20 20) u84 84) u91 91),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z5587,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6360,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R Z7312 u77 77),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5195 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 (R u43 Z2197 43) 44),Z5731,(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,⟨Z3247,Z6510,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z404 1),Z4688,Z7624,(R u1 Z404 1)⟩,⟨Z1581,(R Z5345 u90 90),Z1581,Z1581⟩,⟨Z2488,Z5974,Z2488,Z2488⟩,⟨Z3469,(R Z6715 u77 77),Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4964 u91 91),Z657,Z657⟩,⟨Z1771,(R (R Z5444 u91 91) u106 106),Z1771,Z1771⟩,⟨(R u56 Z2671 56),Z6142,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3689,(R Z6886 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4052 u20 20) u84 84),Z7123,(R u65 Z30 65)⟩,⟨Z1047,(R (R Z5121 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1966,Z5627,Z1966,Z1966⟩,⟨(R u57 Z3031 57),Z6402,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z290,(R Z4320 u91 91),(R (R Z7424 u28 28) u80 80),Z290⟩,⟨(R u57 Z1239 57),Z5222,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2254 44),(R Z5768 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3317,(R Z6560 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z464,(R (R (R Z4758 u20 20) u84 84) u106 106),Z7702,Z464⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6006,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z6756,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z5014 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z5471 u91 91) u106 106),Z1825,Z1825⟩,⟨Z2738,Z6192,Z2738,Z2738⟩,⟨Z3759,(R Z6918 u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7195 u80 80),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5143 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2036 56),Z5655,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3120 u108 108),Z6432,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),Z4486,(R Z7491 u28 28),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R Z5273 u106 106) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u77 77),(R Z5824 u117 117),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3353,Z6610,Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4848,(R Z7752 u28 28),(R (R Z544 u91 91) u107 107)⟩,⟨(R u65 Z1692 65),(R Z5398 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z6044 u80 80),Z2607,Z2607⟩,⟨Z3569,(R Z6808 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z782,(R (R Z5062 u20 20) u84 84),Z782,Z782⟩,⟨Z1848,(R Z5498 u91 91),Z1848,Z1848⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R Z6245 u77 77),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩,⟨Z3809,(R Z6944 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4164 u20 20) u84 84),Z7265,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5172 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5689 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),Z6482,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4576 u106 106) u117 117),Z7552,(R u7 Z340 7)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5312,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2430,(R Z5859 u117 117),Z2430,Z2430⟩,⟨Z3412,Z6654,Z3412,Z3412⟩⟩,⟨⟨Z586,(R (R Z4915 u20 20) u84 84),Z7801,Z586⟩,⟨Z1735,(R Z5423 u91 91),Z1735,Z1735⟩,⟨Z2649,(R Z6098 u55 55),Z2649,Z2649⟩,⟨Z3620,Z6856,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z5521,Z1874,Z1874⟩,⟨(R u57 Z2946 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3861,Z7009,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3923,(R Z7070 u80 80),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1951,Z5601,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6370,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4266 u90 90),(R (R Z7354 u28 28) u77 77),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1191 56),(R Z5201 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u43 Z2215 43),Z5738,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3258,Z6515,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u117 117),Z7636,(R u65 Z422 65)⟩,⟨Z1589,(R Z5351 u90 90),Z1589,Z1589⟩,⟨(R Z2504 u80 80),Z5986,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3475,Z6720,Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),Z4971,(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨Z1794,(R (R Z5454 u91 91) u106 106),Z1794,Z1794⟩,⟨(R u56 Z2683 56),Z6151,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3710,Z6890,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4084 u106 106),(R (R Z7136 u28 28) u55 55),(R u65 Z34 65)⟩,⟨Z1060,(R (R Z5126 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1972,Z5633,Z1972,Z1972⟩,⟨(R u121 Z3045 121),(R Z6410 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z294,(R Z4344 u91 91),(R Z7442 u80 80),Z294⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2258 44),(R Z5774 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3321,Z6570,Z3321,Z3321⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4763 u20 20) u84 84),(R Z7717 u55 55),(R Z488 u106 106)⟩,⟨Z1650,(R (R Z5375 u90 90) u106 106),Z1650,Z1650⟩,⟨Z2570,Z6012,Z2570,Z2570⟩,⟨Z3528,(R (R Z6764 u77 77) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R Z5019 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1829 44),(R Z5483 u91 91),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2744 u54 54),Z6202,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3778,(R Z6923 u77 77),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4136 u20 20) u84 84),Z7210,(R u65 Z66 65)⟩,⟨Z1105,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1105,Z1105⟩,⟨Z2052,Z5662,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6446 u55 55),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4508,Z7507,(R u71 Z324 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5288 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),(R Z5833 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6622,Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4866 u106 106),(R Z7761 u28 28),Z548⟩,⟨(R u65 Z1700 65),(R Z5403 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,Z6056,Z2612,Z2612⟩,⟨Z3575,Z6818,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5067 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1856,(R (R Z5505 u91 91) u117 117),Z1856,Z1856⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6264 u77 77),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨Z3828,Z6954,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4171 u20 20) u84 84),Z7275,(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z5696,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z6490 u55 55),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4636 u117 117),(R Z7588 u28 28),(R u7 Z344 7)⟩,⟨Z1554,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1554,Z1554⟩,⟨(R (R Z2448 u103 103) u107 107),Z5910,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3420,(R Z6670 u55 55),Z3420,Z3420⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4920 u20 20) u84 84),Z7810,(R (R Z598 u80 80) u108 108)⟩,⟨Z1744,(R (R Z5427 u91 91) u117 117),Z1744,Z1744⟩,⟨Z2656,(R Z6108 u77 77),Z2656,Z2656⟩,⟨Z3637,(R Z6862 u55 55),Z3637,Z3637⟩⟩,⟨⟨Z881,(R (R (R Z5086 u20 20) u84 84) u90 90),Z881,Z881⟩,⟨Z1893,(R Z5549 u106 106),Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R Z6324 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3868,(R Z7038 u80 80),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R Z7054 u77 77),(R u1 Z4 1)⟩,⟨Z909,(R (R (R Z5091 u20 20) u84 84) u91 91),Z909,Z909⟩,⟨(R Z1922 u117 117),Z5565,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6342 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z182,(R (R Z4182 u20 20) u84 84),(R (R Z7294 u77 77) u80 80),Z182⟩,⟨(R u71 Z1161 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2151 44),(R Z5710 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6498,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4660 u117 117),(R Z7594 u28 28),(R u71 Z367 71)⟩,⟨Z1562,(R Z5327 u90 90),Z1562,Z1562⟩,⟨Z2454,Z5956,Z2454,Z2454⟩,⟨Z3430,(R Z6688 u55 55),Z3430,Z3430⟩⟩,⟨⟨Z620,(R (R Z4942 u90 90) u106 106),(R Z7826 u55 55),Z620⟩,⟨(R Z1760 u106 106),(R Z5435 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,Z6120,Z2662,Z2662⟩,⟨Z3651,Z6869,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3988 u90 90),(R Z7077 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5113 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1957,(R Z5610 u106 106),Z1957,Z1957⟩,⟨Z3018,Z6382,Z3018,Z3018⟩⟩,⟨⟨Z268,(R Z4286 u90 90),(R Z7378 u77 77),Z268⟩,⟨(R Z1229 u84 84),(R Z5209 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 (R u43 Z2247 43) 44),(R Z5749 u117 117),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨(R u126 Z3291 126),(R Z6529 u55 55),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z446,Z4745,(R Z7659 u55 55),Z446⟩,⟨(R Z1602 u91 91),(R Z5357 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2512 57),Z5994,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z6733 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z705,Z4985,Z705,Z705⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5462 u91 91),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2706,(R Z6174 u80 80),Z2706,Z2706⟩,⟨Z3729,Z6895,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,Z7158,(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5639 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6420,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4384 u106 106),(R Z7456 u80 80),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5254 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),(R Z5782 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z6584,Z3326,Z3326⟩⟩,⟨⟨Z493,Z4782,(R Z7741 u28 28),Z493⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5381 u90 90) u106 106),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2586 u54 54),(R Z6028 u55 55),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3547,(R Z6786 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z770,(R Z5052 u117 117),Z770,Z770⟩,⟨Z1834,(R Z5489 u91 91),Z1834,Z1834⟩,⟨Z2869,Z6224,Z2869,Z2869⟩,⟨Z3787,(R Z6933 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4146 u20 20) u84 84),(R Z7247 u55 55),(R u65 Z71 65)⟩,⟨Z1115,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1115,Z1115⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5668 u106 106) u117 117),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6460,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4548,Z7517,(R (R u71 Z333 71) u103 103)⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨(R Z2396 u106 106),(R Z5843 u117 117),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3380,Z6636,Z3380,Z3380⟩⟩,⟨⟨Z557,(R (R (R Z4906 u20 20) u84 84) u91 91),Z7769,Z557⟩,⟨Z1712,(R Z5411 u90 90),Z1712,Z1712⟩,⟨(R Z2635 u55 55),Z6074,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3609,Z6832,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u108 108),Z5513,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2939 57),(R (R Z6292 u55 55) u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3835,Z6980,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R Z7059 u77 77),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,Z5580,Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4192 u90 90),(R (R Z7299 u77 77) u80 80),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 (R u43 Z2194 43) 44),Z5725,(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨Z3244,Z6506,Z3244,Z3244⟩⟩,⟨⟨(R u1 Z389 1),Z4668,Z7605,(R u1 Z389 1)⟩,⟨Z1574,(R Z5341 u90 90),Z1574,Z1574⟩,⟨(R u44 Z2472 44),(R Z5968 u77 77),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3446,(R Z6710 u55 55),Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4953 u91 91),(R Z7847 u55 55),Z652⟩,⟨(R Z1764 u106 106),(R (R Z5439 u91 91) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z6132 u28 28),Z2666,Z2666⟩,⟨Z3675,(R Z6883 u55 55),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4012 u106 106),Z7090,(R u65 Z27 65)⟩,⟨Z1032,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1032,Z1032⟩,⟨Z1962,(R Z5616 u106 106),Z1962,Z1962⟩,⟨(R u57 Z3022 57),Z6394,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z287,(R Z4306 u90 90),(R Z7409 u80 80),Z287⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5218 u91 91) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R (R Z5764 u106 106) u117 117),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨(R u126 Z3303 126),(R Z6538 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z457,(R (R Z4755 u20 20) u84 84),(R Z7690 u28 28),Z457⟩,⟨Z1606,(R Z5365 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6001,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6743,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R Z4998 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R (R Z5467 u91 91) u106 106),Z1821,Z1821⟩,⟨(R Z2716 u84 84),Z6186,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3738,(R Z6900 u55 55),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4123 u20 20) u84 84),(R Z7171 u55 55),(R u1 Z43 1)⟩,⟨Z1082,(R (R Z5140 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5648 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3115,Z6428,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),(R Z4432 u106 106),(R Z7469 u80 80),(R u7 Z315 7)⟩,⟨Z1358,(R Z5269 u106 106),Z1358,Z1358⟩,⟨Z2332,(R Z5819 u117 117),Z2332,Z2332⟩,⟨Z3341,(R Z6598 u55 55),Z3341,Z3341⟩⟩,⟨⟨(R Z540 u91 91),(R Z4797 u90 90),(R (R Z7747 u28 28) u55 55),(R Z540 u91 91)⟩,⟨(R u1 Z1672 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z6032,Z2598,Z2598⟩,⟨Z3564,Z6795,Z3564,Z3564⟩⟩,⟨⟨Z779,(R (R Z5059 u20 20) u84 84),Z779,Z779⟩,⟨(R u44 Z1838 44),(R Z5494 u91 91),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2876 u103 103) u120 120),(R Z6238 u77 77),(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,⟨Z3803,(R Z6938 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4158 u20 20) u84 84),Z7258,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5681,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u126 Z3197 126),Z6470,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4564 u106 106),Z7541,(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),(R Z5303 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u43 Z2407 43),Z5852,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3386,(R Z6650 u55 55),Z3386,Z3386⟩⟩,⟨⟨Z574,(R (R (R Z4911 u20 20) u84 84) u106 106),Z7788,Z574⟩,⟨Z1726,(R Z5419 u91 91),Z1726,Z1726⟩,⟨Z2645,Z6083,Z2645,Z2645⟩,⟨Z3616,(R (R Z6847 u28 28) u55 55),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1870 u108 108),(R Z5517 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2943 57),(R Z6304 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3858,(R Z6993 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R (R Z7067 u55 55) u77 77),(R u1 Z15 1)⟩,⟨Z935,(R (R (R Z5101 u20 20) u84 84) u91 91),Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5588 u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z6362 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4252,(R (R Z7322 u28 28) u77 77),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5196 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z5734 u117 117),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3255,Z6512,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z405 1),Z4689,Z7625,(R u1 Z405 1)⟩,⟨Z1582,(R Z5346 u90 90),Z1582,Z1582⟩,⟨(R Z2501 u108 108),Z5978,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3470,(R Z6716 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z663,(R Z4965 u91 91),Z663,Z663⟩,⟨(R u43 Z1773 43),(R Z5449 u91 91),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u56 Z2672 56),Z6146,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3690,Z6887,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R Z7129 u28 28),(R u65 Z31 65)⟩,⟨Z1049,(R (R Z5122 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1968,(R Z5628 u117 117),Z1968,Z1968⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6404,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z291,(R (R Z4332 u91 91) u106 106),(R Z7426 u80 80),Z291⟩,⟨(R u57 Z1242 57),Z5227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2255 44),(R (R Z5770 u106 106) u117 117),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3318,(R Z6562 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z467,(R (R Z4760 u20 20) u84 84),Z7705,Z467⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6008,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z6757,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z5015 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1826 44),(R (R Z5472 u91 91) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2740 u54 54) u55 55),(R Z6194 u28 28),(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,⟨Z3763,(R Z6919 u77 77),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7200 u80 80),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),Z5658,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3121 u108 108),Z6438,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z319 71),Z4496,Z7496,(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R Z5275 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u77 77),Z5826,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3355,Z6611,Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4861 u106 106),(R (R Z7753 u28 28) u55 55),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1694 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6046,Z2608,Z2608⟩,⟨Z3570,Z6810,Z3570,Z3570⟩⟩,⟨⟨Z783,(R (R (R Z5063 u20 20) u84 84) u106 106),Z783,Z783⟩,⟨Z1850,(R (R Z5499 u91 91) u117 117),Z1850,Z1850⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z6248 u77 77),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,⟨Z3823,Z6951,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4166 u20 20) u84 84),Z7270,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5173 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5691,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z3202 126),Z6484,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4584 u106 106),(R Z7568 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R Z5313 u90 90) u91 91),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2431,Z5862,Z2431,Z2431⟩,⟨Z3413,Z6656,Z3413,Z3413⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4916 u20 20) u84 84),(R Z7802 u55 55),(R (R Z594 u80 80) u108 108)⟩,⟨Z1736,(R Z5424 u91 91),Z1736,Z1736⟩,⟨Z2651,(R Z6100 u55 55),Z2651,Z2651⟩,⟨Z3632,Z6857,Z3632,Z3632⟩⟩,⟨⟨Z859,(R (R (R Z5082 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1879,Z5531,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3862,Z7014,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R (R Z7072 u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5107 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1952,Z5602,Z1952,Z1952⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6374,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4272 u90 90),(R (R Z7357 u28 28) u77 77),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1197 56),(R Z5202 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 (R u43 Z2243 43) 44),Z5741,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨Z3259,Z6516,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z427 65),(R Z4720 u117 117),Z7641,(R u65 Z427 65)⟩,⟨Z1594,(R Z5352 u90 90),Z1594,Z1594⟩,⟨(R (R Z2505 u80 80) u108 108),Z5987,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3489,Z6723,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),(R Z4975 u117 117),(R (R (R Z701 u77 77) u80 80) u94 94),(R (R (R Z701 u77 77) u80 80) u94 94)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5457 u91 91),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2690 u20 20),Z6162,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3713,(R Z6891 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,Z4092,Z7145,Z35⟩,⟨Z1070,(R (R Z5127 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1973,(R Z5634 u117 117),Z1973,Z1973⟩,⟨(R u121 Z3046 121),(R Z6412 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R Z4352 u91 91),(R (R Z7443 u55 55) u80 80),Z295⟩,⟨(R u121 Z1279 121),Z5242,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2259 44),(R (R Z5775 u106 106) u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3322,Z6572,Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7726 u55 55),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5376 u90 90) u106 106),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2576,Z6018,Z2576,Z2576⟩,⟨Z3531,(R Z6771 u77 77),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R Z5032 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,(R (R Z5484 u91 91) u117 117),Z1830,Z1830⟩,⟨(R u126 Z2815 126),Z6206,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z6924 u77 77),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4138 u20 20) u84 84),(R Z7217 u28 28),(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1108,Z1108⟩,⟨Z2067,(R Z5664 u106 106),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6448 u55 55),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4524,Z7510,(R u71 Z325 71)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5290,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u126 Z2384 126),(R Z5834 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z6624,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z550 44),(R Z4867 u106 106),(R (R Z7762 u28 28) u55 55),(R u44 Z550 44)⟩,⟨(R u65 Z1701 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6058,Z2613,Z2613⟩,⟨Z3589,Z6821,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5068 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z5508 u91 91),Z1857,Z1857⟩,⟨(R u57 Z2933 57),(R Z6268 u77 77),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3829,Z6957,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4172 u20 20) u84 84),Z7276,Z163⟩,⟨(R u7 Z1141 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z5698 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6492 u55 55),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4644,(R Z7589 u28 28),(R u71 Z361 71)⟩,⟨Z1555,(R (R Z5320 u90 90) u91 91),Z1555,Z1555⟩,⟨(R (R Z2449 u103 103) u107 107),Z5911,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3422,(R Z6672 u55 55),Z3422,Z3422⟩⟩,⟨⟨Z605,Z4926,(R Z7811 u55 55),Z605⟩,⟨Z1750,(R Z5429 u91 91),Z1750,Z1750⟩,⟨Z2657,(R Z6110 u80 80),Z2657,Z2657⟩,⟨Z3641,Z6864,Z3641,Z3641⟩⟩,⟨⟨Z882,(R (R (R Z5087 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨Z1902,(R Z5550 u106 106),Z1902,Z1902⟩,⟨(R u121 Z2951 121),(R Z6326 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3873,Z7041,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R Z7055 u77 77),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5566,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z6348 u55 55) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z185,(R (R Z4184 u20 20) u84 84),(R (R Z7295 u77 77) u80 80),Z185⟩,⟨(R u71 Z1163 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),(R (R Z5713 u106 106) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),Z6500,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4665,(R Z7595 u28 28),(R u71 Z370 71)⟩,⟨Z1566,(R Z5338 u90 90),Z1566,Z1566⟩,⟨(R u44 Z2459 44),Z5958,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3441,Z6702,Z3441,Z3441⟩⟩,⟨⟨Z621,(R Z4946 u90 90),(R Z7832 u55 55),Z621⟩,⟨Z1761,(R Z5436 u91 91),Z1761,Z1761⟩,⟨Z2663,Z6122,Z2663,Z2663⟩,⟨Z3661,Z6872,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3992 u91 91),(R (R Z7081 u55 55) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5114 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1959,(R Z5611 u106 106),Z1959,Z1959⟩,⟨(R u57 Z3019 57),Z6383,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,(R Z4288 u90 90),(R (R Z7396 u55 55) u77 77),Z269⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5210 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 (R u43 Z2248 43) 44),Z5752,(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨(R u126 Z3293 126),(R Z6530 u55 55),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z452,Z4749,Z7660,Z452⟩,⟨Z1603,(R (R Z5359 u90 90) u117 117),Z1603,Z1603⟩,⟨(R u57 Z2515 57),Z5996,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R Z6738 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),Z4989,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z5463 u91 91),Z1818,Z1818⟩,⟨(R Z2713 u120 120),Z6178,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3733,Z6896,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,Z7164,(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5136 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5641,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3102,Z6422,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z305 7),Z4390,(R Z7458 u80 80),(R u7 Z305 7)⟩,⟨(R Z1312 u28 28),(R Z5258 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2318 u46 46),(R (R Z5784 u106 106) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,Z6592,Z3328,Z3328⟩⟩,⟨⟨(R u43 Z503 43),(R Z4791 u90 90),(R Z7742 u28 28),(R u43 Z503 43)⟩,⟨Z1659,(R Z5390 u90 90),Z1659,Z1659⟩,⟨Z2589,Z6029,Z2589,Z2589⟩,⟨Z3548,(R Z6788 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z771,Z5056,Z771,Z771⟩,⟨(R u44 Z1835 44),(R (R Z5490 u91 91) u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6226,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,⟨Z3789,(R Z6934 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4148 u20 20) u84 84),(R Z7250 u28 28),Z88⟩,⟨Z1118,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1118,Z1118⟩,⟨(R Z2078 u103 103),(R Z5670 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6464,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,(R Z4561 u106 106),Z7520,Z334⟩,⟨Z1461,Z5297,Z1461,Z1461⟩,⟨Z2401,Z5846,Z2401,Z2401⟩,⟨Z3382,Z6642,Z3382,Z3382⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4908 u20 20) u84 84),Z7771,(R u44 Z559 44)⟩,⟨Z1718,(R (R Z5413 u90 90) u117 117),Z1718,Z1718⟩,⟨Z2640,Z6076,Z2640,Z2640⟩,⟨Z3610,(R Z6840 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1867,Z5514,Z1867,Z1867⟩,⟨(R u57 Z2940 57),(R Z6294 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3837,Z6985,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z7060 u77 77),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z5583 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6358,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4216 u106 106),(R (R Z7300 u77 77) u80 80),(R Z191 u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5192 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 (R u43 Z2195 43) 44),Z5727,(R u44 (R u43 Z2195 43) 44),(R u44 (R u43 Z2195 43) 44)⟩,⟨Z3245,Z6508,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z392 1),Z4670,Z7607,(R u1 Z392 1)⟩,⟨Z1577,(R (R Z5342 u90 90) u106 106),Z1577,Z1577⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5970 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3447,(R Z6712 u55 55),Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4956 u91 91) u106 106),(R Z7848 u55 55),Z653⟩,⟨Z1765,(R Z5441 u91 91),Z1765,Z1765⟩,⟨(R u56 Z2667 56),Z6136,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3677,Z6884,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,(R Z7097 u28 28),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z5119 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1963,Z5625,Z1963,Z1963⟩,⟨(R u57 Z3029 57),(R Z6398 u55 55),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z288,(R Z4310 u90 90),(R (R Z7413 u28 28) u80 80),Z288⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 (R u43 Z2252 43) 44),(R Z5766 u106 106),(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨(R u126 Z3306 126),(R Z6542 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z459,(R (R Z4756 u20 20) u84 84),(R Z7694 u28 28),Z459⟩,⟨Z1614,(R Z5366 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6002,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,(R Z6749 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z5468 u91 91) u106 106),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),Z6188,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3739,(R Z6901 u77 77),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4124 u20 20) u84 84),(R (R Z7173 u77 77) u80 80),(R u1 Z44 1)⟩,⟨Z1088,(R (R Z5141 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5649 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u108 108),Z6430,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),Z4469,(R Z7474 u80 80),(R u7 Z316 7)⟩,⟨Z1360,(R Z5270 u106 106),Z1360,Z1360⟩,⟨Z2342,Z5821,Z2342,Z2342⟩,⟨Z3351,(R Z6600 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R Z541 u107 107),(R Z4839 u106 106),(R Z7749 u28 28),(R Z541 u107 107)⟩,⟨(R u1 Z1675 1),(R Z5395 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2599,Z6036,Z2599,Z2599⟩,⟨Z3566,Z6798,Z3566,Z3566⟩⟩,⟨⟨Z780,(R (R Z5060 u20 20) u84 84),Z780,Z780⟩,⟨Z1845,(R (R Z5495 u91 91) u117 117),Z1845,Z1845⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6240 u77 77),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3805,(R Z6939 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4160 u20 20) u84 84),Z7262,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5170 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z5683 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6472,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4572 u106 106),Z7544,(R u7 Z338 7)⟩,⟨Z1484,(R Z5308 u117 117),Z1484,Z1484⟩,⟨(R u43 Z2413 43),Z5855,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3388,(R Z6652 u55 55),Z3388,Z3388⟩⟩,⟨⟨Z575,(R (R Z4913 u20 20) u84 84),Z7798,Z575⟩,⟨Z1729,(R Z5420 u91 91),Z1729,Z1729⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3617,Z6848,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5519,Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R Z6306 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3859,(R Z6995 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R Z7068 u80 80),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z5102 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5594 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z6366,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4260 u90 90),(R (R Z7333 u28 28) u77 77),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R (R Z5198 u90 90) u106 106),Z1177,Z1177⟩,⟨(R u43 Z2200 43),Z5736,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3256,Z6513,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z415 65),Z4704,(R Z7626 u55 55),(R u65 Z415 65)⟩,⟨Z1583,(R (R Z5348 u90 90) u117 117),Z1583,Z1583⟩,⟨(R (R Z2502 u80 80) u108 108),Z5980,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3471,Z6717,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4966,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u43 Z1782 43),(R (R Z5450 u91 91) u117 117),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u56 Z2677 56),Z6149,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3691,Z6888,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u90 90),(R Z7130 u28 28),(R u65 Z32 65)⟩,⟨Z1051,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1051,Z1051⟩,⟨Z1969,Z5630,Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z6406,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R Z4340 u91 91),(R Z7432 u80 80),Z292⟩,⟨(R u57 Z1244 57),Z5235,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2256 44),(R Z5772 u106 106),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3319,(R (R Z6566 u28 28) u55 55),Z3319,Z3319⟩⟩,⟨⟨Z477,(R (R Z4761 u20 20) u84 84),Z7707,Z477⟩,⟨Z1637,(R Z5372 u90 90),Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z6010,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3524,Z6759,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z5016 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1827 44),(R Z5481 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6198,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,⟨Z3775,(R Z6920 u77 77),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7207,(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5146 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),(R Z5659 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3123 u108 108),Z6440,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4500 u117 117),Z7504,(R u71 Z320 71)⟩,⟨Z1439,(R Z5276 u106 106),Z1439,Z1439⟩,⟨(R Z2347 u77 77),Z5827,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3357,Z6612,Z3357,Z3357⟩⟩,⟨⟨Z546,(R Z4862 u106 106),(R Z7754 u28 28),Z546⟩,⟨(R u65 Z1695 65),(R Z5401 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z6048,Z2610,Z2610⟩,⟨Z3572,Z6811,Z3572,Z3572⟩⟩,⟨⟨Z784,(R (R Z5065 u20 20) u84 84),Z784,Z784⟩,⟨Z1851,(R Z5502 u91 91),Z1851,Z1851⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z6252 u77 77),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩,⟨Z3826,Z6952,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4168 u20 20) u84 84),Z7272,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z5692,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z6486,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4622,(R Z7578 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5314 u90 90) u91 91),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2437,(R Z5871 u117 117),Z2437,Z2437⟩,⟨Z3415,Z6664,Z3415,Z3415⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7803,(R (R Z595 u80 80) u108 108)⟩,⟨Z1738,(R Z5425 u91 91),Z1738,Z1738⟩,⟨Z2652,Z6103,Z2652,Z2652⟩,⟨Z3633,Z6858,Z3633,Z3633⟩⟩,⟨⟨Z864,(R (R (R Z5083 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1885,Z5534,Z1885,Z1885⟩,⟨(R u57 Z2948 57),(R Z6316 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3864,Z7019,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3976,(R Z7073 u80 80),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5108 u20 20) u84 84),Z943,Z943⟩,⟨Z1953,Z5603,Z1953,Z1953⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6376,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4274 u90 90) u106 106),(R (R Z7359 u28 28) u77 77),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5204 u90 90) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 (R u43 Z2244 43) 44),Z5742,(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3260,Z6522,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z428 65),Z4732,(R Z7643 u28 28),(R u65 Z428 65)⟩,⟨Z1595,(R (R Z5353 u90 90) u106 106),Z1595,Z1595⟩,⟨(R (R Z2506 u80 80) u108 108),Z5988,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3491,Z6724,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u94 94),Z4977,(R (R (R Z702 u77 77) u80 80) u94 94),(R (R (R Z702 u77 77) u80 80) u94 94)⟩,⟨(R Z1814 u103 103),(R Z5458 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2694,Z6164,Z2694,Z2694⟩,⟨Z3715,Z6892,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,Z7146,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1974,Z5636,Z1974,Z1974⟩,⟨(R u121 Z3055 121),Z6414,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z296,(R (R Z4356 u91 91) u117 117),(R (R Z7446 u28 28) u80 80),Z296⟩,⟨(R u121 Z1280 121),(R Z5243 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2268 44),(R Z5777 u106 106),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3323,Z6574,Z3323,Z3323⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4766 u20 20) u84 84),(R Z7731 u55 55),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1654 u94 94),(R (R Z5377 u90 90) u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2581 u54 54),Z6020,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3534,(R Z6772 u77 77),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R Z5038 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z5486 u91 91),Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6208,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,(R Z6925 u77 77),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4140 u20 20) u84 84),Z7220,(R u65 Z68 65)⟩,⟨Z1109,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1109,Z1109⟩,⟨Z2069,(R Z5665 u106 106),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6450,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4528,(R Z7512 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5291,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2388 126),Z5837,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z6626 u55 55),Z3375,Z3375⟩⟩,⟨⟨Z551,Z4876,(R Z7766 u28 28),Z551⟩,⟨(R u65 Z1703 65),(R Z5406 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6060,Z2623,Z2623⟩,⟨Z3593,Z6822,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1860,Z5509,Z1860,Z1860⟩,⟨(R u57 Z2935 57),(R Z6272 u77 77),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3830,(R Z6961 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7281,(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5700,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3211,(R Z6493 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),Z4648,(R Z7590 u28 28),(R u71 Z363 71)⟩,⟨Z1557,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1557,Z1557⟩,⟨(R Z2451 u103 103),(R Z5915 u28 28),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3425,Z6680,Z3425,Z3425⟩⟩,⟨⟨Z606,(R Z4927 u106 106),(R Z7816 u55 55),Z606⟩,⟨Z1754,(R Z5431 u91 91),Z1754,Z1754⟩,⟨Z2658,(R Z6112 u80 80),Z2658,Z2658⟩,⟨Z3642,Z6866,Z3642,Z3642⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1919 u103 103),Z5559,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2952 121),(R Z6328 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3874,(R Z7043 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R Z7056 u77 77),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5094 u20 20) u84 84) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6350,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4186 u20 20) u84 84),(R (R (R Z7297 u28 28) u77 77) u80 80),(R Z188 u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5186 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R u43 Z2190 43) 44),(R Z5715 u106 106),(R u44 (R u43 Z2190 43) 44),(R u44 (R u43 Z2190 43) 44)⟩,⟨(R (R Z3235 u55 55) u64 64),Z6502,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),Z4666,(R (R Z7596 u28 28) u55 55),(R Z386 u80 80)⟩,⟨Z1571,(R Z5339 u90 90),Z1571,Z1571⟩,⟨(R u44 Z2461 44),Z5962,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3443,(R Z6708 u55 55),Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z4950 u90 90),Z7834,Z623⟩,⟨(R Z1762 u106 106),(R Z5437 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,Z6126,Z2664,Z2664⟩,⟨Z3663,Z6876,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4002,(R Z7085 u28 28),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z5115 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1960,(R (R Z5613 u106 106) u117 117),Z1960,Z1960⟩,⟨(R u57 Z3020 57),Z6390,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,(R Z4294 u90 90),(R Z7403 u80 80),Z270⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5212 u91 91) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 (R u43 Z2249 43) 44),(R Z5761 u106 106),(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨(R u126 Z3294 126),(R Z6532 u55 55),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z453,(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7686 u55 55),Z453⟩,⟨(R Z1604 u91 91),(R Z5362 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2518 57),Z5998,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),Z4990,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R (R Z5465 u91 91) u106 106),Z1819,Z1819⟩,⟨(R (R Z2714 u84 84) u120 120),Z6180,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3735,Z6898,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4121 u20 20) u84 84),Z7165,(R u1 Z41 1)⟩,⟨Z1077,(R (R Z5137 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5642,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3104,Z6424,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z306 7),Z4392,(R Z7461 u80 80),(R u7 Z306 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5266,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5785 u106 106) u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,Z6593,Z3333,Z3333⟩⟩,⟨⟨Z514,(R Z4793 u90 90),(R Z7743 u28 28),Z514⟩,⟨(R u1 Z1663 1),(R Z5391 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,Z6030,Z2590,Z2590⟩,⟨Z3550,(R Z6791 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z774,(R (R (R Z5057 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨(R u44 Z1836 44),(R Z5492 u91 91),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z6232 u55 55),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3799,(R (R Z6936 u28 28) u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7254 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R Z5166 u20 20) u84 84),Z1121,Z1121⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5671 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6466,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4562 u106 106),(R Z7526 u28 28),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z5299 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2402 43),(R Z5848 u117 117),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4909 u20 20) u84 84),Z7777,(R u44 Z561 44)⟩,⟨Z1723,(R (R Z5414 u90 90) u117 117),Z1723,Z1723⟩,⟨Z2642,Z6078,Z2642,Z2642⟩,⟨Z3613,(R Z6841 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u108 108),Z5515,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2941 57),(R Z6298 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3839,Z6986,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R Z7061 u77 77),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6359,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4228,(R (R Z7302 u77 77) u80 80),(R Z192 u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5193 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 (R u43 Z2196 43) 44),(R Z5728 u117 117),(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨Z3246,Z6509,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z398 1),Z4672,Z7613,(R u1 Z398 1)⟩,⟨Z1578,(R Z5344 u90 90),Z1578,Z1578⟩,⟨Z2482,(R Z5972 u80 80),Z2482,Z2482⟩,⟨Z3458,Z6713,Z3458,Z3458⟩⟩,⟨⟨Z654,(R Z4961 u91 91),Z654,Z654⟩,⟨(R u43 Z1770 43),(R Z5443 u91 91),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2668,Z6138,Z2668,Z2668⟩,⟨Z3679,(R Z6885 u77 77),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,Z7102,(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5120 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1965,Z5626,Z1965,Z1965⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6400 u55 55),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z289,(R Z4312 u90 90),(R Z7418 u80 80),Z289⟩,⟨Z1235,(R Z5221 u91 91),Z1235,Z1235⟩,⟨(R u44 Z2253 44),(R Z5767 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3315 u120 120),(R Z6546 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z462,(R (R Z4757 u20 20) u84 84),(R (R Z7696 u28 28) u55 55),Z462⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5367 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6004,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z6754 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R Z5013 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1823 44),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6190,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3756,Z6910,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7192 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5142 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z5652,Z2030,Z2030⟩,⟨Z3119,Z6431,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z317 7),(R Z4473 u106 106),(R (R Z7482 u55 55) u80 80),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5272 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u77 77),Z5822,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3352,Z6602,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4842,(R Z7751 u28 28),(R (R Z543 u91 91) u107 107)⟩,⟨(R u65 Z1689 65),(R Z5396 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6040 u77 77),Z2602,Z2602⟩,⟨Z3568,Z6799,Z3568,Z3568⟩⟩,⟨⟨Z781,(R (R Z5061 u20 20) u84 84),Z781,Z781⟩,⟨Z1847,(R Z5497 u91 91),Z1847,Z1847⟩,⟨(R u56 Z2897 56),(R Z6244 u77 77),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3806,(R Z6941 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4162 u20 20) u84 84),Z7263,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5171 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5686,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3200 126),Z6476,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4574 u106 106) u117 117),Z7547,(R u7 Z339 7)⟩,⟨(R Z1495 u94 94),(R Z5309 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2415,(R Z5858 u117 117),Z2415,Z2415⟩,⟨Z3390,Z6653,Z3390,Z3390⟩⟩,⟨⟨Z580,(R (R Z4914 u20 20) u84 84),Z7800,Z580⟩,⟨Z1734,(R (R Z5421 u91 91) u106 106),Z1734,Z1734⟩,⟨Z2647,Z6094,Z2647,Z2647⟩,⟨Z3619,Z6849,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z5520,Z1873,Z1873⟩,⟨(R u57 Z2945 57),(R Z6308 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3860,(R Z6996 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3903 u20 20) u84 84),(R Z7069 u80 80),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z5103 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5597,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6368,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4264 u90 90),(R (R Z7342 u55 55) u77 77),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5200 u90 90),Z1182,Z1182⟩,⟨(R u43 Z2207 43),Z5737,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3257,Z6514,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),Z4708,(R Z7631 u55 55),(R u65 Z421 65)⟩,⟨Z1588,(R Z5350 u90 90),Z1588,Z1588⟩,⟨(R (R Z2503 u80 80) u108 108),Z5984,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3472,Z6719,Z3472,Z3472⟩⟩,⟨⟨Z696,Z4968,Z696,Z696⟩,⟨Z1788,(R Z5453 u91 91),Z1788,Z1788⟩,⟨(R u56 Z2678 56),Z6150,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3696,Z6889,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,(R Z7135 u28 28),(R u65 Z33 65)⟩,⟨Z1054,(R (R Z5125 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1971,Z5631,Z1971,Z1971⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6408,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z293,(R Z4342 u91 91),(R Z7436 u80 80),Z293⟩,⟨(R u57 Z1245 57),(R Z5237 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2257 44),(R Z5773 u106 106),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3320,(R (R Z6568 u28 28) u55 55),Z3320,Z3320⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4762 u20 20) u84 84),Z7710,(R Z487 u90 90)⟩,⟨Z1639,(R (R Z5374 u90 90) u106 106),Z1639,Z1639⟩,⟨Z2560,Z6011,Z2560,Z2560⟩,⟨Z3525,Z6761,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5017 u106 106) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z5482 u91 91),Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u55 55),Z6200,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,⟨Z3776,(R (R Z6922 u28 28) u77 77),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4132 u20 20) u84 84) u91 91),Z7208,(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5147 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u56 Z2047 56),Z5661,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3124,Z6442,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z321 71),Z4506,Z7505,(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5285,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R Z5828 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨Z547,(R (R Z4864 u106 106) u117 117),(R Z7760 u28 28),Z547⟩,⟨(R u65 Z1698 65),(R Z5402 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6052,Z2611,Z2611⟩,⟨Z3574,(R Z6817 u55 55),Z3574,Z3574⟩⟩,⟨⟨Z811,(R (R Z5066 u20 20) u84 84),Z811,Z811⟩,⟨Z1854,(R (R Z5504 u91 91) u117 117),Z1854,Z1854⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z6260 u77 77),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,⟨Z3827,Z6953,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4170 u20 20) u84 84),Z7273,Z141⟩,⟨(R u7 Z1135 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z5693,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3205 126),Z6488,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4624,Z7583,(R u7 Z343 7)⟩,⟨Z1553,(R (R Z5316 u90 90) u91 91),Z1553,Z1553⟩,⟨Z2443,Z5903,Z2443,Z2443⟩,⟨Z3417,Z6666,Z3417,Z3417⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4919 u20 20) u84 84),Z7809,(R (R Z597 u80 80) u108 108)⟩,⟨Z1741,(R Z5426 u91 91),Z1741,Z1741⟩,⟨Z2655,Z6104,Z2655,Z2655⟩,⟨Z3635,Z6861,Z3635,Z3635⟩⟩,⟨⟨Z869,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z869,Z869⟩,⟨Z1888,(R Z5538 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2949 121),(R Z6322 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3866,(R Z7037 u77 77),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u20 20) u84 84),(R Z7074 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5110 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1954,Z5606,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6378,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4276 u90 90) u106 106),(R Z7370 u77 77),Z247⟩,⟨Z1210,(R Z5206 u90 90),Z1210,Z1210⟩,⟨(R u44 (R u43 Z2245 43) 44),Z5745,(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨Z3261,Z6524,Z3261,Z3261⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4733 u20 20) u84 84),(R Z7646 u28 28),(R Z436 u77 77)⟩,⟨(R Z1600 u91 91),(R Z5355 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2507,(R Z5990 u28 28),Z2507,Z2507⟩,⟨Z3493,Z6731,Z3493,Z3493⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),Z4978,(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R Z1815 u107 107),(R Z5459 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2695,(R Z6166 u55 55),Z2695,Z2695⟩,⟨Z3716,Z6893,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4104,Z7147,(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),(R (R Z5131 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1975,Z5637,Z1975,Z1975⟩,⟨(R (R Z3069 u91 91) u107 107),Z6416,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z297,(R Z4368 u91 91),(R (R Z7450 u28 28) u80 80),Z297⟩,⟨(R (R Z1282 u90 90) u91 91),Z5247,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2295,(R Z5778 u106 106),Z2295,Z2295⟩,⟨Z3324,Z6576,Z3324,Z3324⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4767 u20 20) u84 84),(R Z7738 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2582 u54 54),Z6022,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3545,(R (R Z6783 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),Z5040,(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨(R u44 Z1832 44),(R Z5487 u91 91),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u126 Z2818 126),Z6212,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,(R Z6927 u77 77),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4142 u20 20) u84 84),Z7222,(R u65 Z69 65)⟩,⟨Z1112,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1112,Z1112⟩,⟨Z2071,(R Z5666 u106 106),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6452,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4540 u117 117),Z7514,(R u71 Z328 71)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5293,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2390 126),(R Z5839 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R Z6628 u55 55),Z3376,Z3376⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4904 u20 20) u84 84),(R (R Z7767 u28 28) u55 55),(R u44 Z553 44)⟩,⟨(R u65 Z1704 65),(R Z5407 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6068,Z2629,Z2629⟩,⟨Z3596,(R Z6829 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5071 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,Z5510,Z1863,Z1863⟩,⟨(R u57 Z2936 57),(R Z6284 u77 77),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3831,(R Z6972 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7285,(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2138 44),Z5701,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3230,(R Z6494 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R Z7591 u28 28),(R u71 Z364 71)⟩,⟨Z1558,(R (R Z5325 u90 90) u91 91),Z1558,Z1558⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z5950 u55 55),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3427,Z6682,Z3427,Z3427⟩⟩,⟨⟨Z609,Z4931,Z7824,Z609⟩,⟨Z1757,(R Z5432 u91 91),Z1757,Z1757⟩,⟨Z2660,Z6114,Z2660,Z2660⟩,⟨Z3645,Z6867,Z3645,Z3645⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5561,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6332 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3875,Z7046,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36168 ok36168)
