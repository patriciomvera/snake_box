import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682626059) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 12482723880) (lf 6912548903) (lf 6912548903)) (node (lf 123709085556881) (lf 126459138850916) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307046488) (lf 8559955857719852957704) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7379382255801213173892) (lf 15033491552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 104576584816600607743361050) (lf 137998105100300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 666609712409772044) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 13423018008) (lf 9731940489) (lf 9731940489)) (node (lf 864796144299262110) (lf 8265060184905422045248) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 134705744511008) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 828759098391920660) (lf 3506497) (lf 3506497))) (node (node (lf 10404368998033136959498) (lf 1008911880117026880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 114362699776136) (lf 1008918473831350348) (lf 114362699776136) (lf 114362699776136)) (node (lf 7315742797) (lf 1130525564072607792) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 882795691616272420) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 116555346772008) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728659) (lf 1130480481410842632) (lf 1728659) (lf 1728659)) (node (lf 893021) (lf 747672307484590088) (lf 893021) (lf 893021))) (node (node (lf 9887797121270329483274) (lf 126452897923174) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416605737) (lf 1008900881645305900) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701855) (lf 137998642118676) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 747674506507796492) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 8486484142194890063896) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151792) (lf 1116998269160849472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616103) (lf 1130514568150859812) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 828753600967917590) (lf 3490125) (lf 3490125))) (node (node (lf 14966579351) (lf 112160655884364) (lf 14966579351) (lf 14966579351)) (node (lf 981897982156300426) (lf 8412697198885266473044) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438291503) (lf 138004682702958) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 1071957877524906022) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 116561655005195) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1117018059967332392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 117112149942421) (lf 134702523547656) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 828753600028393480) (lf 17249018081) (lf 17249018081))) (node (node (lf 385031) (lf 109961633005592) (lf 385031) (lf 385031)) (node (lf 2523172) (lf 1008916280176803898) (lf 2523172) (lf 2523172)) (node (lf 53332690018385) (lf 134700241453078) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 936849886958714892) (lf 3522857) (lf 3522857))) (node (node (lf 954848893111279762) (lf 94568469332008) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11953868503918561476612) (lf 119860190232666) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071984270166999206) (lf 137999849930790) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359067) (lf 882795691481792544) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 1117012564825276506) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 116556689129556) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 138002265882694) (lf 2056437) (lf 2056437)) (node (lf 864774700399067160) (lf 104465954111536) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 13221798021) (lf 116557293109332) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 864785693569187884) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769369) (lf 1103512759717183496) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 936849886690279432) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 8412490000317058220056) (lf 1695879) (lf 1695879)) (node (lf 172631513325594) (lf 981886981804605498) (lf 172631513325594) (lf 172631513325594)) (node (lf 7181492323) (lf 134701180551200) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 6272631656766815633428) (lf 3473717) (lf 3473717))) (node (node (lf 18143619751945) (lf 1026915283510263852) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311429) (lf 136352864649336) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541542600) (lf 138000118366250) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 6494001601647080685604) (lf 3424613) (lf 3424613))) (node (node (lf 6778331173) (lf 16644276344) (lf 6778331173) (lf 6778331173)) (node (lf 7449731143) (lf 14630600794) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 134705073340504) (lf 2007269) (lf 2007269)) (node (lf 125354795688036) (lf 111063023157322) (lf 125354795688036) (lf 125354795688036))))) (node (node (node (node (lf 548869) (lf 1105960) (lf 548869) (lf 548869)) (node (lf 95668720124038) (lf 12885426216) (lf 95668720124038) (lf 95668720124038)) (node (lf 1008921229322158224) (lf 125352782151780) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284712) (lf 6124994647185017716744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1138699) (lf 1035953267681312868) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 116559775957036) (lf 11879702695) (lf 11879702695)) (node (lf 137453652033738) (lf 1103512759985618956) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195157) (lf 6272559594774731063308) (lf 3195157) (lf 3195157))) (node (node (lf 14026940553) (lf 8265060162915189489688) (lf 14026940553) (lf 14026940553)) (node (lf 105565935485086) (lf 116561118134336) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134568224772871192612) (lf 1103475378200330276) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227973) (lf 101165002588180) (lf 3227973) (lf 3227973))) (node (node (lf 12617752724) (lf 12886179904) (lf 12617752724) (lf 12617752724)) (node (lf 1044949476249731208) (lf 1026932872340865100) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 16443228344) (lf 7315497005) (lf 7315497005)) (node (lf 3539315) (lf 828759099599880230) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597575) (lf 94566456066059) (lf 1597575) (lf 1597575)) (node (lf 10920940888539839889416) (lf 1035947767908483112) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48933972369429) (lf 1130485978969063432) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 74772696530952) (lf 2056381) (lf 2056381))) (node (node (lf 95118293049477) (lf 1138794) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 1026915280154820652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12913288357932668928030) (lf 137998775828502) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244321) (lf 1071933684510310412) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 8412724187497681911832) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1026932878649098316) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1130525563267301412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 101165136805910) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293657) (lf 981901277469032532) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921925) (lf 981901275455766612) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 138002266832970) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 909818389160575014) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483200005) (lf 1026932874287022156) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 136347495776296) (lf 1417261) (lf 1417261)) (node (lf 134154714382484) (lf 1103489669972656136) (lf 134154714382484) (lf 134154714382484)) (node (lf 3187075) (lf 747672310840082440) (lf 3187075) (lf 3187075))) (node (node (lf 647215) (lf 1035913686403563544) (lf 647215) (lf 647215)) (node (lf 20804059158) (lf 8412634134196832010298) (lf 20804059158) (lf 20804059158)) (node (lf 53332287299617) (lf 1130534358420930582) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 8560172032700990390284) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 116558702215208) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 123158725116000) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 1130517866820010022) (lf 1908841) (lf 1908841)) (node (lf 3293533) (lf 936839987327189024) (lf 3293533) (lf 3293533))) (node (node (lf 11476983971) (lf 1117015863360159840) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027697804) (lf 8412724223781565628506) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056439) (lf 138003608223814) (lf 2056439) (lf 2056439)) (node (lf 981868287690473479) (lf 1044936280431722544) (lf 981868287690473479) (lf 981868287690473479)))) (node (node (node (lf 581639) (lf 14227767307) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 981894681473007660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 909831587460890632) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 9150359763266782461976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9224227824150620029098) (lf 1035930175990972474) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181459491) (lf 134701985955872) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 738671707447132180) (lf 3408183) (lf 3408183))) (node (node (lf 84122774184073) (lf 109963646304314) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670170696942895236) (lf 954875278302806092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084363) (lf 1130534359763107882) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 8781397866791225835556) (lf 3359079) (lf 3359079))) (node (node (lf 88255274378863047984037892) (lf 109962705862696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730831) (lf 14630764634) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 1103512766159634536) (lf 8121147495) (lf 8121147495)) (node (lf 1277963) (lf 1071971072872398928) (lf 1277963) (lf 1277963))))) (node (node (node (node (lf 548875) (lf 9329164328) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 981896874993221672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933395) (lf 15435907174) (lf 5704933395) (lf 5704933395)) (node (lf 2056315) (lf 855766401699463176) (lf 2056315) (lf 2056315))) (node (node (lf 614411) (lf 15301959780) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 8412697176895033917484) (lf 12819226795) (lf 12819226795)) (node (lf 6241869901) (lf 1130493676355878932) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 8043735262827291246616) (lf 1543675923) (lf 1543675923)) (node (lf 21475368992) (lf 125357211287616) (lf 21475368992) (lf 21475368992)) (node (lf 128108474179749) (lf 134702523777060) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 8560172037099036901396) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 123158725361760) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 126457528238156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 16845832262) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 104465954029606) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 12482723851) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 119855223881768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51133264076869) (lf 137997836353544) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007277) (lf 828752500516749320) (lf 2007277) (lf 2007277))) (node (node (lf 7526974222789667537028) (lf 16643981323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 126455380754476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321423) (lf 1130494776001740822) (lf 15101321423) (lf 15101321423)) (node (lf 3260709) (lf 8560027917512914272268) (lf 3260709) (lf 3260709))) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624713411) (lf 1008922878186094676) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 1103478676869480486) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 747687700647411738) (lf 3424597) (lf 3424597))) (node (node (lf 10625756967207516225560) (lf 14228357204) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535388872717) (lf 9150593983432754987092) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 138003609010270) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441023) (lf 936839987864404006) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000343173) (lf 13690830859) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 136347898544168) (lf 26941055082509) (lf 26941055082509)) (node (lf 14899888278) (lf 1103492968507588616) (lf 14899888278) (lf 14899888278)) (node (lf 3252619) (lf 855777396815904776) (lf 3252619) (lf 3252619))) (node (node (lf 1302673) (lf 774702701744554008) (lf 1302673) (lf 1302673)) (node (lf 136902151184537) (lf 918836587021303866) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668560) (lf 138000118136858) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 675621313871790100) (lf 3211569) (lf 3211569))) (node (node (lf 711652314142883974) (lf 10469851176) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 117111747322053) (lf 1117018065336205412) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738601) (lf 1103509463195516966) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 1044928579017981984) (lf 3277151) (lf 3277151))) (node (node (lf 15235113123) (lf 1117018062383415396) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1008926171754922074) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 134703731114058) (lf 2056419) (lf 2056419)) (node (lf 83571944275992) (lf 114361961480272) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 1122313) (lf 1026940571136852058) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 109962706534444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133398278171) (lf 1130493675819008012) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 7822257240352062128152) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 136351925076026) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 16845881376) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 6494001592850987663380) (lf 3359035) (lf 3359035))) (node (node (lf 84122707067016) (lf 1008908581582143546) (lf 84122707067016) (lf 84122707067016)) (node (lf 1468229558381068294) (lf 8265123241897275113548) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 59930564976683) (lf 1130511270421233712) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 792723700276658212) (lf 3359083) (lf 3359083))) (node (node (lf 125355869642914) (lf 1026915279751708712) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 630578719320277000) (lf 974951) (lf 974951)) (node (lf 94567060045864) (lf 1071967774740168778) (lf 94567060045864) (lf 94567060045864))))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 112158642372648) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 1032298) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 747672307484540936) (lf 1007675) (lf 1007675))) (node (node (lf 1155085) (lf 15436144742) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 12839366271999406669900) (lf 134702523645972) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326231) (lf 666609716570521612) (lf 3326231) (lf 3326231))) (node (node (lf 5570224147) (lf 116558433779736) (lf 5570224147) (lf 5570224147)) (node (lf 141300197695665) (lf 12885770304) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074083391570215076) (lf 1103489671851704356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 101165136347158) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 981896879422521420) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 136353133035596) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833871) (lf 16443179096) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 936849888703545382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 15033172008) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544200349672429731908) (lf 1130494775062216712) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093884496544902529118) (lf 8560027915313891016712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 253969) (lf 1138814) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 136350985551916) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008928926708908190) (lf 138001058545686) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 8560036924712169029644) (lf 3260711) (lf 3260711))) (node (node (lf 117108257235077) (lf 10201415704) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 116561655349332) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 138001461329958) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 1044926379994693658) (lf 3178841) (lf 3178841))) (node (node (lf 1335331) (lf 1026940572277702746) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 125358553464916) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 134703328460868) (lf 974931) (lf 974931)) (node (lf 9060024331) (lf 104465954062378) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 11074117765) (lf 981901273039798283) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 7822284272944942678060) (lf 97318390292621) (lf 97318390292621)) (node (lf 135254830104726) (lf 134699301928968) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 855780695350837256) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 900814493674995736) (lf 1433739) (lf 1433739)) (node (lf 16644513944) (lf 8265123232001670463546) (lf 16644513944) (lf 16644513944)) (node (lf 17181712592) (lf 138001863180314) (lf 17181712592) (lf 17181712592)) (node (lf 3326257) (lf 747678904554356756) (lf 3326257) (lf 3326257))) (node (node (lf 48929945346069) (lf 864785696924631084) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111478853765) (lf 1638506) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608659657) (lf 138001058709546) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490145) (lf 107764488110112) (lf 3490145) (lf 3490145))) (node (node (lf 6778298403) (lf 126454307209318) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 1026940570264436826) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763)) (node (lf 83571944439832) (lf 107764488273988) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 9740061028098951421958) (lf 14630469639) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1433647) (lf 918828889097732140) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 1103478675124649996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 8560199052099731406856) (lf 3260685) (lf 3260685))) (node (node (lf 5435957257) (lf 918844285347528728) (lf 5435957257) (lf 5435957257)) (node (lf 12953559197) (lf 13423345728) (lf 12953559197) (lf 12953559197)) (node (lf 59930430972003) (lf 138002265882656) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 7674593213570546450452) (lf 3350935) (lf 3350935))) (node (node (lf 101165338624136) (lf 102265051398202) (lf 101165338624136) (lf 101165338624136)) (node (lf 114912455598217) (lf 9150566957436944203852) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609002) (lf 1130514568956166192) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3195245) (lf 101166076330020) (lf 3195245) (lf 3195245))) (node (node (lf 125355869642884) (lf 1116987273641295912) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912858317001) (lf 1117015860944126048) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929)) (node (lf 13422878760) (lf 8781650089261079969866) (lf 13422878760) (lf 13422878760)))))) (node (node (node (node (node (lf 90117) (lf 126453166161960) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 954868679756480552) (lf 6912598055) (lf 6912598055)) (node (lf 123709085524113) (lf 1035953267077333092) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956300009) (lf 675614712641273864) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 900799099506311300) (lf 15033171979) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 1103492968776024076) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 666609712812425228) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 109961364357144) (lf 11879456909) (lf 11879456909)) (node (lf 105565935583406) (lf 112163071557696) (lf 105565935583406) (lf 105565935583406)) (node (lf 13134568226422340206660) (lf 138004682096672) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522881) (lf 8560081965106489327636) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897410068490) (lf 1026926278626541632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1044949476249731208) (lf 123158993305676) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742765) (lf 1103509463866605616) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7453367401470543560740) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1138823) (lf 11543863340) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 14227767336) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569923) (lf 1103463281693196296) (lf 14698569923) (lf 14698569923)) (node (lf 208915397443676) (lf 792708304429383688) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 95118293082253) (lf 126453166358630) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605713) (lf 123156845821996) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825364451407) (lf 1103509461987557396) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326235) (lf 765688905285713932) (lf 3326235) (lf 3326235))) (node (node (lf 12013723795) (lf 981868288764755992) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119024) (lf 954875284611039308) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 1103496268921569316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 747680007421476886) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 13691486284) (lf 14966841503) (lf 14966841503)) (node (lf 981896882577490058) (lf 981901274113589332) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503516619794991923246) (lf 138001864179780) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 1044939578295517222) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409392645) (lf 126457260073062) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 125352782102568) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 134154714497220) (lf 138001058430984) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018049) (lf 855775197792616456) (lf 17249018049) (lf 17249018049))) (node (node (lf 647175) (lf 954848893110747160) (lf 647175) (lf 647175)) (node (lf 2523156) (lf 13423296570) (lf 2523156) (lf 2523156)) (node (lf 53332690018337) (lf 137998776336406) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 101164465717260) (lf 3162411) (lf 3162411))) (node (node (lf 954846693886673028) (lf 102265050841128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953940561512599404548) (lf 1026943873765376096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108013067185963174) (lf 1103492970520854566) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391835) (lf 1044925280483049504) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 1026943870812586080) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 136353669906516) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 138002668585030) (lf 2007267) (lf 2007267)) (node (lf 109961364430872) (lf 936849889374634032) (lf 109961364430872) (lf 109961364430872)))) (node (node (node (lf 73735) (lf 116557561544788) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549304248956297300) (lf 1130534357481406472) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3547567) (lf 101164197281800) (lf 3547567) (lf 3547567))) (node (node (lf 1433759) (lf 8486276976612030644248) (lf 1433759) (lf 1433759)) (node (lf 1414197357163397146) (lf 8412724206189379584058) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6913024067) (lf 137999715434528) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 6493992585651732906004) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233365) (lf 94568469839916) (lf 48930482233365) (lf 48930482233365)) (node (lf 125908377182341) (lf 8043735291414593568844) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080093896) (lf 1130514568553513002) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457381) (lf 828753601907441700) (lf 3457381) (lf 3457381))) (node (node (lf 3020201989) (lf 1278078) (lf 3020201989) (lf 3020201989)) (node (lf 7449862223) (lf 1117012562409242714) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 134705744511064) (lf 2007253) (lf 2007253)) (node (lf 126454307315814) (lf 1071967774337515594) (lf 126454307315814) (lf 126454307315814))))) (node (node (node (node (lf 548871) (lf 327691) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 125357748158504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 6272568599774962565128) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106507) (lf 1035953267949748324) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 1126021967331868874) (lf 1130534357749841932) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227925) (lf 6493920523659648335884) (lf 3227925) (lf 3227925))) (node (node (lf 14027202705) (lf 8412634115505134338072) (lf 14027202705) (lf 14027202705)) (node (lf 105015844126878) (lf 8412697187890150195264) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134568226422339960868) (lf 1130496975964553252) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3162439) (lf 1044936278552674324) (lf 3162439) (lf 3162439))) (node (node (lf 12617752716) (lf 105563586281536) (lf 12617752716) (lf 12617752716)) (node (lf 1663051) (lf 125358016593996) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 16845881528) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3252619) (lf 855780697364103206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 864793387331960843) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 119853881704488) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 134699301421064) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105589) (lf 1044909887320227848) (lf 2105589) (lf 2105589))) (node (node (lf 112710479093893) (lf 136348502524010) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681310224) (lf 125355869110316) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101321435) (lf 137998775877654) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 882782497342226444) (lf 3277089) (lf 3277089))) (node (node (lf 5704425491) (lf 123155503644696) (lf 5704425491) (lf 5704425491)) (node (lf 5033730115) (lf 112163608674380) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 1103509463061299236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 104463671689238) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293649) (lf 1008922875233304660) (lf 53330676293649) (lf 53330676293649)) (node (lf 59928820162635) (lf 8412724220483030745172) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040902830) (lf 138002669486160) (lf 16040902830) (lf 16040902830)) (node (lf 3359103) (lf 91265371258918) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 1035940073541779532) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8456585256) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967005335) (lf 1130511267736879112) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 8560036922513145774088) (lf 3195139) (lf 3195139))) (node (node (lf 81605370723245044590002182) (lf 10470227992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20804714534) (lf 8486421110491804434490) (lf 20804714534) (lf 20804714534)) (node (lf 12986944728738600517712) (lf 16844587034) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 675621310113693716) (lf 3326251) (lf 3326251))) (node (node (lf 10256524826167014998022) (lf 119857237147688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111747289283) (lf 1035953272043389028) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 134701315194918) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 91265370996768) (lf 3162463) (lf 3162463))) (node (node (lf 12013854883) (lf 123155772325984) (lf 12013854883) (lf 12013854883)) (node (lf 1062962225558880396) (lf 1008926170412744794) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 134705744511046) (lf 2023651) (lf 2023651)) (node (lf 1026904286984699928) (lf 1044939578966605872) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1122439) (lf 116557293273172) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1008916279237279788) (lf 130303739076749) (lf 130303739076749)) (node (lf 52233044189267) (lf 137998104739852) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227913) (lf 1044939576282251272) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 774702707247513624) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261234) (lf 126456320278586) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 138000520839200) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7453223277486374420500) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462613) (lf 918836589034569786) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670172895966150788) (lf 116561923440716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084331) (lf 134702523875376) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408231) (lf 828755800930730020) (lf 3408231) (lf 3408231))) (node (node (lf 125905692565667) (lf 954857684640038952) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 1117012562812010586) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 5460866824533992112136) (lf 991351) (lf 991351)) (node (lf 1278091) (lf 130854232637528) (lf 1278091) (lf 1278091))))) (node (node (node (node (lf 548883) (lf 837764092583575563) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 12470404363979179180050) (lf 136354877866086) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1040507) (lf 675614716802023432) (lf 1040507) (lf 1040507))) (node (node (lf 1155211) (lf 1117018060974129252) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 6510321749) (lf 1103473178103300116) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 666609715362562060) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 8265096191712208519192) (lf 1812111379) (lf 1812111379)) (node (lf 175926222913568) (lf 9150611986836148224064) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041039229124) (lf 138001058660388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 7674755343157132083220) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 1638556) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385855918090) (lf 13691076684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130307430383788) (lf 138002266783818) (lf 130307430383788) (lf 130307430383788)) (node (lf 3449251) (lf 882806693175001126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 12483387450) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1026943867054456872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076821) (lf 1103472077786349576) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007229) (lf 738665110377365512) (lf 2007229) (lf 2007229))) (node (node (lf 7527046280383705464964) (lf 16644137080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995961004) (lf 11543593004) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101321375) (lf 1130496975025029142) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 6494001588452941152268) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 9150611964845915668504) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 1026937276695609428) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 1130500274633703462) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473749) (lf 792723697592205338) (lf 3473749) (lf 3473749))) (node (node (lf 10625756967207516225552) (lf 1117009266290393172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 100344827939109294114947140) (lf 1008922873220038740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407076245678) (lf 134705745215592) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506559) (lf 8781695105466144456742) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074084997) (lf 13691347020) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 7527109346167288709164) (lf 59926672416805) (lf 59926672416805)) (node (lf 135254830104726) (lf 1130514566271811592) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260675) (lf 765686708141637640) (lf 3260675) (lf 3260675))) (node (node (lf 1433745) (lf 1026904284635398168) (lf 1433745) (lf 1433745)) (node (lf 12886417560) (lf 8265096210403906191418) (lf 12886417560) (lf 12886417560)) (node (lf 15101313232) (lf 138000520839194) (lf 15101313232) (lf 15101313232)) (node (lf 3244337) (lf 738671705165348884) (lf 3244337) (lf 3244337))) (node (node (lf 1253401) (lf 1277992) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 125357748371556) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621353597059760168) (lf 1130534359494672422) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3318163) (lf 882802288551657504) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 125354795581540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1026940568922259546) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403)) (node (lf 83572212711448) (lf 12752191576) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 79790579942186610048679940) (lf 1035947770391609434) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488486540) (lf 7822338316140471222316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133398212635) (lf 1103473177566429196) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 8560172030501967134728) (lf 3178765) (lf 3178765))) (node (node (lf 5435957261) (lf 8043618169236979400728) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 12483280954) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 16442245152) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803))) (node (node (lf 101165338640532) (lf 1026922980091658298) (lf 101165338640532) (lf 101165338640532)) (node (lf 1468229558850871302) (lf 8412697194487219961932) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61030076801099) (lf 134701986136112) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 8560081973902582349860) (lf 3391851) (lf 3391851))) (node (node (lf 1026915284114751620) (lf 1035922479140667432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502292496) (lf 126458870415456) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 8559919828922833928200) (lf 16712130791) (lf 16712130791)) (node (lf 94560953106443) (lf 130854635290712) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 1138821) (lf 1035922481624170540) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 981901273039798312) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916691) (lf 136347898544234) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 792708304429334536) (lf 2056411) (lf 2056411))) (node (node (lf 9887652990688889487364) (lf 15435874315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 981879285223211052) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 138001058529300) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 5570256915) (lf 954846692342661144) (lf 5570256915) (lf 5570256915)) (node (lf 869299194305118384) (lf 105561572851776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 134701180829732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260747) (lf 82469277925398) (lf 3260747) (lf 3260747))) (node (node (lf 6375596059) (lf 1008918477186793548) (lf 6375596059) (lf 6375596059)) (node (lf 981897982156300482) (lf 13691240524) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438324303) (lf 138003608961118) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 101166210547750) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 12885426187) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 123153758814248) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544200349672429731860) (lf 1130496974085505032) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1720444884832141422) (lf 8781388844198808289288) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 647185) (lf 136348502573176) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 11543756844) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 134702926315542) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 828755799320117260) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670533) (lf 83571340296216) (lf 117108525670533) (lf 117108525670533)) (node (lf 1017928978064244931) (lf 1026940575230492762) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805726941351) (lf 1103489671985922086) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227993) (lf 114361557975066) (lf 3227993) (lf 3227993))) (node (node (lf 2617548835) (lf 1035947771532460122) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 1026937271729553492) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1130531062973005892) (lf 811091) (lf 811091)) (node (lf 83571943735320) (lf 101166478983210) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 13221601413) (lf 1026937272333533268) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 8043645201829859950636) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769429) (lf 137997836812296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 792708307113869320) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 7822194189957278826520) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 8486484160886587736122) (lf 136352328261784) (lf 136352328261784)) (node (lf 1859683) (lf 16844898330) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 101165002129428) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768329) (lf 109962706780204) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571875973) (lf 136352864600170) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 138001461362730) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 114361557975072) (lf 3514795) (lf 3514795))) (node (node (lf 3020234789) (lf 1278058) (lf 3020234789) (lf 3020234789)) (node (lf 6375989323) (lf 1035947768177016922) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 134704133767248) (lf 1728691) (lf 1728691)) (node (lf 10470121512) (lf 12348751942) (lf 10470121512) (lf 10470121512)))) (node (node (node (lf 110511187370117) (lf 14630469643) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719403) (lf 112161729380396) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961290) (lf 1130500272888872972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 1044909887320686600) (lf 3162383) (lf 3162383))) (node (node (lf 3288604689) (lf 981894680130830360) (lf 3288604689) (lf 3288604689)) (node (lf 12684992669) (lf 1117002671636545600) (lf 12684992669) (lf 12684992669)) (node (lf 59930162520133) (lf 138002668584992) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 747678907909849108) (lf 3375425) (lf 3375425))) (node (node (lf 50031738740763) (lf 918839887569453120) (lf 50031738740763) (lf 50031738740763)) (node (lf 128106595131529) (lf 981896877409255500) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288167125515646877738) (lf 1103496269726875696) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 999900283352629284) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 94566456066088) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 123153758896224) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264484952) (lf 6124985639985762959368) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 13422911528) (lf 8781695125257353756746) (lf 13422911528) (lf 13422911528)))))) (node (node (node (node (node (lf 155653) (lf 9329000488) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1008911876090232872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 941365585509941392) (lf 15301689444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 675614713043927048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 900803497552822404) (lf 15033524320) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 137453853434066) (lf 134699570364428) (lf 137453853434066) (lf 137453853434066)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 7822338305145354944536) (lf 14026940557) (lf 14026940557)) (node (lf 105565935583390) (lf 8043735284817523802176) (lf 105565935583390) (lf 105565935583390)) (node (lf 13134568226422340206628) (lf 1103473179177041956) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3547567) (lf 101165002440724) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 1035933477881299008) (lf 103914386137229) (lf 103914386137229)) (node (lf 127556839309448) (lf 9150593979034708475980) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693645) (lf 1103512762401538096) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 8560172045895129923620) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 116556688949288) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569875) (lf 1130484879457419272) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 101164196823048) (lf 2105595) (lf 2105595))) (node (node (lf 112710479126669) (lf 868359) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416572945) (lf 9150593961442522431532) (lf 35737416572945) (lf 35737416572945)) (node (lf 69825364451359) (lf 1130531059751780372) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 76970511777804) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 119856968712216) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620096901296) (lf 981896882375311436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 65428391780423) (lf 134701180977188) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 792716003695263766) (lf 3211601) (lf 3211601))) (node (node (lf 122058542669974) (lf 1117004868243882060) (lf 122058542669974) (lf 122058542669974)) (node (lf 981897982089117834) (lf 119860995244116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538449985582) (lf 16443228230) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473789) (lf 1071961176059789350) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483134469) (lf 1638535) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 15435874344) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 134154714497172) (lf 134702926200840) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248821441) (lf 747672309632122888) (lf 17248821441) (lf 17248821441))) (node (node (lf 385055) (lf 1008892088639291416) (lf 385055) (lf 385055)) (node (lf 20669825044) (lf 7822338323837052616762) (lf 20669825044) (lf 20669825044)) (node (lf 53332689952801) (lf 1130525562327777302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 882782497476739084) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 105563585773608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 112713432342723) (lf 123158724952160) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365787996326) (lf 1130514568285077542) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440987) (lf 792724797103849504) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 123155772162144) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697860) (lf 14228111444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007251) (lf 16442392646) (lf 2007251) (lf 2007251)) (node (lf 918817895927611416) (lf 101166881636400) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 918844286689706028) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549291054346960920) (lf 1103463281961631756) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3383707) (lf 1044936277747367944) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 774702705905336344) (lf 1695903) (lf 1695903)) (node (lf 105016045559979) (lf 123157785346106) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024035) (lf 137999849668640) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 828752501322055700) (lf 3522869) (lf 3522869))) (node (node (lf 48929945329673) (lf 11544002604) (lf 48929945329673) (lf 48929945329673)) (node (lf 7822338331541218279556) (lf 8265096220299510841420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080077512) (lf 1130525563669954602) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506533) (lf 747687704002871332) (lf 3506533) (lf 3506533))) (node (node (lf 6778363941) (lf 136349911859320) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 119855224012890) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 134706147213400) (lf 2023543) (lf 2023543)) (node (lf 10469851143) (lf 114361558040656) (lf 10469851143) (lf 10469851143))))) (node (node (node (node (lf 155659) (lf 1138728) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 126457259802664) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 15301853284) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521933496) (lf 6493929528659879837704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 221195) (lf 15301927012) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 954857687458938924) (lf 16040468655) (lf 16040468655)) (node (lf 6510321755) (lf 137998641659924) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 828743704692031500) (lf 3277077) (lf 3277077))) (node (node (lf 936845489248239752) (lf 112160387203096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1103478676735262756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591))) (node (node (lf 103364630315148) (lf 112163609083980) (lf 103364630315148) (lf 103364630315148)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 134703329247300) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 792724799788285990) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 102263641948218) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 14630469672) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995624981) (lf 137997836304392) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105581) (lf 6125057697579801018376) (lf 2105581) (lf 2105581))) (node (node (lf 112711552966797) (lf 136348770959466) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025195727) (lf 1103472078725873686) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 1044912086343483404) (lf 3326241) (lf 3326241))) (node (node (lf 5704458261) (lf 1008889887871205400) (lf 5704458261) (lf 5704458261)) (node (lf 5570601027) (lf 13691846732) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118569510) (lf 1130534359360454692) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277139) (lf 8560172038198548529174) (lf 3277139) (lf 3277139))) (node (node (lf 10625612834976808763408) (lf 1026937273742819412) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535388921869) (lf 8486511196778003169364) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 16443228248) (lf 131407076245678) (lf 131407076245678)) (node (lf 3383707) (lf 8560199068592405823526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 13690830855) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577716375) (lf 134699301781512) (lf 16577716375) (lf 16577716375)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847))) (node (node (lf 1187979) (lf 1116978479696379928) (lf 1187979) (lf 1187979)) (node (lf 20804714518) (lf 918836585679126586) (lf 20804714518) (lf 20804714518)) (node (lf 12986944728738600517664) (lf 137999715434522) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 6051207677487115059220) (lf 3457325) (lf 3457325))) (node (node (lf 10268893331) (lf 123155772080168) (lf 10268893331) (lf 10268893331)) (node (lf 125907840311491) (lf 125357748207716) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 137999850078246) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211615) (lf 1044926379994693664) (lf 3211615) (lf 3211615))) (node (node (lf 15235080355) (lf 1035953269090599012) (lf 15235080355) (lf 15235080355)) (node (lf 1062963875027648652) (lf 123159932829786) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023635) (lf 138004682096710) (lf 2023635) (lf 2023635)) (node (lf 1026904287253135384) (lf 12752191558) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1237127) (lf 1008926169741606919) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 109962706370604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52233044189259) (lf 137998104789004) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260681) (lf 1071961174046523400) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 900822190256504856) (lf 1140957193) (lf 1140957193)) (node (lf 1126004373065261226) (lf 12483117114) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15369789635) (lf 16443179040) (lf 15369789635) (lf 15369789635)) (node (lf 3473719) (lf 7674584206371291693076) (lf 3473719) (lf 3473719))) (node (node (lf 101715094462601) (lf 954865386053599290) (lf 101715094462601) (lf 101715094462601)) (node (lf 1468216364241534982) (lf 9150539935839179931724) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 59930565173323) (lf 138001461411888) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457383) (lf 8560054952304818077732) (lf 3457383) (lf 3457383))) (node (node (lf 125905692565637) (lf 981879282806915112) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 6124949611188743929864) (lf 8523800679) (lf 8523800679)) (node (lf 136349911965816) (lf 1044957171689521246) (lf 136349911965816) (lf 136349911965816))))) (node (node (node (node (lf 548899) (lf 981879282806915079) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 15436071014) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 8559964864919107715080) (lf 1007723) (lf 1007723))) (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 981879283881033772) (lf 12819226791) (lf 12819226791)) (node (lf 6510321741) (lf 1130496974890811412) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 5570207763) (lf 8412670144302153367576) (lf 5570207763) (lf 5570207763)) (node (lf 106115691421873) (lf 1026926276613275712) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041039229092) (lf 134702926430244) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 8781695095570539806740) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 13423050878) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 1117004865827848268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 134704134553680) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 101166210400294) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 102263037575179) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 1035951066443415592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1130493675550572552) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 7453223270889304653832) (lf 1941693) (lf 1941693))) (node (node (lf 7527046286980976582794) (lf 1106046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 1116987273641803820) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967070927) (lf 1130500273559961622) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 828753600296828940) (lf 3211559) (lf 3211559))) (node (node (lf 86321931657349) (lf 1026904286380720152) (lf 86321931657349) (lf 86321931657349)) (node (lf 15235326147) (lf 116561655185492) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 134702523793446) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 882795691481792538) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972919787536) (lf 116558702559316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 100344827885064449117683724) (lf 8486529211176512684116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1007735) (lf 138004280098920) (lf 1007735) (lf 1007735)) (node (lf 3539327) (lf 828759099868315690) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221568645) (lf 1117004866834595916) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 837764095804915756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16510501014) (lf 1103496267042521096) (lf 16510501014) (lf 16510501014)) (node (lf 3285391) (lf 765686709349597192) (lf 3285391) (lf 3285391))) (node (node (lf 1695889) (lf 10200875032) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 116560715481146) (lf 16644571321) (lf 16644571321)) (node (lf 17181712606) (lf 16845832218) (lf 17181712606) (lf 17181712606)) (node (lf 3260721) (lf 909808493555564564) (lf 3260721) (lf 3260721))) (node (node (lf 18143619768341) (lf 136349911810088) (lf 18143619768341) (lf 18143619768341)) (node (lf 112713432342661) (lf 126457259835494) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361843598311464) (lf 1103478677137915946) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3408225) (lf 1044931877552914464) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 126454307045478) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 125358956118106) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 1103509465611436106) (lf 2056371) (lf 2056371)) (node (lf 10201653272) (lf 130854635896942) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 9739988966106397196292) (lf 119855827992666) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909905947) (lf 1130494775330652172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 1044909887320539144) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 8264979098121896673304) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 954873085050912832) (lf 12685107357) (lf 12685107357)) (node (lf 1035953273856082082) (lf 16844898336) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 7231871355800711905300) (lf 3440955) (lf 3440955))) (node (node (lf 828746454143238280) (lf 102265051234362) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736546106338197510) (lf 981896876067078220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 138000521019440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 104465954013220) (lf 3441003) (lf 3441003))) (node (node (lf 125355399856260) (lf 94565113888808) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513254010252525584) (lf 9150621011627589025888) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2040055) (lf 5534689829625983565832) (lf 2040055) (lf 2040055)) (node (lf 94567328481320) (lf 1044946171204288582) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1204357) (lf 11543085063) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1008922871206674472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794259) (lf 16644030584) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 909801896485797896) (lf 2056379) (lf 2056379))) (node (node (lf 9887797105876965343236) (lf 15436177510) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622125) (lf 8412724198492798189612) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701915) (lf 1130514567077117972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 8265123213309972791320) (lf 10134659219) (lf 10134659219)) (node (lf 9445602264933595545776) (lf 136352327729216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 137999715713060) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 828752501456273430) (lf 3342667) (lf 3342667))) (node (node (lf 6375596055) (lf 1026932875696308300) (lf 6375596055) (lf 6375596055)) (node (lf 8043708269824413548682) (lf 1117004866230616140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324271) (lf 134705745166440) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375485) (lf 999900283486847014) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409359877) (lf 1116998269764829248) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 125351439925288) (lf 102816082649251) (lf 102816082649251)) (node (lf 12544200348022960848916) (lf 1103478674856214536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1720444884832141406) (lf 6272640657369000624136) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 253963) (lf 136348771008632) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 1116987274044571692) (lf 12550824083) (lf 12550824083)) (node (lf 53332690051161) (lf 138001461198870) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326247) (lf 8560054939110678544396) (lf 3326247) (lf 3326247))) (node (node (lf 702645114753925252) (lf 136349643374616) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1613893) (lf 14631370842) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996386) (lf 1130511269750145062) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3277145) (lf 111056580591642) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 119857237278810) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 126458065109076) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666398940256026706) (lf 1103512763743715396) (lf 1666398940256026706) (lf 1666398940256026706)) (node (lf 774702707851493400) (lf 909831589742592042) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 11074183301) (lf 1026937272601968724) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8265006130714777223212) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 1130525561388253192) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 8560081958509419560968) (lf 3416479) (lf 3416479))) (node (node (lf 1302663) (lf 8043555118842196099096) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 981886980462428218) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 138002265882650) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 81369766297620) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233367) (lf 918828892453175340) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377247941) (lf 16644636792) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 1103489672254357546) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375461) (lf 12348751904) (lf 3375461) (lf 3375461))) (node (node (lf 55528357437477) (lf 136349911810154) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 126458467762266) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 138002668650576) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94568470077484) (lf 127555697705030) (lf 94568470077484) (lf 94568470077484)))) (node (node (node (lf 110511187435657) (lf 14630871130) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357961242) (lf 138001461116940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 8781695088973470040072) (lf 3211535) (lf 3211535))) (node (node (lf 5436088337) (lf 1026930676404617240) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405487) (lf 7822338327135587500096) (lf 106115691405487) (lf 106115691405487)) (node (lf 59930162520101) (lf 16845045792) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408193) (lf 8560036929110215540756) (lf 3408193) (lf 3408193))) (node (node (lf 50031738707987) (lf 954868684588482624) (lf 50031738707987) (lf 50031738707987)) (node (lf 128107132035209) (lf 8412724216084984234060) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 1130517867491098672) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 1044936279626416164) (lf 3309935) (lf 3309935))) (node (node (lf 2751782947) (lf 1035930175722176552) (lf 2751782947) (lf 2751782947)) (node (lf 123709085573321) (lf 136354475212896) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 6493920521460625080328) (lf 206716307161192) (lf 206716307161192)) (lf 116557292929064))))) (node (node (node (node (node (lf 286725) (lf 327687) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 105560230330408) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229322190992) (lf 1117018059967381604) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 6051207670890045292552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 900803498022609030) (lf 123154363039840) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702699) (lf 954857686116761644) (lf 11879702699) (lf 11879702699)) (node (lf 137453853434058) (lf 1103509461450686476) (lf 137453853434058) (lf 137453853434058)) (node (lf 3178773) (lf 6124985642184786214924) (lf 3178773) (lf 3178773))) (node (node (lf 11879456905) (lf 8043699234030272217112) (lf 11879456905) (lf 11879456905)) (node (lf 864796144299262110) (lf 8265096213702441074752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134550210374361710628) (lf 747687706351681572) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195205) (lf 936849887495585812) (lf 3195205) (lf 3195205))) (node (node (lf 10537304204) (lf 105563586117696) (lf 10537304204) (lf 10537304204)) (node (lf 127557309112456) (lf 1008918475173527628) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315693613) (lf 1130534360165761072) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 828755801064947750) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331929636) (lf 1008926169741606952) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 882780298318970888) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 868363) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 1008900882987483180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12913153249393756454942) (lf 1130534358286712852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 909804095509053452) (lf 3211553) (lf 3211553))) (node (node (lf 945853788350218387) (lf 981868290106933272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1597507) (lf 1008918480139583564) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 936849887629803542) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293663) (lf 112160656048204) (lf 53330676293663) (lf 53330676293663)) (node (lf 1679437) (lf 9150566961834990714964) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 16845881414) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506557) (lf 882796792335859750) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630618117) (lf 136352864723064) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 868392) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098995421161226388) (lf 138001461084168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303889002688) (lf 7453232278088559411208) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 647199) (lf 1026906487148806168) (lf 647199) (lf 647199)) (node (lf 20669825044) (lf 8265060181606887161914) (lf 20669825044) (lf 20669825044)) (node (lf 53332555800609) (lf 1103509462121775126) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244331) (lf 7453367388276404027404) (lf 3244331) (lf 3244331))) (node (node (lf 954848893111279748) (lf 112160655638568) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 117111478853827) (lf 15034024032) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 1103496269055787046) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 101166210138144) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 15033663584) (lf 15235063971) (lf 15235063971)) (node (lf 936861435992506508) (lf 1117009264277127252) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 134705073340486) (lf 2007219) (lf 2007219)) (node (lf 954846692946640920) (lf 999900284157935664) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 954873083708735532) (lf 130304007577741) (lf 130304007577741)) (node (lf 1549304248956297240) (lf 666609718919331852) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3178761) (lf 104462732017672) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 94568200896536) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 125356808634426) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181459523) (lf 138000118136864) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 7231862348601457147924) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233353) (lf 1116987276057837612) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030211084387) (lf 1103509463463952426) (lf 61030211084387) (lf 61030211084387)) (node (lf 3539301) (lf 8560036937906308562980) (lf 3539301) (lf 3539301))) (node (node (lf 6778298373) (lf 837764092583575592) (lf 6778298373) (lf 6778298373)) (node (lf 14966989007) (lf 136354072559706) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 1130534363252768862) (lf 8523817079) (lf 8523817079)) (node (lf 1278087) (lf 1044949475108126800) (lf 1278087) (lf 1278087))))) (node (node (node (node (lf 286731) (lf 136348770959400) (lf 286731) (lf 286731)) (node (lf 126455515504774) (lf 1638440) (lf 126455515504774) (lf 126455515504774)) (node (lf 5704933443) (lf 1117018060370149476) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410180968632) (lf 828744803935240200) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 352267) (lf 15301640203) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 1103472078591655956) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 855765302456254476) (lf 3162391) (lf 3162391))) (node (node (lf 1204243) (lf 9150503878454858579992) (lf 1204243) (lf 1204243)) (node (lf 21475369008) (lf 123158187999296) (lf 21475369008) (lf 21475369008)) (node (lf 130307766132933) (lf 1130500274499485732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 7674728321559367811092) (lf 3227975) (lf 3227975))) (node (node (lf 103364630315148) (lf 119860190478426) (lf 103364630315148) (lf 103364630315148)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 16443179078) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 8560081975002093977638) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 102263910383674) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 1117012562409111592) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 134699301470216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 6493992579054663139336) (lf 2105533) (lf 2105533))) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1026915281496997932) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025195679) (lf 1130493676490096662) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 828752500785184780) (lf 3227941) (lf 3227941))) (node (node (lf 10182981044251920580612) (lf 1026904285038542872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033746499) (lf 981901280421822548) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1130496976098770982) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 111055640723482) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884619280) (lf 1035944472997576788) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040706222) (lf 16845881432) (lf 16040706222) (lf 16040706222)) (node (lf 3408255) (lf 8781559997477323096102) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9463472261) (lf 13691314252) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1032232) (lf 24741897609229) (lf 24741897609229)) (node (lf 16510599378) (lf 137997836664840) (lf 16510599378) (lf 16510599378)) (node (lf 3227907) (lf 6494019600652427411464) (lf 3227907) (lf 3227907))) (node (node (lf 1187975) (lf 85772108546072) (lf 1187975) (lf 1187975)) (node (lf 170432221462550) (lf 112162668904506) (lf 170432221462550) (lf 170432221462550)) (node (lf 141302345490641) (lf 137999849668634) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 6124994653782087483412) (lf 3178801) (lf 3178801))) (node (node (lf 10671562903) (lf 125354795368488) (lf 10671562903) (lf 10671562903)) (node (lf 125908377182403) (lf 15302459492) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 1130525563401519142) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244383) (lf 882798990016725024) (lf 3244383) (lf 3244383))) (node (node (lf 12013887651) (lf 15302099044) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130517869235929162) (lf 2023603) (lf 2023603)) (node (lf 1035911486239457304) (lf 111063426596938) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1368199) (lf 1026940570868416602) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 13423181868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133398278219) (lf 1103472078054785036) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293449) (lf 882780298453483528) (lf 3293449) (lf 3293449))) (node (node (lf 2214731789) (lf 7527109335172172431384) (lf 2214731789) (lf 2214731789)) (node (lf 1126003273486450858) (lf 102263037968442) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15369789603) (lf 16845832224) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 738671708655091732) (lf 3522871) (lf 3522871))) (node (node (lf 101715094446217) (lf 981886983817871418) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736546106338197510) (lf 954875279644983372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930565173291) (lf 1103489672657010736) (lf 59930565173291) (lf 59930565173291)) (node (lf 3309929) (lf 828759099465662500) (lf 3309929) (lf 3309929))) (node (node (lf 94569074278532) (lf 1008900880973791272) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 125359358771296) (lf 16040845519) (lf 16040845519)) (node (lf 1040503) (lf 6493884492663606050824) (lf 1040503) (lf 1040503)) (node (lf 94560953106439) (lf 1071984267011932264) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883591462956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1117004865827602472) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698586323) (lf 16643981418) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 738665108095582216) (lf 1007707) (lf 1007707))) (node (node (lf 1663115) (lf 126453166194790) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 119858310889516) (lf 16040452263) (lf 16040452263)) (node (lf 6241820749) (lf 1103478675661520916) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 954846691000483864) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 126456722931776) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003056068993060733092) (lf 138001461313572) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195211) (lf 82469277876246) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 954875281658249292) (lf 6375612447) (lf 6375612447)) (node (lf 120410416455883) (lf 112158642618444) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 138002669437008) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 909828290939273254) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 123152416636968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 1103473177297993736) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058959936815292) (lf 738665111585325064) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 7527046286980775231620) (lf 1032203) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995960976) (lf 94566456573996) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967070879) (lf 134702523662358) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 747674509863337996) (lf 3227943) (lf 3227943))) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (node (lf 14161633475) (lf 14228717652) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 138001058676774) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539285) (lf 101166210138138) (lf 3539285) (lf 3539285))) (node (node (lf 10625756967207516176400) (lf 1008926173768187994) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 100344827939109294114897932) (lf 1026937270387376212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974947) (lf 138004682752110) (lf 974947) (lf 974947)) (node (lf 10470121479) (lf 8560081977201117233194) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 10000375941) (lf 1117004867103031372) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 16510599318) (lf 1130517864806744072) (lf 16510599318) (lf 16510599318)) (node (lf 3293443) (lf 828759097586614280) (lf 3293443) (lf 3293443))) (node (node (lf 1302667) (lf 7084324427007554584600) (lf 1302667) (lf 1302667)) (node (lf 136352328261784) (lf 954865384040333370) (lf 136352328261784) (lf 136352328261784)) (node (lf 140752589668560) (lf 16845881370) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309873) (lf 738671705165398036) (lf 3309873) (lf 3309873))) (node (node (lf 13745439023113) (lf 10470015016) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377215173) (lf 15436677222) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 1130500274902138922) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 12752191520) (lf 3440993) (lf 3440993))) (node (node (lf 2751766563) (lf 15436316774) (lf 2751766563) (lf 2751766563)) (node (lf 7449747535) (lf 9150612001129799385178) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1103512764146368586) (lf 1859795) (lf 1859795)) (node (lf 1116976279532273688) (lf 936856486981271620) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9740061023700435124228) (lf 119856096428122) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 8412634126500250615852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232909840411) (lf 1130496974353940492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 1071931485487415304) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (node (lf 12953559213) (lf 1008916280579457088) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 134703730999328) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 747678906701889556) (lf 3522875) (lf 3522875))) (node (node (lf 101165338640520) (lf 12483526714) (lf 101165338640520) (lf 101165338640520)) (node (lf 128107132035269) (lf 119860458373196) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261609034) (lf 1103492971191943216) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457387) (lf 936849888569327652) (lf 3457387) (lf 3457387))) (node (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1513262256791076880) (lf 15033253984) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023655) (lf 666607513789169672) (lf 2023655) (lf 2023655)) (node (lf 102258474024971) (lf 1071967769371164742) (lf 102258474024971) (lf 102258474024971))))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1026937269984591912) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 1103458883646619656) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 74772696481800) (lf 1007725) (lf 1007725))) (node (node (lf 81000834017446539126980612) (lf 1117019160754192486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 8486511174787770613804) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825498701903) (lf 134700107235348) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))) (node (node (lf 12013707411) (lf 8412697165899917639704) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231151800) (lf 12885934144) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 1103492970386636836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 738672808166719510) (lf 3391821) (lf 3391821))) (node (node (lf 12819095703) (lf 1035940074951065676) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 8265123246295321624660) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438291535) (lf 134706147819630) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391869) (lf 1044936279760633894) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483101701) (lf 116561655423060) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 15301640232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544200349672429617172) (lf 1130500272620437512) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720444884832075870) (lf 6494001586253917896712) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 385035) (lf 85772107841560) (lf 385035) (lf 385035)) (node (lf 102266595197074) (lf 105565599039546) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690051105) (lf 1130514567211335702) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457321) (lf 8560081960708442816524) (lf 3457321) (lf 3457321))) (node (node (lf 7822122132367603810436) (lf 10201579544) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55531042086981) (lf 1117012567778066522) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 134701315047462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 101166075904032) (lf 3342681) (lf 3342681))) (node (node (lf 2886000675) (lf 14631010394) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 14227947604) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 134703730999366) (lf 2023669) (lf 2023669)) (node (lf 774702708119928856) (lf 1071961176328224810) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 13221666949) (lf 1035944471588290644) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 8412580083304722071596) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426865689) (lf 1103509461182251016) (lf 66526426865689) (lf 66526426865689)) (node (lf 3449251) (lf 104465953783816) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 8264916047727113371672) (lf 1433735) (lf 1433735)) (node (lf 172631513325610) (lf 119859250413626) (lf 172631513325610) (lf 172631513325610)) (node (lf 7181475939) (lf 138004682096666) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346057) (lf 981879287236476972) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 1638526) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093924) (lf 134701583482922) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 1044942872669356064) (lf 3391845) (lf 3391845))) (node (node (lf 2751766533) (lf 10470015082) (lf 2751766533) (lf 2751766533)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1103509466014089296) (lf 2040053) (lf 2040053)) (node (lf 94568470110252) (lf 130854232637510) (lf 94568470110252) (lf 94568470110252)))) (node (node (node (lf 684626317392527492) (lf 1117012563684425818) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449485359) (lf 918828890439909420) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825608357357895706) (lf 134699570216972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 109961364193304) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405471) (lf 8043699256020504772672) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930430971941) (lf 138003608223776) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 6494019607249497178132) (lf 3440961) (lf 3440961))) (node (node (lf 10404224882845061103626) (lf 981890282352754752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 127557309112516) (lf 8486511192379956658252) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742821) (lf 134701986283568) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 1071961175925571620) (lf 3342703) (lf 3342703))) (node (node (lf 3154452519) (lf 102261695397928) (lf 3154452519) (lf 3154452519)) (node (lf 123709085556937) (lf 15033417824) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161176) (lf 666607517547266056) (lf 206716307161176) (lf 206716307161176)) (lf 125353386082344))))))
set_option maxRecDepth 524288 in
private def p32689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a86fc21918c601fc0a990e6a1b70a5418549e793ce340a867c55903e9279e87180df052a354c86d8c6321fe054c0338c8b0fde09946c380fb219e187418190df061a05b40d68cc90d4a279c881c6490d1e052a86dcc8b0fde09746b490e3052a354c06f82651b0e09ec30e8303061a436a87fcc8b00b242ec03f50f38f321aca653c06b00fd322e64580d72205322e64587ef21fa340c077828b011618a431390ff1ad209d4879910301ba068c0cf8de71992337c882815302b60554653510580ca430c86790e701960a041048d52a2071fbc87e828b0c3a440a653cca718c6017483450f38fde43f4145861d21e6440e8688306a1e7322c3f78d0319be43fc6b486290c4e09d40e08d530502019c01a80ef219e022c30d80e50346067c1d28de719923764861811708ee43ca880c79b0d3943fe64587ef21fa340c07790cf0516022c124861d0c36095c1238d2d006a011466f809b0ce6192434d90ff060e03940d1819f074a379c6648dd9022e11dc0c050ff8fde434487ec6290c4e18741398277012a0a4487dc1c3048d43e63cc870aa1ef032c33f90f58ca21c3c1b650f38302032c34e871b8f3619f232ac1810d3a1a8432686550cfa1c6c065800b071d1fbe3f78da0a1e31a843bd871aa1df1a940d750e7822e019487350ed8d661e6435250e1835a032c86486a4a1bf18a4312861d06060c2c14583248fdf431c6b4861d0fde01ac06e80df18c60c1c18b8d0321da361a3f7c61d21c21fbc6c38317060e034415847efa18e35a43f7824b1a5a093464590e11a06437c63190ed80c603ec867827b011e438c0d1819f1bce332466f90c302b643ae08b90e98196439e33f90e58ca21a4c0a550e38c3a0c2a86fc059012618a408090df015d43863f790c71ad218a430e80d301b2038c13c82950516354c6c3824b049a34b46458059015e0c0c1868d0321b6318c86fc07f21bb05bc0c450dba1b6054c0b0815b194e332408e8150a1b7086407d90cf035a1aac32a86d5055543660b7807ea1ab1a543bd86b8a17b1a9c857c79b0d111fbe85e861d06161fbc85782950516354c6c3821303e234b2869c7ad0f05434618b8da0a18f187404a90d0a09f0eec1d049e7822e337a3fac097209d1fc632c86ba8fdf174c2e487f10fde068c22c47ef8c3a1fbc18147f38f5e1dce3d087728fdf368418689f50c3a279c3fa90d31ad208bc3f787f303f20c5c6818d8701f643341e790c68fe31fc43148625033e25040c58189023a435486c832502d6054286cc28b02060ad286bc6bb0196196434150d58c3a0c0a869c61d21a30a4412141f9a19e340a0f8c1f1003e07e2867c19319bd42be86090aea19b0a9c865c0cb0d9e43263cc867aa18f186c07d82a70d9e1b5432486550cf61aac06590c31bce12e4862c4bb0365430e1ef8dcca183187406e80df061542be85d90bf052a0a2c6a98d8713ee08646318da1215e01fc0b68304a17f187418590bd8346067c81cc5d3207142ee30e90b981a2034c18550b780de42d614a90b383820822042c06b010942c603782950382082a857c6270ba2170402980550a3142b6010803503dd40ce02a9032a15718ec332c7ab0cca1e763ce8622a013179c80443058ba6172422a4303860a038c18146ef8bc60d4422146638cc61bba854c2e10de21bcc332865d0db61e3437482c10bfa085c1655087a10e1bc2853c5e30c1542960e581cd0bb9428e17c80a4a143177c2ad8608a13f10ec330c7350bfe19843ca509d8bce422a840d0810de1426e3c786dd8f421b7232fc7910cbe1bfc1875099a0a600da84bc6650df542562f7863ca12706a4188509186220b34847c6fb0dcf1eb4373508d8bc6105409b8444a117184c31e46df8dbe0c4432f86fea1131eac843c7ad0db5421616190558c46415436f508384020b2a3c3c7870b791cc63c987308e831eb43a050818f5a1e3283fc65f0dd60b3283ec61d05d60bb415d8240a0f71e4c36f5079806200cc27a40a5814a062a83bc291047d41d61478240a0e716341ae83c4a0e31e443c98756a0df17bc16541c5838a070c831506d85d6418c04a81c305220902835c1c304b608fa834c06b020e01fa833cb8b1732152c5c8460f8c82183a832c13d006207d2177c61d05e60bba831c61d05dd418606880d5097118362fa860ca0bf0bdc31b505d8e22416e3bd8694a0b3036c0708036a0af188c3b090558f261e8a829c1c5038e1772828c09718ba413e1f583a4a09b17d4304504b87de03a2824c5cb0bae114a823c6430c1d41162f9860c8e971e643a5504380d60df404150418bbe183a81fc06b020e020a81ec06b06f6020a81dc7990e4540e62e4845288af115c2e68450a06f189426c44cf899e18da81ac3e70812034425c502f812e0cc4817503380d604241bc8082a06301ac0848379010140be1dc83e5073940b6311830f0f3e1e8437e502b8f4640a632f86df0581409e2f584610bfd40962c885d30b8a408e17d8636a0430be431b501f8922185c1c68581203b11ec311874120371eb43ce5019839208fa80bc5fd0a0a40563c7875f8f421d7a809c5910c6d404630b8491071a1202807c121031140361fe840301d1402e2f386130a86151c2a48595201317f431d90078f1a40163d687aaa00717ac2ff50018832106c01b4fff8b06291a16fc61905bd3ff60e4828f0421) (ReplayFast.packedGroup 6 0xfa40745143833e0c2a8a0c1012251438614c85ae9a9b353414d90e10ca135366a690e1853242fa862c06d033e05426a6cd4d0fde07ec2e885c91576165c2a38ab09a9b353430d861d152a27d452a821302f6187452a861122a5353e673819319a1353614d8d4c8e3708cc065871b0d891b0e3cc86c2991b32348a18c769a9b17243f786510b32174c22a4d0b820201fa664c095052218741218249199132c630d83a1229a0e9c01d809c993b1e2c35b4c958426086461a4c8d84a2093468545998c3a01b40cf830321760c2c18680d901ce0a442cc80fb01e24524636804f0fcb05b403f4599a1e201b4314859919ce1f940a8801d023a01fc64a8189187608640b088be8fcb054c0b6816b187632540d687e5137b1aa4324c78b0cd5166603686290c3626f40a8801d0066047403f83a50312166432486670d4a353c6468c251a9a3272646ccb11919353e6188cf91a9b08642ba8950996305840b18c5a991b1f940d68c30937b054c0b6816b0b32192433386a5035a30c43f28c8c8b33019c13f867b0d66032c1f08c4f0432445c2cc859f14951f960338219228119463f7827f072618748ab8d4d22aa1944036819f199e0c0c1858ce5061a03640738291032634bc3f2815102a605b461c806321c11f966678ce50326455c314861b006604741d281891a8a15d43f289bd019611dc33d8d4f0c9212e435290c48ca30e4c8aa8d4d196219440ca8ce4a2ab02346674d4d81f63392328c393196201943f7915704fe032c33f86510d2633948aa815d1a9945568aa915980ca052a8abc3e11a81455608b8ccea2a70b0484382e0a2a31eb4378514f81ca0c2a8a6c61b012e0e8464083bb1b85452e28f8c10a29303ec07b8c30a28f0b04690d09b0bf919d633a8d21055145162908c10a287092c6385141807a01ca89fcd450a4e370289ec79b0ce9432e86582a8a277333c89cc52719b5406e2de862320361e0a31ec6650c7944de332909ca1a716f4869875ca26b01640575133811e019c0df911704661ad635a91318f361b12897c067222d44b60c980cb013a44ae33d87990ce544a6049804f015d449e314804f00a20632827c3e5209d44161ee83e11b81196e38a80cb0cb61a1232cc6b30d76192432c86670e264412875c67f01953586875827f0c3a186c8788cd11ac230ec1f08bdd15d605ec892c0cb0cf619fc32486510cce1c3c882d10500ed448e065836f0cfe44863c5870ea23f1aec3a98712a23b1b5c154511b80ce01a46a05119811e09fc30e861b22320f5c6088bdd15d608b415486cf0c9219ec35980cb222e05ec66751199a92370c88b83e10d7619643898372a22f06fc10251158a4e444a827c0930c36413a889c32f06e94446293836ea21f0f846ba510d8aea0cbc23b83948c9b24dc49f859712710e4e3f783930c99442e523822d1401379e02990429ba7026c15386751a431e6c3684ce380a201fa645c09707ca03a2326d0fd218e0a5403786290c3a186c18190bb0616082418680d701ca06440d1801f006a06e40e0818b074a322c3268cd318f6343c6ab8d811af211dc127895e8c9b0194878910b19c61934125824d18e1338e13f80651a4233e466e8dd31bce03ec1f18ce32192055464e510b8c52062c30d8c771a1633446b18d6504a211dc4af4c8b833e035c8638c8b19650e4e14a806f21660e4a884c6290c4a18741928302a20f1e2c34946d78cb21b5a882c00906dd43c6046808f19a143ae07f80f718ad43363cc868ea19301948754cff80ca00fc07a815b195301cc40ac0cb2192199a1c9c3930cbb0a5432ac06f04110e4e3148627052a024c4f3826f0fde186c00f80350cba32bc06880e50322068c05980af074a06241d38393033e20521c9c1b9003e18a4313829513ce09bc037808f050632a4032865519c6334c6c08d79022e0f8c23b8575072643c40c046a18ef61a82671c21f049619346c990d918a51936141808f0c360f742ba8a9504661b14326867d019603ec665847719fd19566878ccd19c634a4690811701f61952657c29521c532a63148627052a279c137861d0616322e01a861b01ca068c0cf83a5196a32bc6548cbf198a092c2ba8477152920566458cb28cbb1fbc01a801f0c52189c14a809313ce09bc0fd861d0c360c0c85d830b061a02cc07281910346067c1d383a50cba32d46598cab198a32bc6548cbf04fe023c07d83e308ee092c40a90cc8cbb18a4313826f00ca322c32e8de78506023c6bc8d2119f2374c12580fb07c6433232ec61d0c3618442ba89f513fe28ac52585ef05961ba432e86f305c211dc694824b1b01322e6738d5719a235946b180fb04fe023408b865587c611dc32a49e78c3a44123f7c6290c4e18743f78c8b0126279c0fc82951bce09bc882c1c9048d368628e83749aa743e43524d2d8c3a0c5c18141f993ce34b464590bb0ba617246a981f9042a318c6d0806b21bf013c03f8d6982da11520fcc1f91ad14346148830a9ad335a46c38de78c3a43441814d6993ce354c3f782490c52189c14d826f19be02346b48cc901f6340a6b4c61d0522322c0498247004e42ec1e790c301d2068c6f34cc984fa019c30e910493cf322c85d87ef0492187412e826500b235a46c3808f04f6279c06e81910346067c6f38cc919be340c861806501f6032c85b8d5321be441686690ff861a)) (q (ReplayFast.packedGroup 6 0x1fbc6db4d81898a40ea65ccd2d197132d63248726957f07f40c880e501c6018c55f8cd31ada067c0d1839319d632d46c085b302b6045c28e8d7507be052c82e83729987056c66150d7844a42ce03191249963196c1b94abf8c4a18a40fe80e501c616bc1c983211a9a187465890b3157e2c641168d5aa167353430e82a12216356a658c1fd1a9a039407185af072631ac3148627196202640c5827312c932c60728db719620f5c1ee83e1229932c60fe8d4d21e2064403190cb043e32c26cdd1051b9a0f646ec4d3d9b62068465e4d138cf6032a658d0b31a2d31ae6d08d5a902b432c6ad824b1a2d07f607280e30b5e07f2367d0f119a206fc3c241fd902a067c0fe868f9b6e0a1469c41fd902a067c6db8815033e07f46d88d13102a067c635868f196234e407186cf0432085468746cf87c60644031808d019619ec3cc86cf033e038c06b861d1ab635b41218ccd84920aa2658c815033e335a347c815033e1a3c66b4c6b87c6344c0c880e501ae018c30d8cb10b82333c63590f122be032c1d2867f2276336c193878b0e1e0dba635c19101c6035c031861d048e46148bd81b918d63334045821522721e12658c3e31a260644031808d01961a3c33d87990ce620540cf808d01c6035c30e8d5b04864614124919518f91a3e1f18d130322018c04680cb0cfe1e2c387867d0f361c5c34e867b0f3219cc40a819f01ca035c30d868f07420e941d383271b360cc41f8904f1a7a435c6584d3d811a34f463a80410139435e03191109b37035c072861b102a067c1f1819100c60234065867d0f361a7438b868f074a0c9c33f878b0e1e366c672911119e9366e40a80d70c3603940cf83e30322018c04680cb0cfa1e6c34e87170d1e0e841d3867b0f321c8c6d584c507e51a3e04683e3032236a423b85750d1e0e52689c815033e335607a8cf0902b07f481c4785a1ae0812347c013030107f60fe81a1034632f20ffc5751ab507f60fe81ff0cd7068c67846518f421e142de41ff829240e20fec68f102a07f40ff8d2d1a6d07fe40a868f03fa03940718d33221216bc32841fd8346056c07a819101ca035c031861b19aa344c35486ab0f161dec327866b0d261a046cd8073043207fc0fe8cd31b02023408b80cb002e0f6c193918c9b37056c0c88063000a052a689c15b01ea06440d64cd58346056c07a819100c634b466a8d9b022e439c6899103232d439e66a808d02b603d40c880e501ae018c8bd8d59035a439c14086ab01961dec1ea83db07be19e46588d92a32f018c10a803f00e520563478814a1cb03946d1c0e30b5d34a632486d29987045c04690e4902b056c07a819100c6335c08b8cc28d1f056c07a819101a2035c031861d061a0c0c8cb8cd7011a1a3c6948dab233200e401d803f008231f468b8da30162427c1de8d6d1b52086413e83d1102a01e28ccccd7022e056c07a819100c64662694ccd7022e056c07a819100c634a48ccc0752207440c3334d2981a2035c01c803b008231f46948da2a2e3038c06b861d037206fc8b84d29878202c2347c61d0606335c08b815b0322018c0a5868f0f32199c314818b0c3a0c0c0a481a50936056c07a806300ea01e401f82191a5235b28cbc30d0c3a0c0c69c50e582fe439434f51958076026a854c51d0b6534a607190a91a52068c68b4da184f635b2108cda1042142ce07180dd2165464e26283f6a323039407185350b65430e1f190c2a31f034407182b6a1f7441c34f46c98ea61b22687c61d1a1e355c04a90faa2f7070c8bd518d874a35e2384c78b0e11462e0e18272a313047486247158df21c528c3c317056d4616049861d04b2090a8c1c28d0b5d44ae89580caa303016412e917f838607ba8bec67d019540ee06583f7207619ea6a6c0951a9945ee30e809504ae09128bcc06301da026c03a91758c9219da49dc06f127508c6047823086270a84189516f85422c6289ac287048d353630e8d4ca1b31ebc379c7a10de542d688386a8a153040c13282b0a13f024c0818265226941c63c886fe9a9b0724147824684130a241044cfd8bfa338e311878f0f421e7a661c1ad21ca1aa2655c6e10d7f1e0435f4c5b8b92174c2274c2998b6330c65581671851330e0af815d1861316e6618cfd02b6316a58dc0d101ba338a4f3c40d08be123c84f493b851242ca417d071099917062e08cd6905b084c68b45c18c3a1704523882f105a24ec30e8629031225d249dc6290c4e33546968cd3127633340ed82131a9a333c137829513cd24ee6968cd3217642d402e8ccf0432436461647438bce17f237ac6511a651bc63d087428b83170437a86110de21ba237ac5ef0c220b340a49175212a1ebc378c7a10de60b822e0ca470c22170460d85eb2151170637a8b1b0c220b8437887ad0db633542e085d305a224ec1618129025a11145e046f59832184417086f50f261bac37887ad0db6291c8b7906f04260b028bbc5eb0bfa0b2c10d830ea2eb17242e9849b08a51e463c987908d071a0c065472f8f421cba8b9c155058545c61238d5aa2df0b8484bc30f212e1bc28b6d11722d714742d4514da29a36a28b4cda907ba36da8b3c1b9048940ae8158622a2cb0a648b1c3e90b5d1eae3d687ab21391a26344879b0cd1458637887ad0f1a17f28afccd10aea33728aec40d2035456e1f785aea2ab353414d9108a293) (ReplayFast.packedGroup 6 0x31c4387878b0cfe032c0bd81930e161e6433986290c3a0e2c6818ce7013200ec04e838d031625d2638c3e100c631c4193832f1a5e44fc1b94d2f8c360e9604b83a498ef09e414182850d1e34bc6a48095021631d686080e898e30f848d04ad1846e460c81d83e10c36316c0be84b9097602340318ad1073631d42938c710506032c0c98ce498eb018c11b8c5b0c3605f425c84bb23062bac81d4c718c36187489f8527012e0e94697803522692bae1f08ae987560dca1cdc3e10c3619ec33f87990f161c8c38783f306da0dcc1d38327073644fa568c237230640ec1f0861b18b605f425c84bb00c60cbc1b683ab8e161e6439183f6846f316c2e885c907de40ec11b8da7075635d41c98d410cb7151c10c8525948a291c2cb8a4e875705f4073861d22be08de62d83ef20760f9c2e885c9046e36ac1d58d7d072635242a38527043229121d5c17d01ce187462d83e7046e36ac18383171b2d08de62d83ef20760fac1e7849b011a018c308861d0cb60a0c11b8ad1072636a4239857515da30640bd80cb0cf619fc3cc878b0e461c3c1fa8db70756149431e4ad198b60fbc1f382372076196c14183eb079e023403185d10b9218742a38ad10aea2b34065817b15d92b460318d791a8a44fc10c9118959b19fc335c78b0e1e468a11bcc5b07d608dc6d48d2d1b2508de566866b18b60fbc81d865b05060f3c06a80e701c20234031832f0aea2b4410581b9046e43d43634ad18a3a36dc38682b50f3609243628234959b316c1f580e702fa187487f83cf011a316c1f7903b0cb60a0c031817b190119ae62d865b07d6039c0be861d0cd62b346d48307062e364a566cc5b07de17242e885472076039c0be861d0aea2ba429391108cd7316c1f7903b0cb60a0c1f583cf01ce02340be80630c3a05ec065867f0f161c3c8a685271b6e43fa32dcc5b07de196c3358d4d0726356a335cc5b07de0f9c32d903b07d60f3c07380db0ba2172430e85470cd6090c1248acd02f62bcc30e8aea959b2b2c0468063232a35e46a2821921952b2e13f82851a6519ae03180711aae34bc10c85271ac1196e32d8d4d0cd6356a32dcc5b07de40ec1f583e7079e023403185d10b92151c63a8acd15962b448c28d2f050a44546a7865a95a331c40c98c6c9597189c04c83ad07922b2a566c61d234d2b2e30e8acd15a2165c5654c75879e039c046817d0c3a05ec6b191ad18e246146ad8307062e3562638cc5b07de40ec1e78c7718e231d26b1cc5b07de40ec1f583cf1ac63514638c28518e146b601d832f075a027433b878b0e1e46828cdc06f051203a2681c5d10b9218748c1854719f2340c67285752335339e673918518d944e604b861b074a0cc401483a10c4e0a24892913901d146ae14485aea353035407382b4a34f44fc57551a587de467a8cac08d00c63206065867f0f161c3c8ce4c71812a023403180cb0c3a0a1c8bd91850486091c12481b918e2320268ec10b09b1320633d87990ce6023468e8c81007e026a638c08d00c6032c33d87990ce631c401f9195013631d28cac0630a4e08543c24c718cf61e64339808d232a31c288ac0632229468e19791a180c60db28cfc2970b5d42a614990a8a33b0cbc1b64af38c3a2bcc2cb8aeca337149c5745185850e46128ccc24d221644328c6d12519f51bd637a8d36a2bf369c18383171b2145360be861d222334e48888306a24b025c30d9124a273040c1e6512587ca042c65cccb90749444618b8d36a21b00ec04f510581aa0ada87fc30b1b51439e07b83d921ad36de1e8806322250dbe031836e9acb05f48714cd58a3a16aa63dc0f701da31ea0fec1fd0195331639183f49987018c1b94cb9805203a2659c29906152b761f685ae957f187404a8293048e00d430d83ed07491a7613c85ae8d2b0fa4349c2930b5d07f633f864900ed05f60be80f701ea33ac0fe8d2d19dd07f666a817d82fa07f2335cd2d1ab1084634280ca82fb068c0be8da683fb07f455f81a51a5a05f46c841fd82fa067c6d3417d83fa3534878819100c64394873817d19be33448828283019505f687281fd1a9a186c30e817d04222b7433581a31ab636dc88885751b5119ae8869038842305f4886819100c608440d1866b198632f2108d10d21ce43940fe8d4d21e2064403181a50fde084406582830d2a045c659417da21a439c87281fd1a9a43c40c8806302fa1a4c0658cc520711a4e8868abf03fa353487881910cfa1e6c34e8181022e32e465e417da21a439c87281fd1a9a43c40c8806302fa1a4c0658695198b068c65fcd5b050636da34ac1fd1a9a064407280d700c6186c0d287ef0506339c6598d6508ee052c6b18695074a1dec193871106d91a4e0c8867f0f161a4c108849b034619ac0a58d3c842319ec3cc86a5221a2afc0c8861d034a34b4677821102b643fc0d64211a21a439c0fe80e501c6037406b861b198a11dc1088cbea21b439c87281fd1a9a43c40c880630292067c69e8d5b1b6e0a0c065867d0f361c5c888910d1b5144460fe8d4d21e2439c0c8806321ca36dc6ad82830196039407180dd01ae186c1085105a1ce43940fe80e501c6037406b861b220a084610883a4a2170e9c1d0414b80c6056c0a5510981a2038c15a510583fa35342e0c5c122be337a881c5750729084633f878b0e1e0c9c01a80630421439e87283e12077))) (q (q (ReplayFast.packedGroup 6 0x86404a852715a121de43b8ad9832633c243bc8770dea08bc6d0865b011a018c0658d390cfe1e2c35b83e900c608648b648778dea1a546ad470f874e101237ac1f91b55196e0fc822f046e35f4387865b0d7735d41c98d331b0e18a430d85d10b92189c30e85270a8e2f6c56d8a29042a1aec1158575045a35e4549904f04e51aee6ab82911a1d196e38781f9045e35f42ca83e913f907e60fc83cf07a60f5c6e690e107a6369a1d5c2190de907e61d5822f10ee1aec1c9865b03f12b4686587850492459a43bc17d0c3a32cc35dcda7075708bc11b85d10b921aec1d5839303f2151c66a43ab8d760eac11b817d00c6186c43b8ad9207612e466a84bb15a121de35d88771a9a32fc11b83ab011a018c30d80cb0cf619f43cc879b0e461c5c81d8d5b15e621f41fa910b1b5121de35d82370ba2172467746bb845e0eac8cf86ba8e1f08bc6b643ab845e08dc30d83ab1a9a21dc1c9870f15b240ec6ad83eb1b5215d45f0470f846e08bc1d58d4d10ee0e4c65f808d00c6186c065867f0f161c3c81d8be917c2165c1b9487781ce05f430e83ef10ee039c0be861d06160fb4117808d00c633e46d080cb0cfe1e2c3878063233a36a267cc3ab19eb35346ad43ab846e17442e483ab19df151c81d8cd58c362fa45f0859717b92b2e3478acb03f10eae073817d0c3a0fbc1d5887786162b621d5c3ab02fa039c87143ab81ce036c117808d00c618741d58d5b048e070c69c8d6d1a2e09f410c803f03f90eae1f680e7045e02340318da110ee032a117c17d07560a2411783cf19aa33bc2d790c319ea3722677ccd5079e0a241ec8cef224a460c6cd4cefa272373a66ac3cf07a60f4489c8dc0845f0eac144817d1a3a0eac144817d0c3a0c2c6d383ab051205f430e830b045d31de0658cb10cf908be11783ab0512353411b808d02fa018c63b85af197e032c33e879b0e2e335263bc22f18ee36ac1f38db099ab356c6d5903b224a2bcc6d44c778936316a117c3ab051205f468e822f075605f414490e2845f369c11783ab1a9a08dc046817d00c631dc65f80cb0cfa1e6c38b8d5b20762bcc89c8da898ef46ac1d5422f87560a240be861d061608ba579c32f220508be6d3822f075608dc046806319aa2b6481d83eb1b520cbc5798c770e3133561d58d4d045e32fc1d5808d00c6032c33f8c778f161c3c144806f041e14741b9422f87de2b641178da695b3066c6d8422f87da0fbc67883f10756353411b808d00c6189426b8c77019608bc2628db0845f186c30e8ad9179608bc6ad4c7787560a2443bccd50cfe1e2c3878db71b510eae0be861d159a0eaa2ccc4c517990c1e0be828b0c3a0c1c18b8cee875708dc1d591830b32369a0ffc61b012a07fc43b4599a07634e430d85d10b9231da1d5c3ab1b5634e411b861b0ba217241f48da70a8e166481d4cf58c360f3c0be84b9046e18a46cd8dc30743025c1d0904f07fe062c4c74ce582ce06ba63bc5470b311a760858c708b33149c5ee43ab98ee34e42cc817d0c36339425c91830976369c1d5869c99cb08dc04683ef07d6369c81d8da90a4e0cbc6db8af30e1a32c63cd871698ef0f3c1e983d723063732638c095050e03a2636c09707411a76031869c8b3316646d34af3a2060e3c6ad83ad230a31f22ccc08d00c60f4c2cc91830d1e36c40cd80cb0cfe1e2c387869d86da0dcc193832f1a5e44fc6ec459987a602340318db11a72066c2cc903b0d1e149c658459981ce0f4c11b808d00c60fb46d4832f0b3233546db45998e1a1c3c3cd878b0e2e19fc1c780cb075a0a041cdcc7d230a356a11bc17d18b608dc07580f501ee03b407c8cf119d631b4145809319f60f9c63a423798b608dc579869d052a456c1c94237873608dc34e8af30b92174c6a08cf51aea11540c985991b212bce34e8aeb82fa1874566c28b061508de11b903b21c21a724fed0e12075196e2e885c91a82196c6ba470b8c3640dc25c469d9b4e0e6e11b808d00c61c2c1cd919f20760e4c1f08d6d1b5e33c413f819302ce1a16065867b0cfe1e643c586670e1e01d4004836c87371c2c11b808d00c617442e4861d073640ec2a383e118e22b2c387878b0cfe032c0c9817b19d63394293821913f90e6e11b870b07361a7434283d918b6186c0be84b90c52189c2d780d905320a4c6d58d6d1b52356c82783a118fa09cc0c583ff049a256a342c70b046e02340318685019619ec33f87990f16199c387836d064e00241978d2f00ee35e410c8d448d0b064c2d7829919e10e6e385861b18b605f411b84b90976023403183d3073635348cf903b0726356c14183f70e4e1cac3c586f90e1e1a141b980cb02f62bca1cdc3d30e16186c62d817d046e12e425d808d00c61aec81d8acb15d605ec0658acd07352bae5798aea8d770f4c03185af04f20a641498d5b1a7235b40df82190d760db4193832f1a5e36a235dc7130ea61aec8b582048e17186c62d817d046e12e404680630c3a1c2c89c8289235640ec6cd8c77050634740658cf921fd347630e8193061633c267cc32f051201bc0be80630c4a19fc3c5870f06ea1474105802d1a3a466a63bcd4d0c3a0c2c6ad4ae98206466a568c51d15d11c2e11b808d02fa018c8c1903b07c22b4463b8c710e1e1e2c33f80cb03261c2c67c8cf11a070a2c8c6470b846e460c81d83e1011a05f45688c7700c6) (ReplayFast.packedGroup 6 0x335a1d5c1c107370a5c32a430785120ad2121c03506d507e629a85aa819707e46a690f100de05f431486270486311c6d48d6d1ab6032c81d8575060e04241cd808300a6013c893826f191a258a1cdd03b02fa311c2e885c906fa36d429e914b1b4d0c1e6d481f91a9a356c8788243019640ec2ba817d188e18a4037839b009e362c1d589da81970a5c8b1865b19e2064c6b680fb1a9a31ac6d3806901961a043bd87511b56467c1f783071b6115a60b4845489af07040fa4479829e1152121c1f902fa090c623447383421152121c1070512353403786290b92189431385d3056e0ad418f893b21be09d2117c0cb0d021dec3a884a683f307e466b41ff80aa40c20fcc22f1b520234678819303f245a40ff84731b1635b467880fb1a72019c13e80cb0cfa1e6c362903b02fa311c035824302120df426b80831ab6006c2cc4473a07634e42e885c90c2214fc6da867f0a42451423c8473182a15cc2b486958bde406a26bc27d02fa311c0358629037e15d411982490496093468b8c7d00a644a41d5d0dd1a15090e6b68cf101f634e4033827d2076189431483210c3a0eac04a84d70486091c12481c3105a432a26bc0e301ce1c2a1d5c0fb00ce09f4065867d0f361b146ad81bf0aea08cc8b78a4683ff40ec6d4817d188e36c423b81ff0756135c2cc867fa07617442e4853f19a91666084806b0c52189c30e837d1bce020c00f804f04ee091226bcda91b6211dc81d8cf1032602346b680fb1a72019c13e9169019619f43cd87171ab62bcc6d343ab9b6233c430d86251b56135c2cc41f99ada33c469c817d188e07e433f83ab0cb605f462381090d6e345c0dd869507de03ec0c9827d00ce02343c290a90de91c6614985b28d6f01ac35b46f582fa311c0848193011a1bd21d5c3ef07551bd607d827d00ce05f4623806b0d2a205435bc05301051a560be8c4700d6084c04180531a2d19fe1f78da30e1507e66788193011a36c41ed847703f21a546b680fb00ce09f4065867f0f161adc6ad817d188e04241f48d6d04fa019c314861b0c4e18742d48adf17c214741169117152e09bc10d8de71b6907e66788193011a35b407d806704fa36c41ed80cb0d021dec3a8847703f236aa367c47908e6406a1d5c5d10b920df41d546bb8d02032a339c16d1a150eae2a185a8845f08bc66b439b9b5636a4314862718fa0f240c583ad134108be046822f01ca446c8c18d9b1b5234e481d8da722e20cbc29383ab197a045c33985751ab60e6c8bd8d17008a1b3a339c5c91a7203948c1903b1b4e149c0be8c470ba2151c31489d51b1606240b78b1a875734e407291832076369c29385c90ba2151c314861b029234f423b86730aea356c8c2818b137508be66b83ab04560e6c8bd8d17008a34e4033822f22d240ec6d4808d0c3a025414382470372369c19785270d7632f408b86cf802e192c3cd870d22251aee69c822f2076369c29385c90ba2151c0be8c47075608ac1cd8da90c3a025414382470062009c8c286290c4e316c3598151079236ac0b483ad031a267a346c1070d191ace08583e701d108be1d5822f050e16ba346c027003e1f92335d12b013d0eae1828d5b0cd617242e885470cf6041c03686291b5234e46d3903b0a4e15d44ea9127075519ee0be8c468cd708bc8c143ab831201fe0b4807e860f11dc0fcc4c5094d05f630e817d0cd6436c33581f902fa187418390d119a10c1e33d81f919a6333c10c830719b60eac06380b9018a19ac031868d0fde44ec32c91168d1b19ac14c8adc8b831dec34643078cd605f430e90d10cd605f430e8306875719ac35983ab0b8205f465743ab8cd605f407a80f91a060eaa2e0c6b30cf619ac0fc80630ba217246678cdb19a6086413e85c10fde151c1f085270d9e200466446b38cd605f430e90db0d6603d40fc8cca8d6719ec33581f919a6337466786b3079e0f744fe46b3843207e466e80910cd605f430e8cc9060f32cc183467b95d619ae0fc8cd68cb70f646d345c183f2018c1f68abf1a5e0cc466c8cd3199e334402080f7043201dc33387990d6645b21d0c105031d0c1e0fc85c0846f43e433341f982fa08dc0fc80eb01ee03e41d0830718f635f404986bb05320fa463a4307874207e407a8306874307e407b80f519d6023411b81f90176196c1d0903b01f205f433d82891b4e36ac8928da915e619ac38c467b8cb608dc0fc80ed01f20e846d58c7d2076413c6d485750ce734e481d861b0ba217242a38da70a4e2f6a32dc1f901ee03d467581f901da03d467343a187420fa48c181f9075703dc07a8cea874307e407c8daa845f0fbc62d41f9846e08bc0fc83a10cb61fbc1c983ab22ae086433d465b874207e41e790e08743369c37a81f9079e08dc0be86290c360f641ef8db11b520e8425c43aba21e361a0fcc22f046e196c0fc86730fde0e4c1d5867b8c3617442e48a311456165c2a38a288ce707e414c8d6483f3369c56d8ad103f22b6404680630cb608bc43b8d4d18d6032c33e879b0e2e19ec3cc8673046e186c6d5903b15e636a404b904f07ca466463e4adb99ea21da568c1f915b2023432d822f10ee353463582971b560fa42d9851d0a6a369c86b8db490ef369c56c808d00c621dc34780cb0cfe1e2c35b865b15a234e481d82190a4e445a568c8770d1e2b6432d808d00c6187469c8d5b2076)) (q (ReplayFast.packedGroup 6 0xcf4221511789de00da23fc49d08fd44562f385fe8eaf1e3c2ff47558eaa1d5c3978791087616e42ff51138276111a888c4ef09da00da887c45b087604a40c7510d883a1212885c2f30c6d12062478480a20741c418850ff826e111287ac7770e9116d631185b50bfd43c667185faa1df070c12050e78122023c86f50e399c617fa3a2c7450f2217fa86fc4df0af512062068480801f019c38991210fe243ac0078204a1bb00740f74d87835a361c04d50db80b602c286bc05d03e9434689e870ca187089419790c186ea08dc03b50bf8bc207d2854c04106ea429e11b8074a12b013c0585077896a121a83ac591079541b606a80d30b5d41ae28f85a2a0d3026c6c381aea0cb041c81ec0552079415620e84ab0915414607980470762027a826c0d10569412e08582b4a08f00fc03b504589ea1772821c28b061140fe0718150a0630a2c18b8de6a03310542214cd984ce3362809c7790e8a11ea804c40d08f53ff60cf83089bcf042c15b4dd985ba0c2a6e9c3d50e09373e82a82c49b9b01b40cf80e89b9345d404e4dc380ba370608e816b027936d60d081509b6343348774daf833e0a2c18b830099f3014467c4dab82da1bd26d4c28d0561369e14190ea9b470bfc0744da18516068c3594d9b8346358a6cbc4150ddd364e26483f29b230ca41b64d87a27a1a9a6bcc205002a0dd26b2c3ef1a05358e14c904a9ac31a2c33b4d5b8212410a6acd0cd04e1355e16086dd0dfa0c3a6a4c4c9035d351682981f49a83456482d865284d309ac13486369a7b1c1410886670e2a01dc69cc00906d9347626181af1a2f42d48ac4d138d7a1c541b84d0f8e0a43ba662c7051989342e28081e89a070a642d84cff886a04ba67dc1c503dd33e60b78ca699eb456487d818099e317043294cef8cae1b6a673c32906e933661e180b299af04740a842718332045c8ac426d84e218d41364cd5a0ae1422665c2dd061a0c02664c105078202ca65fd10722b132f63118cb38e060c4219ac33506661772657c299061132360398667219a456263ec2cb18f71b9c36d4c7580a2329a3d4c0f1008a09443d4467581e219d404d4c6ba23e0dd23d6c19b21911ea60458dd28cd7022c335478580ce1e1231ec6130c791e9e077912c8f4b0244873465980d219623d1c19519fd1e861ea91928f3f184c89b479b811645e23ccc613201118362ef860c8f270174832478b8c3a41b20a5c19502950dbe1e9836e8f13022c8864787850244ca3c0c61922a51dfe30990948efb186c828407780c601da039c06300e501d6031807480f3018c03c457b8c2a15ea2bcc6150af115de30a857688ff185c23f447b8c2e11ea0bfc08d02fd027e045809e8467023c1194181811a06020c1c08d03050dc603483708137022c04d439181220e421b6c06906d90dd6034837486e701a41b9420580ce08121c7c091071d0276045809c8143022c050439581220e5231cc6130c71120630b848088fb185c23e42e38c320b8a170c61905c118ee309863a8c7f184c31f4235811e08d23bdc5df209901fe036807e8ef31e4c3c346eb8f261baa3b0c7930ec11d6e3d087788e3f1e8438f464f8f16193a39dc78b0e751abe3c586ae8d171e2c34547058f32344a381c7050e051bde38286f68dcb1c1437246c18e0a1b023acc75b0eb11d1e3ad87468e6b1d6c39a47218eb61c823bbc7810eed1db63c0876c8ec71e043b146578f5a195a3b8c7ad0ee11da63d687688df31be43bf473f8df21cfa395c6f90e551d4e3a9877c8edf1d4c3b744138ef6104a39ec77b0e791aae3bd86aa8b171e6c2c5464b8f36192a383c79b0e0d188e3d486228f071e9c31147798f3e188a3a4c7a50c451cb63d186228b7b1e242de46578f0616f22c5c7790b1512663a4849888271cb420940178cae005a329c653002d193e32780168c97192c00b482d832620b2631c101009e329a104c06f041131762f990a098b717d48534c57812a41d2629c09520ed183e2ef860e989f177c8224c4b812a41aa623c5df208d0e7604b839c816f024c05b40b3812602ca28ac5e10a290e7e04b839e8747025c1d1420d80de0832105c06f0415083e037820e848f0254123423f812a08fa120c0950481310e04a9018848b025412242eb8c3a0baa304c5df0c1111162f18444890b186c24244878c36121a244c61b091105460368150810301ac040408780d6021a058c093016102be04980ae816b024c05a45138bc2144a28dc5e10a35145e2f085168a33178428c44498bc61122221c5e30885111e2f18446810701ac041460b8bbe182a176c61d05d90ba630e82e88917186c245471787161c5a33ec0950cf930fe0b591889877014c81f4c398212379a61ac06f1ff930c60be8c62985b05f462e4c2582fa315a610c17d18a52bce0be8c4e95d705f46254adf82fa30fa56ec17d18752b6e0be8c3895a305f461a49fd82fa30c24eac17d184926ee0be8c20934305f461648778b1a18da416c08d022605fa40ac6470c6d1b363c086cc900316441374673809e01b433947e58c8a0bdc809475184260aa238ec0d30b610c8e25c841d09110c6e191862f06351c5e065828b217d1c2e37c871c8deb014c834407f80a201fa34dc7990d351b1604580f104a2011404d468184ea040c15b467f80660daa33ec61d2269196e0be8c428b33078480b40cb8196) (q (ReplayFast.packedGroup 6 0xd0422e83f2a5fb0ca41e990510cee4bee890836ca5f3161428152678bd2137493385fca50b149c94252f7891e103421c50078c72401c2ff528b83764a2a97ac1292255312e1728c4aa5e306549784d178222345a6c3c0ef1b0d4bce32084d8a5e303ec87452ef81be0c22976c19502224562975c19d22b14ba61dc902f22720d92973c111197d4b9689587c6a5c71a2c34f4d61808603bc6b052e18bae111a96fc06f25bb17dc2a152db84a2027a96cc4eb0a254b5e11682dea5ab03dc10c827d0e0a43a4333800500e54b4e32284d4a5a306fc3c2519985024662897c281225d4b3e3d58742a59b12ac8174e678602399a945c21325150c160368304a59705740ca81b4a59334841614e4f849e393a38bc717184148662479218801b1c44890905b21d600348ac52c789be15fc28252c589d61452961c5d70b96115272ece5d1c951e9e04687a6a583075416352bf89ba140a95ec5f72545151636e82c68a8315142e585409da3056c76852bb8bce18e2864c591015a0f320ccc19921914ae641281e511254ade0f082c09ac302746b0812ea183005400390c0a56b0bd40c452b384021fe2958c48d0c794a7e94f87fca55f199c87c836ca1a3434404e52ad83ea4aae2c78636a1530ca485452a980da1152677ccef05814a9e10982151cb54a9691882c0a537038406e806d25354a762fa92a29d9f0384067929c9c1301bc036806b254a38240b28ecea54b01bc035815f02b237ea951c06d2543105422a529f8402217a94ec55d08114a6e22a841d09714a662d785449cc746ec07080dd00da12e42fa841d08a9383e731815d1c1d4a5e3bf830f230b1c0c3da4e5d84263972711c2fb23093886710821b1c453d1610e82251e893c0e7818dfd043a3bc294ac219042a3dba949c06f249d4a4600c802703e94a3e653801f0ca94a36336871106da002403a528b84fa1e1232cc659040942460cc9090a513175c2ed81d2a50f0bcc1755285850a0812941c37501920812940c04f020202027a6cf5504323d3293fc331073949f68528654a4f70bd431b527988ee060a93bc065033a1a0a83bc01f02790e5e1cb9076a4eb066408b815519e949ce0808082a4e313448dd900ca4df1d243bb8576a4db231c09689aca4d701b40358170a4d301bc105802d01d1499e3c7875f0a05499630e82f10c6d417e322905ea4c7014404252618dca0b1292fc4df0a05484e2dc9212a4bb15dc3f98638a4b7179c2fd52598c6a062c0c48057016549262759248a29714542898061229511ee246849d08f5495e17d8591015a09ca92ac34906b600da33fc01d0cfd494e7c38f970aea3e82928c6430ef5493e2758542a49b024c0c3524b86ae0e12924c5590a25491e2f884e120353aee1288ebaa48b025c243524381b249060168654a47f0ffc26c523d8f1e48ee36e82c2a4730b0c37287970bfd48de2c785e10c6d48d6049809504e609b42c79202a4671414918c7630dc148be2fb8454a45b17fc915c78f24531b741605227a4421faa912c4df0a09488e06c80d7012e0c2c065522185f2477290fc38d0aed48761c6847aa437117490cc40d0875485e04b9210a42b12543964fbd845a0e347de457b871a15ea909c43b0e6f0b0c3728736a423105c244520f803600b40f751dfa3be1faa906c2b704d914be29785dca4171d243b18502a4131ddc2bc520784e6481606c80cd056d480e00d9201805a07d28ffd1f90bf947ee2f591faa0ff41fc3d851fda3f20b328fdc2cd0bfe47e63318796a3ef10241e4447d893a11f28fac09723cf10742444789807601d48ba8788a3bf05248f391dea3e70be40c551f18bd60b0c8f7cc7b059947b617c831ea3d7024c8f4c6350315479e2f58093059a1ba40c391e58dba478e09482c2a3c317ac84851df8056035c0a891e1106603648ee862f05f60be418091dea3c3024c0b58186a3bf025430588271f7208b445651dd8126062a305c5f50c15476e3bc87b0a3b344ec21c51d78bea190c30551d5851247328e9c05b016547460e781d10bb9473e2ee81d120c547360e0820aa397454c17d80b0a3930f74197852706e9471e2938372a38b040c12c80b2a38717b431d51c1850e0ad28dfc54b169d1eae3d5878ca37b40542fe51bb80da115a8dcc4df0a1146de1d683a91d2146d66719002a14f429c1b651b39d32057c73f51b18c8217d4169860aa35f11dc1c751ad80ba050a1c8c575072146ae206901e99ff012c67f51a7812a0a440744689886a1a2403a51a38222045c74046898d1204ba8d0c6fd062143a603290e8a33f018428881f4a33b066465f869f02fd46660de824f046102de28c858d0b1e02da8cac27b037a092c11942b987c2147c1ba42b38572034c1595193a0f61bfa251c4a30b3618e28c6d003200e422a8c2c0ad031d460e1928da109b145ee1008f90a2f3137428247698ed21d72266c4cd0eb21eca0a3c6430c6d05060a3801d028145c62ae877aa2df0cf421c516d8886175c289516b882e1bba8b4c2910611459e20b8442a2bf0414203515b89b213541928da1063d455e3b08774a2a70414059514d80b60ef48a5c33106c9451630485cb0a2944fe37282c0a2771cd43c15139882e111289bc57f21cd44d61ab8448a2671d243bb857aa25b175c28a851300c20ccc1b2512b882a1112894c35d0a31449683d82c2a233) (ReplayFast.packedGroup 6 0x2f42a16cf99043239825e4cb7d09222f224f6c1e513d950ae4bf848d130147962ff844723ca1e3aa14c599144d20be41785fea84f1cb4a0cd07b0ec20b14a0c8508a84b1cb483d9411058527ee2f5859913f5508e20b844322720cc402f836694772a9c0ed8a3aa8430cf4094941ca83f076c519541da4c23342a0dc5f72601297e2bf8a5ea8330cf40948446a82f505426384bd230b0c448c2877ea82b400c9a6878d097e40143bf5413930212544bd5411825211123f9c597277a1fcc8e14b6f975212445b7540f8b0215fc5b3540d9502123454149a9935212344d5465f8cbe17f29c8d391089d46f62bf91bd24bd502e9de87f327d950261508d56a80f161c3ad5405a0ae497aa01c48f25b550063a98712a7ff137c30a901aa7fb19542a353f5a7ea2f9455b93fb8c2e4fe62c393f783ca40aa9fac48f09262f2a9f9c48f092626da93dc61d24f54fc6247849716f54fbe2f490e2a7db165c2f68638a7d710348ec47578ca21d5a9f4c45b25b52dc6247849709262dc29f3c48f09262f429f2c12d24254e860f293a094bf160c52f4f6984023da29f1c5bf0b8614f250fc1db143d471e08391c6a7c308ac86f53df8ede1c4a9d8d3b10ec94f760f089faa7b7007c10453d983b628829ebc5f10cad445e28d851506c2445a9eac1e113d54f4e2a88a24a7a30bd424285d70bb61e2c28c83bd03154f3e2ec878a86271c0c18953cd89be18542f782c10dc21b6c3b18657085633429e5c11125e14f260f2922ba456400a916c1e5245910de2ff878f0ebe1b746688437058d4f1e5c48c1aa75317a49d453c588b6438a9e1c1e505814f0621a8cd0a6630bd499853bf83ca0b1a53bc57f14ed4ef627085970aed2e263098dce94f32e242c3858514f12e265548589171129de2c1858114ed265e9de8997092a26aa9dec4970926266a9ddc059016149869308766a7730a6c13753b788b6484a268c3e509a1484e9099238a76b16042bf8b7ca76716042bf8b8ca7631cd421f509ba13617ea9d7c1d505814eb62128484a7570f941cf53a98a9617f29d3c58524cd4e961bf8055070d4e8e9158742a743185426f857f20ae1412937c61509be15fc937539f8bee17729cec3b907ca110c20c84170749442e30e910aa737025c8008443088a0cc40998036a2270e941f283cc96872d0c47ec46111f90d7e1af9112a7330bdc0a3539781ca0542143c287048d4e5609682c2a727177c3208636a723175c29e49e7825a279a86fc57f21bd4e3e2f7863aa21f1e3c397910ea71b17dc227538b8bee151a9b9c61509c217a43289372a71318648425387887a1cd43b253858586426c3a1538187da0a4c9c05383874a0ce41988512a703091c01a83a48e8b179c22d874526c14d1e9a387b0a6ff116c5a2537d88b62d1a9bdc5d70b96113a924c35324914de60ea833d0a311b7e36f82c2a6ef184c9a153758a9214f29b9c78f0bf94dc63c78600a6db155c275936ca5b3155c96c513ba27610f29b7c5f5089d4db62f9853ca6d71b6c16053698b2e2d5a9b3c59717e54d962cb8bbca6c704b44675361881a11ea9afc037057a10842ee535d893a4b3a662c0ff19894d6e26f85998aa216629acc02103e94d5e2df8636a6ab009c06f8246a6a70abc13b41478bbe051a843c2e3210e0b029a8c3530a314d3e91e9002a69b440c801534b86c24d260f68518a68f1e443a1534586c20f329a1c75b0f1e1d0a9a0c1c9051e091a99fc5470abd4c4e0e181f4a60f15fc4e751338c2a15fc26f9132a5b7184c947c5e721c5338e6718600a51b185487152798bde4632861c3d9218541a607790689a3b065c68e52678a96499a7a6c0f925193d167a28f4c99cb03d4672506b87c241aa90dc57f2625358e0498d62a397011496d51c785124a3a8dcc48f243546760cd92789a9b0f848e34cdf8a962d5a66ec117233911fe246847e8f4303f43d04cdb80761e6a0e5c1cb041933660309306871f0f441c74cd18afe46e2183c107060d32be0d18cae999f04148e54abf820a33623bec17d0ef91b36046809119ba336c0478cd11a9a333c55f8cdf0ba217243664c4b8522312a99ec6410c1549ce0279272a6770b448eb4c43851e310a911c61d24454cd6873933501654ce6636839f082e4cde1988446a66b007c010824101ce0e7a999c5270cb14cc6242932f8bb6418a996c08d011e0b8a873c0d301aa090401a839e84ab095445346cd8a4e151c44d4255a1ce18542be88210e92022c04786cd04aa076c40550e78c2a15f42c7888f21ea439a995c5570c114ca60e08654a64f15340ee858722f14c96144820e8d0b00c400e81f480071a140018011214d4c8e0e0820ca64300441b6531f8bb2150a98ec0f70cb14c6e1948370a1830fb438c4659a182196298cc3ef262f068c25c531580ba0512989c33f23714c469888c050b0a2e4a988c5810afe2e2a987c931121a0cfc48c530d820e0ada985d06304ae1e2a5a5cb51237e2d2a6b1c06b0202358a984c4c907ed42560809094827f014408e8169027d4c1e12b8511038607ca982c41709094c0e07983d70cd54c062ee833509e713cc01b438f86560ea41c74c5786160c24178906292c3072462b494f929e076c0f08960929f25040f2894e8b5717dc29e45a98b52039c2d550fba1f6060a97fc3b1008e03cc1e983291b221c3489087070e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x51742f39379881a17fc3c786dd0e5e194416092f709b64de28a6c45b28fd198633092f682ff05fc350865296632cc4a39914d167151fe89f91b4a8e751cc2c48581150d51ce5b4858314e54d861c69360890311f42408b9d071a306aa2fc40d2021516e30b861517952d8ea2d8495091a2d8aa2dcb6509222e7a9a2d4430f1614528a6cb23165e51c459a513f8c2a516a805d13f0b6911f6206847c979f2f3c2c0858314e92f3e5c08589154120fe17a94430b1a144c28a834d038a51ca21ccbbf0b062a221cbc2f5288616341cb83530a3233ec055805d03190e5ea4490a305ea510c2c68147087210741cb8489081220fc67d8519229a062a41fc58d01564d1221cc58d23ee0bd4a21814717ea33ec28c8515067a0d342b185f7031204a4805840b0872518c8898bcf178510e62c682f5288647dc5fa8cfb0a320d3428a85630bee402c2058549067a10e42c682f528862fd467d8519069a145441f8562a017178430e945f28fd20fe5fa85f70b1a47dc17a9443028e20fca33906312c2402a5fcd2290f5d2fd62c6802101560d848394bb1a2262fd45d8924717f1523e0ed902a92372ecc230891aa017402c5e24439a6fa18043c7872f0872124c89dc48f17992f3e5e7913aa91b1e34373948b8bd60b2aa44c64716992f3e249848f179d51e630e85dd2536519a977c2f505d60bb4a4082bb28f141662c685e10c3a177481a82bd20b20e941e4809328ce0374977548782864ad2a42c2a1061d2ec65e7840d1761520e18892290df94cde06b9336a7a316349e88486a3ef024c04b80cd01b647daa40c02328ed08f6a3382e883a7009c0e9823d01d151fe2f090352602416403780df0b5e151aa3cd47928e551f606b80d9061251daa3dc02d17a151e606f82409ff312742cb838d1ff151de17582ed012a519aa3ac09505d951ce17a8bd128cf0aec15e8036a72f024c0c6445998da4e5c22c544f891a2f9a889c6170c2a2f8a2dac7970b6941ce88983ca972f04bc85e81ae828f051c49fc417260a12241f5844311f70d7447cc331073d051ea27893f11f62e5c80c835720e6051ca33943d11f22e6459f9471871a11ea47cc35711f1519ea1e946716b541ce1b1834f082a17d47318445026640d401b905901ae12e281ac5e10c3a0aec27785dc972f41cc6cb903494ff2e5c2c0858314fd2e5e55b8589172d51be60c8583157523ee47d944fa0320d5c5af4903a11a240a47dd01906ba23eca1ed44f0b02160c53d48fba03250f447d946f28e2511c5f3547188f60e341ae9447173151be80c835716b151b68f1818e91f740641ab835d287a519c47cc8f916ee23ec24a92daa8d7423449248fb88c2423447d54698b2e470a47cc48d08f60e3496d8461211a23e2a33c5e70c262dd439687910bfe23fe230908d11fd51965f08583152d518e60b858315715186a3085810b0629f2a30cab50b122e52a2ed44f0b022ddaa22c40b28c950f65ff8147828e2f32236c2c103b6289a0a3d01917ee11b417a835d2582184c30e8b83287a2ff41c68491028e190c3a4850f0eee4ef45f985f30c114f3e28993cf0a3511b6960846d06ae2d1aa1ecaa317061244a2e52c18b062a8a236d2c10bce1634a2286130f1e1e343b9875b200a11b4275943c88db4d9c5f992bb08da4ef2960c613258212445c1545f857a1772960c62326ee110c37285490bae112428b8129258151162fe854922d924fe17a8097127e0fac25c933781c6068c83e5249852e150a5f5c58d24912d362f0858d24f524fea23893f157624fc99b9305169a2a5c17a8ab9071611eca2f858114f524fea23893e88f7123423d493f969a4cdc2c1930505ea1854a228beb0e5a1e4460e9027211a24fa5f5c48d16f651845f554458b060bd430a838b288a1d24311872d0eee1b943c893bd08f62f9c5ee945f0e8613ac16083a30a920754198851688f718543ce8741093a11ec2dc863ca88b0bd424a848d17ce517c5bb533795464c145a68583288a185431186e505ea518c99b5465a3c6111aa31c58d06ba510c9d78518a8c317ac2c6835d2886144c28c854903aa451aa22d305288a0bd430e8bcd17fe12445c1858d028e2ff4a2fd4432879511698282f5288e511299bc2c3074604a419b9336a88b178430e86470c6e1634a22545d8c2a160c3ce90050c46198c372870311062f345ff8b0f0bde0b349c784a3205a0b0c188811122e616749784b8983ca2e22a2dc6130c2e2f92a2cc1290311515e0f2861720555156524945383b60b029f5c61727d52d368868b4d17ee2efc60c838b17c212749b087b38e8e1ecc3bf5451892612345d153018c3a00dc15d9300969b4c145a6544f97261624559544b86ba110a5a6cb4d082a512aa26c3310745512e9b78c16a88f10549b74b4da88e406419e833107460d4420a938d1699512660285871565511ea20944587460cdc1988442a88717642778bd0a8830d7480c543f80ae02baa1ec35d0b1a44a428981d50a924e8a5bac495091a2dd2a1dc6ef168950e609b8448a86f2adc2c38c0896ab44642844b4d969a2d54536858724cd509e0f2942696e712542468b72a86b020c0bb543383ca07844f75431893a4fb2a17c49d0efd27e60f281e113f120be0d4882ea7fb2f442e7854727fa258414a82ec97a3418c175829104812dee5e8848d092a2dea5e8cb870922) (ReplayFast.packedGroup 6 0x124ca064b1597f21dfa2bccb1509be15e258ad1250ee90c4e58a8935155e2f641898a42a373165c558516983c2311a82cc2f520b247d4886841d096e12d4244839f0042306c069914d8166062a82cc5df05ea17d48fa841d0912398c1cc913b20b2519a89dc61d239e2f42849c615280902ae09a80ab031941f62498b869d9f124c2468ba099f742344f54cdd8c2e185454a4c47a54a4892189c48d06252fd63a484df24112f768499193058514a6100852896c705ac0c44b3f86a250e251ec1db147929e68468a8694ef4f0c4724a6da7ee29b2399c38d067e4bdc399877727c2418a41fca7714f1207630a9057243519960c4818b00ae050a19dc41f06750c4e0d483130c45180e1f58c6c872f0f94636417fa15e1c320a3c17f072e051c92841e385a2311a0a3c17f072e190c5a681e3028e15742ab8603221a126c3328b59092a50f430a875b0f5e2d7c9f68b568ccb50f45c9861517362dac5c893ed09261992301c1470c862d34367855d0aae50f489f875b0f5e180c5ac8b3d28e22d7a301cb9317362ddca188b9089cf016c0c64481825a1cdc8dc447da29a2a5a1cbc17f028e0bd41cb847d221a4cdc731883f1ffa176c2e78489012e2d8c240447d872e05fc0a3847d0c061b3c275913f287a188c372907d167d11f6273913f03c6051c23e86cf103a2f145f4943d081a491c60a481da27e50f40a386cf0eb61ebca17881c94774954289481da8d22f7223ec39708f9139e1cb84e703c518fea2c843a8c0705fc2f99293107d139e0a39451227e11f4a1e863e88fb2fd42c682f523850e5e17a860308fa4434a2193371ffa176c24483eb073e00841988cfb072e146223ec17f0c0650f451d86150aae078c0a382dd0d9e188c372847d011a139c55d9453149d139e30a943d0eb61ebc89d86150c461b948428cdd14f62a5c40e85ef081a139a66ec2c1229a076c206849d203e285223ec615287a1e0c3a3847d1d9e2f1223ec6150f061d1c31186e50eb61ebc2ab913b19ba11f48a6d453145944ee9b2938e9d9f2e6ca2f8be88c0705fc2ae82f50bc216345a691f70c063b3c9e8944320b233ec28c834d083a51e282cc0ab03153ff6831916905d53b3e5fa817f169a181c301855d0b1a47dc0a382f5288633ec28c834d25de3ff42ed94671d9e41627fec2f520c62f4414880311ffa0294a1a948699bb124c23e8a96970f12345d2463f8eb630643d7863f0efd28ee0bf855d16b118fe24e8be083c705fc0a3863f0c862d345e781e317662e1c5fd84970c2a188c3728a3b0581078e309817f0c7e190c5a68bcf19ba188c37281e3154533760bf863f0c862d3466e463f97fe18fc5e7817f0c262fdc8a68cdd0c461e74372877122764434731814705ea22141cb8480a2770bd45e7913b0be62d8ca218b3fa75e1452240d44309022cfa8a6c613179e05fc2ab8cdd0eb61e743d787712276443424d93ed17e544ee5e68b8317e60e349de4cdd828e2cc666e8bae8c7f2ffc0bf8b3117ee1854960875b0f5e44ec9e8849b1cc6453431f513b85ea16345fa913b23874f3c41f834d01ba037c18492eea27705fc5988bf70c2a4b043ad87af0aae4d9c8e18bf296632cc489d93d109364cbc5ff483f8b1a0bd49e7835306c247dc41f532f961e2a8c51c92d985424a5a8a6c58d26ce22142ab92d906c220fa8a5c5f5265544b60969084a0fb18b43bd4b638c5a18221cbc2f5266e062c92c809301a6306a0bfc397028e05fc886849b16c62ff45d8943d1786124c3ad87af0efe3072808cb6b092a2efc30a875b0f5e1e3c5e28743257615242ca85ab26c9337624b8b8298370c2483e4bb18c26185460d4b7187d60e7a5b1c2f502fe0e5c0a3910d09362dc45b1943d16c21e7c5e24b7196622e0c24b8bff179e0bd4309945921092d8e22d849328b2484a5b0c49516d52cfe8a5912d0911289627585aa93cf04b48dc4481a68a4f3c15d82bd24a9078e16081db147105fe1cb848102fe078c5f3439b873616aa0f1d11328c2051c36787830e42078c20689e7167e28945b0838d203e13041d9843521092d86a30872d20f629f4a298a16944b051c367911303c62cfc206946105ea2e1480f849b144a2ec259fd4610e5a41eca2a8ab493cf078c0a386cf222651843c18735081a10ec23dc1292569078e0a38bc282ff0e5c0bf81470d9e51740f1847b08b61984a2e8a950b6a1b9416081db145518e62dc90e288f7051c5d2446d88be4f920f1d45b151e1cb483d846c82ff0e5c240847b02fe116c30b81470d9e078c8da44e989d6145a0f1c6170c7105fe5fb8bcf081a185c0a386cf05ea1e745c1901f093617ac59f817f144a2a7a0bfc6170f061d1c2069011011a1cb483d879d0dce0b744f38cdd20360b0484282cf09d2078c033817e967f138432b4a25a88615642fb8543089e258499744e78c2e1cb483d82c100921e0c3a3901b09d205fa23dc4e71662051ca3986170d9e2cfc1c6847b151a1cb483d82c103b6289259fc617150e1cb483d93d90581139e0a38b6a82ff185c80f87792022066c273811302fd2cc60a38bae8d9f2dc45b14481872e1202330c615236918e62be85eb26f115ce2f586608903051c5988b71168e44fc8a69461167e1e7480287830e8e12042b98b6126c22d6a2b9cb95173a11ec2f7849d0d9e15cc31c514da27e116c8a6857d14fe)) (q (ReplayFast.packedGroup 6 0x4d3a50dc57f0cc127be1a3803693db27b453b4825904a428c25e85db09022ae426f857f0c2a0794a0c944f0e59209685184bd0576176c24082f5260a122425a8579025204ec4f78825273527be0f282c50dc21d8c88c8cd093db0bd48ee82bd0576176c9828489096e4ad460d813b01be034c01b8399229915e6223818d077a4ce225ec4bd0af22fda472c491170115e62bc88e509be12f40e88147239e27bc4f68a8e93df10545aa48e58af212f452888e528b62f2c5508587082a4fdc248943b170127b62bf861513d923962bc857f0c2a294425e88e5151e27b65358d9714ea44ac24881292109239692385788a0b4a9428247498bee1774279c4f109e515e625e8579154207948518bfb2746154451b457991ca15e426f857f214612f43a485e70b32286c4f6848f13de1d862bf861503ca1cb483d876120b127b62bf84df285115e647284df0afe428c25e89ed0bce166450e857f0c2a438c24785789437166450e49ed91ca428c25e874891cb074425e90a326f21ef63a4857f09be179c2cc861528664efc50e47498afe18545d98aa719721cb483d8761268915e65cf8a8f03ca10da25ec579097a123450d846108b61d249fd8a7911c91d262bc8a1b08b6118425e848d0afe137c3a485e70b3227b467d8a2705ea51ec30e87bd11b6178c20a912b088604ec19e92672836238a4f6c57f28ad1d262bc8a1b08c212f424686170e9227b484688ea93db15fc0f2872d20f61d841638cd1025227b250dc4bd091a185c2bc8147239e46d225ec4bd03a215e450d8a9517ca07949d185511455286e25e81d105ea286c2f18415227e42342bc8a5b0bce2a0446e90270f1a4014a348a930bee44ea5d1c15108a9296e89f8a9b0bd62a0250dc4bd03a215e43a485e71436116c80a8a5a943715e425e874903a2286ca288a950b0e4b6a50dc579097a1d242f381d10afe137c2cc8a1b09264b6a540c4df2265296e5d184df0b32286a25ec5790c3a2f7c59084bd211a2a0452d88dd175311840d4934c950310542f185e70c2607949d1854b2266136c26f85dd0bee2f6a25ec4bd152a2a042bf849327d112f630981e527f2124c5d484bd162944ce0f2858719de102c5aa502988c25052590c2f5164244325efc74914a2519454d8a51082a2f9426f8b5583ca0b04370876316a9294617a91328af315e4246861709024dc439689f9205127b619e84488af312042bc81d117cd15e64f690a3082a178c240937105ea418c7fe92b5227608ac99b81290bee4c145ef8be30b2e15e24f6d0a305ea29444f69133a60a2c8625b8ffc94a3120455e8b21281229425d4c48d282a2c120e8c2f528f607423a4d0a3226644fc5d4920927ea15fc31187490dca1d8c980934515354d9e1848299052a1502904cba9151a2f049e993a0a267428c0a38bc50926116c8998ab7286e4822899d0a3178a116c24982f520c608ac30a857f0e5a44cc398838b0912102c31f50a3a1464d9a9e0c59527f94efe9e6902aa25b16542a050a389022ff4240912d1571074e2f7877883a3418c3c58bd112c20bd483181d1006a0bac17f910d083a12d424481d321460e7a896d12d09024dc42498bb127ed20760f2881ca77b0e2c8f34a7785ea176c15e8485091247d425a84b71836037c0698a770cc94de617a906305d60a44a3d910d266e306a9b8c5870afe2ad29b3c14726c3120460553458b0e07949df93c120154c0622d849320161d6c9f5850126e14bbe2068756a4cb03fc1fa520983ca402a8f5c4611231457607f827f219544b62408bc2946b152c2a88a34a24b123c8ae47578bd61d5a21bc437086210cca0e505999a210d416350158b0e15fc5434b7b8bf6405491244818902051c5f7848117ee1204551848116f6079482c9293175d41660f28bcd0afe1854247902a99734f9c5d94a2785ea00c45e84a13942612445134bd3812e32e25bdc5df05ea17d4886841d227612dc15e905926764d8253bc9e7073e00848a649e785ea0e64055946690eb4d9c5ff4481828e482499d887513ce24bc9e78a7717a612045db49e790ea051c904933b0c86177c9de93d114ee3b3c4f34a778c86177c0a3929d24ca47ac2c949e78c2a1cb43988a771772279c4984a77923e44b45d04875a412190c2ef814727a244fc5bd92ef277a29dc246945116ea21d48f54a77a6761cb483d873126f229dc980912b0252449253bc9e714ed4c069e18a86a5df4bbc246907d13da4a4a977c4df0afe4cec32193450e5a4c04977840d0d294bbe2bf92eea60341ec980902903ca4e5446e5301a6022a025bdd3d1227e051c9048b7b286e2f9490d8ab696f7190c2bf93dd253a4d148f58b7aa7bb15fc5d4872d20524f660f293dca7a348249e7d33b0bea177c17a910d083a12dc89d82bd26c305449b049ed83c227b29dec57d24f54de69e18a94a60307948144ba9892612345d451eb8bbe49ec2fa8d97082a40641af860922560d2c2b0813323d64c029b0c5f508a91336266908aa68b17d480c8609067a1524849524783ca4a4a904d059227e051c8e79209181a4d145ea5209828e473c82c913f248e48249a2c49d091a4cbe3ad87af0efd4bbe9fb8a88a4132a5c5f081e5241251ac83e902aa4134a4c83e920917494a4e80c94212255491e89f8be91576486e24693f6a41304b46e751cfa892160c2bf8aaaa387) (q (ReplayFast.packedGroup 6 0x205e0f293a28cc3051c17a930505d62f4483180a50b3212b422cc027234d07de40e83130bc6051c17a8c170cc244ac20a908d0fa604a409d813308860b5c41285cf057611640fb8fe11ef2205c1c68be6904b0cf460b861d28f62f9ca0e92b9102e0794a0d838d09222af48dc926e8cc3305c2f182f50c3a0d2ca3d8a27225610548468d97025204ec22182d7108e0cf4a0d941d0b5207947f591b915790d7e17a866126090d2e17a85db08861bbc1af834b108e51f4a33481d828e0bd430e93930b26190418983bfa0320efc26c481981a603441844817903a29f22bbc4df0aed1efe1f68bd28f7b15445074731a7922aca21bc49b0efd0c4e18991cf0cca44fc3de8731086e3064a018be08e632aec2f38730886f0794805848f086e179c5f447bd828e2e945e28bbf1512179c96d84df03ca2dec2ff84910a921e3c5b58b370ebe0ffc3de85088e632a5c24790e28ccb1f4c0a3463f974a12445b545798aa22822189c3130af2051c3e9911326e20bd45e18be7091e10343c187350c7d16d615e85db05ea12244f386648af3051c17a861d2726164c0a382f50c3a4e4c2be87d30af244fc2408731177d15e60a387d305ea18749c9857d09be185432085cf0c1212043998579091e10342da86958d2a29c22bcc579152d1cce2a48c4703ca4f52398cbe1091e29b22dac48f0b6915e60f28615277e2d02189c1470af21efc3e98313102e444c3998b9517c60cfc97b8731107e1cb2399c1470af21efc3e98313102e051c3e9883f05ea20643998b98903b077450b4819953220745bc48178af21efc5e147d3895644323dfc14705ea18742c993928af315e43df81470fa60ffc5ae47d3828e1f3632284d88f7f305c55c8bc317624dc40a387bf091e10348ec833d16ba4e842a483ff06fd1efe5908be68f7b0cf41bf45bd83ca17bc81593c3162a1b9423585bc8e8b0f0c0c546618b323ff2301c48f152d166617a9336897b17cc25e4579828e190417a861d2726062c1e184d8897b190485044818c8248fa189c313091e12445b64313974e125c5bc41d188020fec0744147897a07440a38bee83a312f4240814703a2301c189845b08c22edc846892e8627051c24084bd03a2301c5548a3d2455074625e81470b3207442ed8313092a15e42308603211a110c47e83511215180e24a84930bb63b3c42e885b16ce24544f384888af30c4c24681d10bb6166425e81470cc215e45b9887110de0d7c2f586028cc30c4c24984bd028e2ee2301c7bd28cd0c4e0e885cf0bb6166425e8147062642343df846111fa44ac22192a30f9a04ec1a394668627051c8e78599097a198422d8bb883a30c4c25e814703a2180c0a38745239e18543e8c41528491efe0a384bd0b321f442f391cf25191d1618984bd028e1d140e88ece8e8b0c4c0e885990c2a12f40a382f50fa61d1422d8ba1150a12742c1875b26ee1ebc2a494692576418c5da859512c215023a2c6150f7e19842c1874515091efe30a87bf15211f4e5dd845b0fa3185455787bf8b0646d2189c599097a051c18985db13da1efc84687d3091a205a3dfc6151d9e1efa3a2c40d0e8a15b43ab43138b3212f40a38313091a1f44528908d102f2c2c5ec9029123d1f4625e814716423b3a189c599097a051c3e88a51211a0c4c52f8583155e2a4447085e7093a118441743138c2a0c4c23088fd123e24d46cb947112150c4e94783128fa71854a128a5f0b062ea447047d18b3212f40a38b210c2a1efe3df8583150a2abc548845b093a49e23dfc75b236a1ebc22d8bbb285e2e823dec34b23c9180e2468bd48b33051c9b084bd8b322fdc2cc84bd057a0aec2ed8603088a110c094813b067a27ac40b8819006e0d1c5354603a14616643de90a30b3212f415d85d90bb60bd4242848909360e2c3df81e50c06137c2bf85eb202e10dc2a58bb3175a4f0492e47bf897a176c244838b0b9e121424d90a309be15fc2cc85d9154e17ac92e87ab28161d0c2ca9375153d180e2bf85b58c2a4fda2ccc4bd057a0aec2ed84810b32180c2da8445088604dc09d87bf11fe11841a387d10fa6519a3dfc8ad115600dc1a38b5a8b6b180c2cc84bd0f7e15e42da848d27922a522dac4bd0c061efc2bc8147239e16d437282c103ca33748da45798bb60bd4242848907d628ac2bc47bf8b3212049b88ab517621efc2cc8481156a07944559371115a180c25e82bd0576176c17a8485091212d42bc812902764f1c01b849507322e523dfd21b17c5180e2cc84bd0bb6428c301846108b6245c80a886317822184543861327ee514424a848913ce2da2301d0a30b3217ac3df8603104a2a5455b849d2319209689f93f88c0712f42cc860321451efe249922d150d180e2ed8485093617ac9e4918d156d166625e82bd0576173c2ed882514ee1664846860308c24a8c2228443025204ec19e89eb0f7e27bc46c49eb83ca5072301c60313d6179c2ff878d200a2a5c24e909c93d7137c2bf89fa8c07137c2bf8615284e123452d85e71501166653b882509be15fc301845b14362a342f3859913d5286e2bf8615170e4fda301ca77104a4f248e18a1a88b3180c22c4a77897a0aec2e785db05ea443424484b514ee15e409d92a3273529de25e85db0912443425b849b23ea20942bf82bd0bb2173c53b845b25362e8c4f3901094ef0bd40c48a2b8252) (ReplayFast.packedGroup 6 0x10fe2fa843f0f822204425883d08c2116c01280190ffe04f497247ff80da01ac16a81768f832204425883d08c2116c21f87ff106e42343e047ff9102212c41e84610b9646ec24d88550efe1ed438187ff098e0c423ffd297162a4b3c3cf822103aa152427f857d0a2a1ffa42ac861211a1f6241ec84b087e2204036806b107a215426181a90fae05c445d81290efe42241614855887e20f445d91bb09364612425c43f1cc6037c06e830905aa3f4a41ec5f51079211e24a875a88770f840dd8b5482330464088843a8f974e9c3e5484381ea06b43fec9bd00e910fe21f87fd0bea220445d861301c203744238d97237644ac42a84b9025212548b383571126161484247fd887e17dc2e6888101c203743fe88a11086184c6cb91bb109612e424a916706ae2224424c58528491ff621f884501c203746cb91bb225612e40949167067a0d5c3fe8849247a4ea23fed3a711191d5682b92f8887f46ec24d85f711022f645ed843f1142217c22d9278887f1f548dd849b061a1794036806b02e204a43fe849308b61d542ff8bd309961e3c1f8872f087e0cf41c092b28ffb21ac3fe854f27092f6e4408bd900da01ac012801902a611840a188f497b317d44574bd380de01b40358f231c923d2c07a8195035a1aa4324910700ea00148ac4bbba71e04848374bb78dba1864a228656976b054c16c4bad8b1e4b8428c4ba986ae459a5d3c3d31e992e8e0aa92ec8aef15fc2bb49a9a7e626a25d0c59126952e1e2bf925e970316348944b7b8346358a5bcc0f123952dbe32084d49533163c54c4a7d8c2629f2540c61315012da60ac8cbe96c3064c8484b5b8c8a456a3d6c08d0f590036032800c96ab149c63592849683010403a46b98d7219b4003c073000e081259cc15b1e9a416c0a58013000a429a59ac2af055a03a2598c4910e592c2e02f836495ff08e41764afba20617f257bd37f16692bd660b858117311eae3d5925a95df028c9a94ae180aa02121e5c093012e0f2a55ac0970911049e2e685cf024d2aa617a80d701b20c24a404aa7820202ca276c4ed069e144a548ca9115fe125c5824aa1a20219a254fc53b0bb92a6e17c818e953313bc0f58514952b17442894a93826e061a548c48f09222bf2533cadf14ce26ea0efc1df05812a3e125830e950f12ac26a4a818c3218545774a7d8c2e18645704a79812a418a53bc62f031d29b67da8ebb1ed5294604b8a5086470c8c2434a6b9ef23b0c1288fc494cf431c8aa824d15b9297e8a1817694b700c486e4a51866200da1d1c3a309da0cc428c48f5947a3b747688dfe91e323d422d88f0947b28ac70981611e3528ae0aa81571c51289e1488246943715d411949fb9a5e032a4f7c337073911d6379865108ea0b824f6d29b237527ae14a820a926b17bc166492f884a12145b88488924f47bc16049178bce47f488a490b807a01d23a2c7451c624a547b148ff83b6089a47ec1a308ad23667e28f7904963eea431c05b19911d16431874491573f2c73582191f45221e2f3900690e3019c96a486fa11643641714863843e084c720486190d622ec22d888690bb400401b8133088906960a781a4903b02b41e4476195f62bd422d8af68e8b3e2494a8e568e670afc19a400380d2000a34ac05f0285048637587b0823f047c09085dc8ccb2fe49c745b5840241ba22ccb3109262d82200c0a303150fee0d18308877f4d1c95d434585fa368a163d3f116dd00a600c802900d60dac1c240ab828e02ac32284d509b216641fd840105ea0b1c2e3874524f50b1e17a83be83ef179c8de843126ed02ae0a380ab083229bc05581470832491c5ac40ab858e473c05586651566185426f8a8903ee179c8928a9683ef2a6c2f5912481570b1c0fb91cf068a02ac5df913f239e16d45f040ab868a02ac22c87331679116626f8615103a2e921a2c14705ea18740c5845907860eec24484870b8a133a055c2f5028e1a548ee83ff09a616647fe8c1b031202ac2ed85cf01be519c1a2856907011a5634a8760903b16f459c4761977e117c49c4695828e1f4c89f869509be117c3b085bd12491d8622f89270e67123c3b04695828e1f4c5d287d309be44fc2de8bc48cc315444fb434b94ce117c46c42c7a39e0b1c55c8c1709be2ec434a834b0cc22f9c2de8c1c8d2b2ec40a387d317862f9c2dac48f27ed116617a84591ffa176c24480971836037c2da4459828e0bd499b84d2858f0b1c22c8146858f0b1c0a38641239e1a545438ab70bde1f4c54a848f0c7a1cc624d84d48d2b051c32087d30bea18242408733152e103424784df0c2a1a52163c147058e116684691b0883345ac20c42c7828e19048e781f70bea1824240845916b2051c32085f50c1215240f292250ece1b941638433086a424a22cc733177d0efe1758bd108b2418a189c5f70a7d07de0a382f50c3a0c4c2f181f70c8a18dc2c9831303ee18740a385e305ea19141df863683ef0c4c0fb85db0b9e0af422281370c0311546da844e86bf0e1c9d28ca683ef07dc189814706be44fc300881d0e62106426f85eb0bfe1e3c42e844508161d5a42ec7310bf204a409b82d7103a1d7c36e885d067a0d1c66883a303ca3f8454b838d14f521767ec8501058d180618981f70c02216e3c7882f8dba209697a82c2903b4f24537441986a20ffc377841909b218b41e287f509a5)))) (q (q (ReplayFast.packedGroup 6 0x40324d9c12d136524ae22d845f12553ca64e3845b136126b62f085e3135a116c4e14a0b8b7e171422783e7070d1fb609486330bbe4e5c3f645c78b8e18cc5054b518b7e17149544a0b94f2477a1d0cf8f07423ca422f895311aa282c2a485e10bbe2d443ef4a0b8bc21ef45054f298742177c5264b518252170c2df86330b8a1154227853d0a86053c7d443a19f1e177c5a88551074204b449e43a18aa23ca41d085490bc2170c2df85df0b8a22bc3ef838708aa113c29e854300fa053c1f782970fb90e862a48551025217842e185bf0c66177c2e288af0fbe22cc22a844f0a7a150c4f0814f07ce0a5c1d080e89e53177c5ae4b518a9204a42f085c30b7e18cc2ef85c51e522d444e88455089e06847da853d0a863ea61f782971f52063c7d1c10502020e1a794cf8f08b6153c2f08b4f0b8a16fc2278455034215242f085c31f463eb41f38faf1e523ed62f085df0fbd3ebe03685e10b8616fc7d480e90a86222a7d6c40317dd3ea603687dc9f47178431584d917dd3e3e2f085e31f1e2ee42ef85e30aa22f0a7c7c5e314453dae315840309b120f6025883c9ecf07849d145298be214a2655ccab11fd3d3616f830f04564ee27a5c5e32045120e19b8483074914160f285049e5708ec1774f29a49214f2792c1e10a093c8e2c785149cbb17ac2a7908323f21d0a4f7c41d13dd38e678f8e5d1c713c7e78f8219042a3dca78fcf67043e3e3a0d9c4c503653c6e03180f704f61aea694c1c121ad2e5e3c9821f1a512a9e0888195172d013e0278aa69e2b01648a94ed193f60cc40654eb9882a44ac221805f1b8115ce22d85729cf744ac02f84429cd70fbc8704e5b8da60aa272ac58d0a35393e31981889c773f342918f909c2b0f849994e1181da01da707c293048d38362f890829c17425c16f4e079c0e3df47e482131f3d381e7038221042e3e22703cf6f04363d8a701ce031f5a3fd42938ffa9c07380c7d4851f1f5d380e29185211fed2d5629185271e29256e7488e871d260f840dd832916a920de2558c6c8fbf20dc3ef8a4c906f20dc51f854b148920de2a7855118011f7e605854d18251f7692080e88f53086475c4793807e3b4239dc22500f10c5601f8074818b02648f98e6b22560c5439d8c2902a60c3425d85e3018a092482f858f0fba1e4c3d447dd81de011441b809a818b39ac18a873b018a381c3d446799c1e059c0ad8f28818b12ec1868e6b0c8a136426a83150e7603140228679049e042c3ee815b02ba470472a47dd8fba470470547dd82ce3ca418b8f2a8cf303bc3ee87df0136368433c86ab0366065470881671e55031639d83150c8a1364735830d0976380c7068e070f520944062895b043e08841bb8e149c0f44ac39d815300be381a706c0ef1cd644ac18a873b02a6017c18684bb032a06cc353913d0d8a1ea4703ca5b0279380e701816702b63c92701ce3b1c1920de33c86ab0366064c70147a99c0e059c41b40c581de1b143d48679018a1aac0d94e3b82ba396a703ce3702ba381a35cc2190d7138d6018813c94bf00ec04d47eb892226fa39dc73b2256240409b89928e770c3425d80ef036e1aa439d86490c8a44ac26c8e6b0132109c1ab83771d861fac52f813703c6273c4f08e1f8aa2254a52fd1f311951fae2328e7a862b191489584d509b203bc735830d09763c6c0db86a90d4e4484324873b227a1fac96683148fd70474399c16b1b690c5632284d91e3e13540d0811d00da110402f84bb062a0c7c18d82f90e660a343f586b28e670c6c18f82f705e2042c17c81a100da0f9c2f1844d23be1ccc8cd803720a6297c20283a706ba02744a7803b1c69297e21383571d8611944a78e36862b191426c8f1f09aa068408e806d0882017c2f18f2305f20bdc1788315027a113470f922714be0a6414a8733006e414c7618e4f1c6b38ec71a4e4f808a1b14727809a9c7738b471d91c91c653c8e32284d909aa0c9414592270d653c7e30d8629205e032c61f871706493c6e32284d502a604746da4f1787d649fa421c19502b6210a76ec1c90a6a082a70fd1d118a534a669482a69c07380c70f815b1e2d14c629885dc9da3087c0394ecf865e0f641ba4ec3807601d2701c16702ba380a75dc0d101ca101247cc3e511f11cce01a80330e6539ae322903309b1395e02981f503de163c2894d4981fa3522714c4eb0aae1452147c1c9051e195258dc11d16360542709c0d3194d37fe45d820f024a40fa6d1c0510285003e0078375002200543c24d638b06168a697c33116e133eea0085a289970f8c1eb84ca99bb019403382ce8b6f0a5c10744d1895a1344245434585e2121424483eb06620d14a3b4505a28e16dc2824cc98c821dea65fc14d08a932e62eb848509120ce45b848dfa3b6422a46dccb911be116c46d4aa595162a9422e88e89973118422f8a828e9b129c0c091010e9931ae80084429837108422a47f58fea113a5fdc3bb22bd2fe63208608924f17bc4934be58a4e14847ee4be384fa4c725efd32f17b7291c5ecc58114292f4e2f7907f0efd2e569d98c070b0a2e520fec06303f922ee852820c912700f408980f503022a8403a488187be3642435c3d31b21218604a828f01d1217e1ec832f06d9215608981930301212e261819719c91a2601e8688907b0ca421a8340906f056c78f47ff81ee01da3e0c5db05d5) (ReplayFast.packedGroup 6 0x206e10d8e2c86d3007c01a8368901b10549cf46b58bd633ba011c5490d6a008c406854f113920460ea8dce901f125c8714803a006420416f47e386ae45b23f0c35720310c8e30d80db01ae025c19147dd81260254316862f04e91f6e10e82251de1183e127824d1dc5078e2c890228047078c30787db249a04a401180d701b6033406c87dd0a920b0c36d90050dce20449c7906f0b2a14842a088028c1f489c06c80d70612089410e802301b603343ee82b71f1516ce10e822504463d821e4d12110bd0c062918e7683c7489c90283c90a92206c30785b306021f8406c80d7019a006c6538309005a006c0f780d90416036c0f18d03115a209c45e889f101e076c2cb8f688b67206c2d983008fc3024c04a858f0fc10c0606c80d7244e0c022d9c60f1036036406b83090b660bc48ee87e28c1f206c06c802d0a92195406c80d7012a183c62b481b90360f222d9c0d901b616cc016820b1f1e148c71e481b90a61524439877b01b6036404980950c5a18bc13985af26da22e404a8823113a206c4544873812a0bb444886350c5e006c01681ef2289214e913802301ae036c06680d90fba152435a889f05aa38ea35ac0cd0046035c06d80d90fba16bc2a043c987921ad23f0c2f304e50f261e488b28c1f173c98f45cd9d0a140474843c9a446036c06c80d70046033404985490fba183c72983c90be6173467c81870fc61f842a687da87931524729809701262fe47fa83c90c11183e06d80d7012e17d45fc83228b9b025c2e6848b0be6024c2a4860f20820f26429862d07920f2c1bc91f690a716a444e8853012e22e444288a91ff221f240dc5971f7d1ad671986b501b2035c2a48e691c7a148c445889f1146225c2bf84df1c8e176c728881b0612190c304481b8c26224440d8ab50b7a21ca728c0d901ae0c2c7284e4781b2035c04a8c571ca138f606c80db0b620364016820b012e391c04a8e3d1c9a147c44b4e698b9e0364016820b01ae025462b8e51112e148c7214e5181b2036c04a85b31ca239a271ece3d0aea3932728ce510aea39b2734c0971cd13fd606d80d925313dae28e83749c6738cc4594e67a2420dd2729c0db01ae332425c4e338a9217cc06d80d924864a626f8c09523be0bb43178608906702544194891812a0bcc176483385e20bb2411c823115208b441946b59122147491380d9005a1954722801b1c66025472982171be21ad48974df1812a394c0498df101b2035c8cc82dd1ccd22467b588910a9a20327c7ce770a4239127b5c80301b2006c016820b1c8a085c719c1f51c653c962c691169c9f16342894cc78afe45a2638c27504ee4d546384bcb8aa23c924b8c96f091a25c25bac2f328ed23965ba88e5179532b62c7836326912f1e13a810301612d8e31584d8943b0cfc5c3454b8a9624da4e4c0f901ee35ea4d6c1bb058126564e981e112ad233e2f59146874304a472783a08e7f12d422745c7a866507c54e43a1919e04a439f81710b8e177c0bc82d5178e01b41d0862b029e272465689ad09aa2d8c24d8317259e28744ca49ad998e26b40f0894c995b177c6568fca998f177c25d845b135a32b60f08954939304a40b885df0292272422d92290dd20b342f789e4939304a40b88149195a177c0a4862b1392135424d8bd313c92d8e31586330bbe0b54190814f0b8e01b42f085c309b2135408584b10d662cd48cd828d2716331c5b1894e9a0301d44de81b6943b18ac26a84d907ce3dac7c78d9b04f2287414a8d0118be372c6a88de91b0603d46b4c2191c292f1e46781290e7e05c46b481490b8a16fc227849b0bbe178c5e98bc69ad3233c094873f02e20e840a48cac9a4717842ef855e998f17842ef8b3503e2157c6954cad8bd647fc1664c8786420b5250ec5e10b8618cc31585df0abe2874190919b154f0a349c54a1d8bc2170c2df85df1fea0a5499f473f919e0e842df85c52022233c39f84350b7e1714656837b1ad2363239fc8cf0b7e17146438aa70e7e287446783a10992401c0b68d9d1b2a0df4656c5e10bbe159239fc8cf02a60e84663900b1a5634440b68cad02222e8c3488699215e1cfc691927318de010c0974d2386fa11942648d22a017233c1d085bf0b8a402c808cd691b39402e8088c39201540462f0805303ea070c0f886330c6249cc61d8272a017233c0a9837b200e05b46c68d951b1e13241e984651b2243e439c50078b7e171422a4cc78b7e1714643cd6919d92a9e1d0862b097613646438aa71a0230e46704aa78212233c0a9900b0d6e49cc0418d1118de00e40b680ef154e32b2643c62b09b212ec46783a10bc2177c0249007201649cc2b281531b3a321c0b680ef154e331a805c8cf02a60e841be84651b3a1ce40b690cd1746331a803c5e10bbe34041be8564919f177c467816305b233b250ec5e10bc62eac0f08a1c919f233c2ef893c919f401c1d0900b117e3d9c467500b8252393a803c1290bc218cc2f1818924d93fee2df85c5089d3fde11b885e8a0b161c2824503a1a6140a7d4c62b1f5203a27fac62b1b360a649384fdd837609f410246ad8e7e1ab27e6c3bd06d53e8e1c283871f4627461e090da935b17842ef89ad13a103ce079885f075a43427e5c5e10bbe27427e4c4dd24153eee07c8b409f5f18ac7d6c4b309a92bee2f58afa9f5312c49384f8f96a218ac26a84d90966)) (q (ReplayFast.packedGroup 6 0x30e474e48719d061e1607a816700e91ade88f8e208aa70a0c50d443b887621c42a987851d1d154e7458e9d02123a4c74f90330d6e3a14110855290e301ac1f3810903323a7401180e91d26466c1468e8716aa15044388a0c887704241f38e931d0601ac0cc8c391d0a27a474590651e323a44074919b06520a347438e9f1eba10ea4f4d033187204241f38e9300d606647488329191a3a5404b80e91d1a3b7474180fb05363a148148e7f032a00341f08e9f052e0a4c7438e8904da084c4f4400d801a0db2646ce931dba3a0c07d810901220f6474690291cfe065443e49e9849627a261dc19904f209fc7898e8a90e3085c10d8e8518763a2a3f2c72b0f411e8e07e8e8283333a4c0cc8c8d1cfd066674c8e8303323a5c07e8ff910e106663d18e8701a206646f58e830fca3a7475d8e8b1c5a085c7468e850d6e36ac74c8f251cfe1c4482d88709c5b3a0c74c8e2d0d32323473f887182ba21c2716c7151c5a3c963f28e9d033237ac3d18e8706f23a4c748852326353aee3f28e9d1d061e8c7438191043609f407d8e930a4640540074e2d833237ac06880830042007435b87e51d3a40cc2e680dd01ae3aec7928a3e8fcb06646f58e830f463a1c6348c650fca3a2c13e80fb1c591f961be80e501a2038c15a8de708121f9475d4e2d833237ac1be80d11c5a40fe0a980869c5b410474d90230ee206646f5837d0f463a1c03381910d76416c71688711cfd38b60688e2ca05305b40434871a34606448ac41999d263a3c740808d1d0603d40d18e9b033e39fc8d190290f463a1c0c880e307be4bac438819920b63a2c140866d1d12465c7428257209540a60cf91b2a02b0f7c8208e9a8f471e8c646c19f1d1d1e8e8148e7f191a3a7c81f8deb202a1e8c7414c8d81c6195481f8e831bd639fc0ad8c8ca07f40fc820c1a31d1d40fe071865501a2007c653814f08ad40a606880e3207e39fc8148655003e38967128ca6a07f03440718655003e40fc0a98ca7202a37aa81fd0e51d26038c32a801f01a240a4041828f1d12023c0e6820f03223a7c1f082830b563a0c1be8e9701fa21f2814cdeb01a2038c32a81c11d0a087c74582b71bd63a3410f8e8b202f0c5c74748fd833e23f2646cdeb03220704742803f202e3a3c0cf8e831cfe468c07a8c8ca0470f7c74950179d0a088c8c88e9ca02b3a640b38e828f470a3c7448283011e038c32a81c11d0a073400f820f0b2a064406887a301063a4c1f0887d01fa3a5c1be85aa8f4737ac3d1901187c23a4a7c7c27b1f1e3a2a805c28f1d113fe645f872b0d313fd649d8e849f9b0f4c39391211b21154e74883290aa53d867b081b49ed3042c7b48e969f1f042c74b8f691d263a0c0838deb02163a5c0758b389ed30f4c7494f6182a6056c0a88e7e999709ec1258b97199608c26c0c3d51b013d7608486b71d0a084c7a2ce8d1d1640c47474f198036025c06680231d2a3a74041837d1d2e3c3c7494f1380d6041c074469d84fa0a04745869d1d113c3e07e83c90e4e22fc74c4edd84f209ec13e827f1d123a1c76e8e9e9e070fbc1f68e9b1d2a0244741819719013bf61ba85231d393b2e745821f01fe09fc61a82a904963a22759c3171d1927c67448e851d1609b4125822113e139de1be80869cdb03e403b4e6981fe0fda3a8c24b0ea139961f083728aa7147c2e682b927be154a729d3db010539469948e8489070fac2414e47811e4b4271fc08f01223a2474a83e5234d1dbe3b78c4b81f63a0a3b7cc391d3a0a141f085271c7a0424035800f03223a3c3b78e9b07ce469c6254e3d8436084c10c8e9d1d0a37ac71d8c391d2d38ee29383e11ad303fc74c8d639d0622fc71d872698cf03fc1428d6898a73a4447cc3b911f1312e7448281037e149c10286bd0e2a35323c2c3e721c11dbe1f185a70a42086c3b78771811a3a023b7c27d00ce1e1494590cb037206fc74282491d12312c62982e717a1169e0cb8e828aab155410d82211d0e3a1485b8e8e8aab38f428f827f01fe0f4c0348c67055238fc1ba871322421dbc3a987270aa6155483585a71ac649941fb8495280e1e743d78771226e43ac250909c9c7f09fc07f8e3d0552147c1e9806900220dcc38991210ede1d4c39390eb0aaa169c6b1926507ee128424a879e9c7b147c1e986d31c7744841b94e3983263a02719c0f51d0538c67408e2f83263a0a716c0871c4b05b47464e218a4e0ca41f083748a670994431452f8a6614ba700d4852326514a462c8c3118a116c4664df388be11845d54def9eba38940af8f189bdb057c0b281671d952a9622d898091b7236c5524dcfa36e3c3a677ccef1e260ebc74b4cef87620ea474a4cb586520ae24a6c07f112f225c6cc44d78bc2135a45fc3d326111ac669283a1191d17062e086b0917301841b5478981da1e22454c0570289228e02d85e10bc60cc47e642438bc2178c00f8242913b03e41fb8cb500e9225e1d08c9891233164445c3a11845221661a91d504e921f6874800d00260db2439c8731efa3e7c10a8e6490e721cc10e82171c6121ce7b182231c811ea63d488731bde086c6f64873843a089475947a99d7e1ea46f948539e8a38847154827917e25340d48944904712e419180e88fb73c0c3ed8e0104323bf23edc7db043637ea40dce39104616cc40d8e39104616cc71748239c72088411182171c7d) (q (ReplayFast.packedGroup 6 0xa34745412585623a7c0068e9d004601ac0cc812501d20fa40e88e96824b0ac409243cf9d260ac474f800d1d3a008c741806b03320a36064828d079e0adc74b80e91d2a0c343d183d307de0cbc74d8375032e131438891210d561c9c0da83f302a646dc172c055194d0ad615885b71d3d0ac60068e9d0562147c74942b1801a3a741588e9720660ad474382e51d0a085c4ad42e585623a5c74982b51d0e1dbc7458e8d1d1e0a2c50d42b5856a30d4744800d1d3a4c949918e8b04da3a14110824b13e50ad60068e9d0b2a008c03580bf0a820ad402981c1006e13c42d542b58b2a00342a082b11d2e40cc274828f001a3a741588e97206617347428e9307c23a4419483750e1a44c4084802303323a244f881bd23360a241f28e95056a09242a942b19d323a4c3d183e11ac50aae13e83d30a4639a43939121193a35e2006ce93001a3a2c76e82b11d2e1e8c74182e51cfe3a64008c3d3032a0574155801110f90aae0ae82aa801b3a0c78c843b001a3a7a21dc2b11d2e3a0c0cc83cf1d263c3c74a400da0ca3a440838e831e32122c81f8e9305623a5c1eb87a31d060b9473f81951e1e0ca4006843b08ad122e8328e9105623a5c7418e931c423c3c74d8b551d2910ee74a83eb18750ac6172810906fa40fc15843cf87da0a34789438f9d06132474c42e59d1a02fc0cc816d02a10aae0ca800c85230f4c67341f99d060f4c1f78e9b098a39a20e8ce931d0e09f403487a3079e38ec7818e9e83733a7c1f68e9507de3a6c197809100d21e8c1e781c91d1209ec2d390f68297199c3618e8f01a6473474280eb0332082c61a81b919963a22093c03f10e103060e88e991d3a3a4c28e80c1021237ac0938e8b02963a1c10c827d1d06312c0b3807917c619bc81186d705563a6c1868caf1d1d074606083e90e39052e06981f881830fa474e819905223a6474e8e8d024e3a2c0e882e51bd609f40338e831896059c1c783771d2201040608e8f087638e40a5443b80da05c43dd414b87d206640748e3f029632a21c7c3e903321fec3fc80c101d10b961be80872052054c158c43b08ad07461f4819903a23a1c10c89e91bd50a4674381d1852e14d4934418383a23a240c18e9283a30f7461a90f90a3a1a8c7494183852a0cbc87c86c307ba15d40c191951d0a3dac8e6418387ba0cbc87c8e8b1ed64c92064c10b141902ee7418deb019202ec7a240c982960664064828d0d65052e04b8182817703040ad80bb018e02fc0cc806f1d0e08647478079195e19b4186830b0d56468c74082dd1ec212ec0a540c99d163a3c7418deb01923a1c06081d1033203048d18e811bb2052a0e8c149079e06640e88d650a763a4c1ec8e9513de1152064c0c102b602ec06380c9017e06647478caf06160c3416e91a31d02052c25d8f611aca1aac28e86b88297031c98c846921f6052a0c1ce9507b23a4a093ceb31d1d043e2938e3d001d02fe05f8127183502fe08780bf024b3a7c060c2991d1d02fe08780bf191a3a2a05fce9303063a1c62582911bd600c4091812505623a040918125017e00c4060820c856331a463282251d3a083429b85308523043c069801d1c49060e0c18e3d1d25060e8088067189638c40878e81011a02fc34187f11d1e0a4474481bf250a3a4a087ce8309163a7c8088e8103260b9474380671d02023405f802b004a066415880e901d61aec350838f1d2a3a3c087803306160b740c1846907490e3e749848b1d3e0b947438527071d122e15885ae871f0e3c015802503320ac407480eb05ca3a1c74080bf07b238bc007438f9d2600ac0128199056203a474782e51d0e0e3c74f8e3d1d163a3418b8818871f00ac1728e8705621a7474e8125024631a4632852f0b610ac674782e51d0e019c740808d024602fc06a83cf09160e3c29c8e930d6e38f47458e8d1b5e0c5c17782b08a733a4c1728e8709160e3c74483cf00ce3a0404680bf0a721ade74f83ef07da3a6c74a819b190114e60df83cf1d0202fc94285270d7a391c38a819b153e3a6c19783eb1d29122e74782e51d0e04943d185391d2e3a7c1f383e51d26122c75d86b71c6637aa35bce810f463a5c1f28e9507ce3a6c23b8e9f1d0603ec7458a290d6e1502514ce871d26149c5144ebb9c7a3a2c759d0311d190e3e71883cf01aa3a3c1728e8700ce3a0404680bf0d761a0c87586a10fe244841c78e9f1d26149c54f8015250a38f47458eb3056d2a7e1e783748d470cbc1ba438f821e00c41f783ed1d363a541c7919c8d3b066410d821d1d163c4c6f54539804a00ac0cc80eb0f4603a41f48e96871f0b7412340c198ca31a40608e9f07c214740468e31216502fe05f827905cb00c432a40c18a722a7a05fc2791d0e0a1474f85af1d0e3a3c13c819906160a1474f83ed1d2a3a4c19783ef1d36009434e8e9705023a2413e8e8b1d1e032406080bf021e00cc00e802b05ba519c1728e8108ee467434f86a322421c2c1c78e9126163a140dd864f007e37ac8328efc8d3b0a1474f819907d21a72729c4c107aa22726c0c1971b0138b610c87fe9c433a4c7e687a096ab025c0cc83eb16aa3c4c646c28b1d1d2d561f88380894f11a42534a1b820e461a35bce8306fa042c0cc806b1e32283474f90651d2230e47428a1b1d0e06ec7498f5d0d6e4a1250dc10b06fa394a506c28d229127a6109821b1d0a) (ReplayFast.packedGroup 6 0x27c602e909893df03bc0d749ed849a297a149c29321dd27a60ae8d1c92b716341ff83530789243e1be837b2191242614a820e86cf0d9c62d489389ee157a43ec595077d21c609c8359088d2186275924f234a14f21b9c64505f2460c1b9481d868e110a402c59122151fee26e85288ff3156c62747f1a4ce0cf49d4878f176e1e323ddcc130b2e305a38dc08f0e351ee6255905511f2134a3d2c455023a18023d1c1fb20dd1e4e7a38f2102b63902399c4dd09150d9e20a912b0886017c1b38033089e1ccc22a4771a11e0b2a3b7c41d11751c762f58cfc8e33078481547138c3219421fac3d307e91af60f292288d73118488a46b78bce1a8c84592790f6a131c659469d97a61ebc3da86dd0de61c0c34e82c28d47126c886469d862249d4170468989264f12341c3d3167119e60ca81ae8cb3058c6a445cd82c633fa27ac16111250f3e1e784f520f241da2dbc3531ca90e961f583a481770f7405d45b181320934536439d87020f941ce45af909626f43c245a782c6352485e8cfe8aab044c344454187b646ba29dc18b00ae062229cc05d00b2063229bc7191a060ba2298c057016114be22d90f089e3014c04244a98afe2fd2245c33f25f110fe17d8188887748c428343a586620e921e7c033004204f21c8c12d1361060e0c18ebf1d62092c75e438f920a242422d890e86e719148f642b58b221012158ce6b0fdd0a3633c8dee840b0d4422441fd8b1e1462057c105015d07ce2c8881c83a310fc4f641b9877a51320ccc2f90641060e0c18fb7049e3dca0c1c251049a3db20a5c3bb22a600849d5412781fa374a05dc32b072102d65a58cdf16b900561dd80b4801f0ef48e9400d801a3a1c00a8e7f0176003c7c7900a801b3a3400a800d01763a3c13e8e8b062e04360b882d28177043474980151cfe00341e983e107be3a5c74f80bb1d35043600a8e7f001e03ac0068deb00c63a0c0ad81950ee21c14333810d000a43a2086c00f01d6003403a8dea8183034c32a4015801a37ac741801502ce3a6205fc4c50951005600a810d1d0d005674980bf21f2003c00a810b1d2e03ac0068deb07a6353442f83731d3e3a5428e90c11d120a04060410d817e43e40078015001a37ac992851d1d263da466140bf9d3200346f58015017e3a1c33381271fe902fe333800f002a3a0c0858e9701d600346f580bf043a085474e8e851d32059c5a08e9119b23a241408e9307a603067188002817f003c74180eb001a37ac74c816700f100567498e8b02963a1c13e800d1bd6086405f866721f243cc08680c1040a00541b8410d801a043400740bf801a37ac745814b1d0e086400780eb017e066415a8150829702fc0cc81511d26054c745800f01d6034c0068deb0296199c3c98e508297054c745800f01d6034c0068deb21f24ca4086885f1d0a3a543c9814b0a3a4c6c629400f801e3a4a087c0411cd9003e08780c7001d043e0c18e8703723a5c060828d04fa00346f5821918961962060c5270181003e0e8806d001e0f640f98e94801f06e474b828d03063a1c13e800d1bd60864625800f021e030629180c11d3d07ce0dc8e970332322c0dc8e97051a060c743827d001a37ac10c8c4b1c2a3a7c06082930a463a2489786bd21e61c543338371001238b20e8c1b91d2e0a340c18e8704fa00346f582191896074428e81f31d3e03042a480230cb20f7c74d8e8f1b364b0c96f41f3851a060c743827d189607ca0e8c28d03063a1c13e8c4b03a23a7c0f9c3e1021d07460dc8e97051a060c743827d001a37ac10c8c4b0182148c3d28e9521823a2489790f30cce46cc03c41b9851a060c743827d001a37ac10c8c4b0332319c0e883d31d3e196428e81b91d12025414980e900da39fc0fe87b903e507f6747819d1aca3a6a0f9c0631a7906e60c18e87011e0f4c0068deb051a09f410c8c4b00c638c469e418383060a54747418380de0a340068deb033206e474b8c8b1d2a3a4c1e781b91d2e01bc0cc81831d360f9c43080e91d12008c06082b083070f6404881b91d2e01bc1468c4b001a37ac0f980c11d3e09fc0c190b303fa147401f91cd1d09060e0068deb017e06640ce8e8f1cfe060c0a88667056b054c03c41f3851a00346f58199004603a41f48e9f0a3e09fc71887a4837301bc146819903e63a7401180e9056a3a4c2aa81b904150ad674e8e930a3a00346f5828d0aaa3a7c1f783ed1d363a546db91210e4e1e8474141f3851a00346f58e93056a147429a8e9f04fe0e3c0f983cf843e39420f9cc4b001a37ac73680390012010401f836f1d223a14389851103821b5c66681f2871f199c87c8e64856b3a4c146829b001a37ac0cc91cd1d0a00fc10f8e6d0cde1b5c765820b037249a2146c28d1d150ac674f857510090a361468c8d056d0aae147893b04e90a3680b8e8c83f300fc092cff700ed0036146851d055600341e78e8a801b0aac146851d1d260ac474f800d1d3a008c0358199024a3a5c1f4903301d23a4414b829306523a1c744821b1a2644ba092c2ab051a147474982b11d3e003474e802300d606641e98125052e03a41f681f91d2a1c9c1978e6685570a340838e8b02123a5c74983d30a3a35a2146ce93001a3a7401182b51d0e0a3406980d5020e042434e8e8b1d2e0e3c155428d9d26003474e82b51d0e148c1588e9f00463a0c0358199024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fda462c97513450fb61f6839e90934124189440981a20394204425b89ba078412d47bb85e20ba23cfc6132055030606080828ee317d42af47518722232a398c3d71989183e307800c8dab0c0ca338ffc8d8f0c0c7e846b7a0ba09c2039c03d01ea0584039464f85663f0a2d2c08f04f643aa296c62d09b1141e3dd8c1c89cb125c19f93b10915106e20d813c84b715342834233a896175c5c040c384660bec06189e083bf1dc418840c384b61e7c3a882fb0c5e0bcc35b893f0ef615244d8895313ae25dc20686170be2383410086e90dda198c37586dd0de619443b687b50dfe0b0416181df265a0b7c27284e309c250bc187812b232a0a7c36386cb0c9e1be406180690b4a14b212dc25b05f626fa35bc25b05f626fc17d8731138e0bec11989e10c5e0bec3bd855712a60bec4e782fb03c20b0436d9005285e278a119c6d50466092435b82c30dca1e5c4ca90028d6f1d44119873104b60bec17b942b0d6e4edc57c8b0904661b54398825b05ee0beca158d970c32421417d82f71306161458146b78e62096c17b82fb28561d4411986b70fc22be235bd3b7160a0b0c37187350d6e25f23a8c73105f6271a36ac2f30e622b9417986d504b608cc17d873112e21d4422d8ad48ea30bec179921312d91b5620a825b05e60bec398897112de185c4b48d970fc225ac42489728d6f116c90c46978bd2153c2fe46918ab24b122b9cbbf0b022daa119c2330d6d136e0ea81fc84671cc417b82fb046604a426d912b154a2c2226dc73104b60bdc17d8233285618642f5857312fe103491591b50eae17fc0ea84fd09b61e3c4c1872f22de07f22b9c2f704664bd458442338bd608cc801934d23f61e3c3c6879717461bcc37387030d2e0b7c165830f0dae0a0407d8751245508ce30c85eb02521cc412d82fb05ee092489589a913661b74379875b05be0b842b98afb0622478437f86fb02b209c43758691059644c414081bf046615bc32b84290daa085c16046d585f625222b9c5eb13661bcc1708b6102260b7c36e85f902c623144e982cd0cc61bac3cb86ff0bfa0c3c07d827b13b20aa436986d10daa1a2c88086ab19fe21540d78573025e012416049d984420b024e9c1290292272e16a8172936717ac37486fd0f1e45dc16582cd06220c3c5d180fb18cd26ae6d88ba2932b17ac8f882c30db61b9436e86e722a21e5c37e948b05c245dc188830f04fa2d8408b815d01f62e3c8ac498b8db6135480284368e631cc417d89e28e6318bc398879f049231a24c3c15d1be9261618890710e8526069b189b492f30424653493f882a3192466ca9914751e7e17d82f713111a2634486a88d6f0bec17989768d13441c13845b9821239da228c41508a1131e4d988cc84b718bc543893f05e60bec12d841d090a126c35b84c713ca18d44e58979136a1864249845b0d121d6c8158ce327de16e43d781d50a9227648ec92c51301131e17b82fb04b624fc35b89e5225604a44c582fb05e6272c4bc8619058617ac84286dd2472131c8d046b78d6e0bec49f89e08d6f0bdc17d89890f3e1adc3cf841d090a126c17d909d24f21ebc36e82c3025210cc89c89aa8f3f1074242825b09361e7a4c0c50113a525ee20e845292eb12544e3493f8bea18bc30482f705e60bec12d893f0aae44343e9849b150225d44c38b1114121c640f0929312f525d62a4898108d225d457384690d3925d64ba8cc712a525d634e8974930330344ef899514bd24fe2fa841d08d2113c24d91e7071624fc4c5898528162c624bdc97d0926260249fc9e30d3a25da3b0cbc509262ffa351cac508b62b1a335cbfd08ba2f0a078c0f10cd5096e17b82fb17f632044bd82f719022c7c20e825b0b964b0c661844e84b724fc17982f706061a8c640862f0fa632cc31a876122e20d4c16a85190b52096c7ea8fb90ad62c623b0c93f05e60bdc1818c81163e1f4c20e87610bea113c22a8cc3893605245e94cb385ee18bc2fb8beb26561d8616a87611fa532360a692c28d3b1a743bf4c8185f6443424d824918d2278a351c2f704921a8c4e2cc190afe3032351c9c50d4631a63bf87af0f621ed436e86eb0e060b0449a9297062241bc1618ba301f6084c633c27d171f447434b493f883a0bec3178c65127d271658889c38afe2c6249fc2f705aa2e3c17b82f305f624fc31791e706062a1c9ce8fd31fa23d5c26489c30afe27125c7c41d18d244e424481290c5e40641a38c670ef624fc5fd82fb134a2fec17d899d05861b943cb8bfb083a15fc9d48b71271a2e3a634c93f2846479a633c62f05f62fec2a4841d227204a46328c4b134931962fa8c5b18a73ae422a4c4b8bd64b22623d0db04d930ee2e7845497f7160417d89da97eb39745de49d3a13a274a5f1c2e105be09c486a912e827304c409c803693df064c4f744f5832613d22d7c0410b5d004607e8010917f03f445f480d8bc620325b4c5511ecd16ce2d98f1e96ab023c78d473b81ee1cea577c2f915dd02ae27b80aa83a7184c0e94b4b821636a2533d0fd14cd2ba60498ae8968303b47614b3980763842017c3e517f5006e017801a9553105473d49d1820a274223ac61908e907de2bf81f6953f184c9df45bd8c2616f2536c11116d1297e2bf8c4693cf025c4f34a2b87ae4572514c6290315286e3178a86941b03dc86149f382b228aa00dc01b1551) (ReplayFast.packedGroup 6 0x245e3f384d8920722341904817892a124c5b3480d8c2642aa3eac6130c2a30223d6c7bd0f591f3e4c6898e8f5b1fc43c786dd0f5726445a74787968a1254595472f90ce203235ac4ab12f513e65a48461120506de22f81b680db01b45ae40b5a00a02d43bf418d893a4ac205ac49b260901b64c987bd016a13e417c86b516be1fc4967879109364e1440b812914de4c140c680ad167a01b40678b2c8d6b0be45a99459270913e65a787f10f1e1e3436e86f30dce2b0c2f582e105be0b34165828109f21e6496783e315f22bec32f917301f61eb227cc5eb25921414094843f14e102d65ae8993166e2b0c5af8b4f016a13e48df86b50fa64df235ac5510bce17fc91c89170f1e1e3409686f30dce2f8ca4544f996be13e43ea85e70e5e4dda27cc5e724b61eac3c7878d09361bcc37382df090a102c38984dd09be2da49e484758f0e522a05acb5f169e01ac23a8549016a2cf4206848f0c7a13e427f86b488eb2d7c2f384750e5e4ddc03687cf0f8f0bec056818a8e5f10cc96444fb89564b4a23ac5eb0bf61f1c5618b370bd62d7c93c8b3d0bf61e3c39792f7091e11d427d93768f8f1e3c397806b16662cec247921919c61f1c0948e230f9d0dce910837325a518f62f7875b0c7a1ba43d7849b05960b3431d81fb0292165442447f18bd617f23e3c7910f1e01ac036875b0f8e2cbc0678b228f9f1f3c5a74245a3a209122f4c4dd0bd21fc23a4c4150e9129463ec8444931b12444c64991a56e283a3ebc991092a2632036c06d0fae2ca251ed15323e51a0616184418252388a0e8c2fb03a104de340826e81bf2a4c09b844909b2016c1e080de84b748c412d4019803211024efc01913bd27c600c89f08273006409c46d580321b52466c01911990dce00c837289e70064279474980321d224f3c0191915032600c80c8936700647d448b580322dd2457c0192221208e00c8822914300649af4899803231aa11ec0190479223600c8b34868b00641a248898032294242ec01910b921f600c89e690cf0064a33484f803251da422c01924a920e600c91a6903f00645ad48098032366a402c0191b411ace00c86b281d3006407447e78032403201bc019006d1f6600c90008faf161459647d58afe2d623e7c58714dd1f2e40280aa8f8f123c24b8b248d2f0c3c115829b24ad18e631c91d8884b16449cc430583c213749eb936a83a31644056827481c30e344d9406f88b6338a036c585169d01ae3098b5e80530064998848504761092013c58d0799009630b901c80332024422869700de0c1400c802901c24cec012929d02860744013864300da01ac25e9171253e222409681e11bf23b340af8eee8d2f0804037c305003200a4070933b004a4a740a1806d00d601bc7048a3c860b0384014933b0fa9009e01480e10c86009a146c12925910386070880883df191417c8324836f04b491c40e181c221120d8c581243d05d61098c3681c303840e840278032009c0f7802905ee0c1400c8027217e4ab20b8cef11bfa085477140b9836e02e40d840e182ea0b64935812902e222bc91e85eb0bfa15242a880e1111905c6146878f115e1a5c44c817111690a360ba82d90dba00a4322926b003200940a282f902520c14162945303c2207c4468b51255505d6552828d0fa901be0378e091df500a60ba802905a51f161e9836c8f8711a40c045038b1e3d2a0b8c06d23764b0c24d887c821b2a3c16f40df8312333c0c3402980522112067c617166100a60148867019e05d406f80e0819f4a4406740e180d6492a06fc55d05a9033e3f380cf02ea0b540148867026e44d459f80e101be2232070c55b01c1037e14d802900de01ac086854901bd0436037886710122264427943921fe078410085f109ba161419e840b1a0e140a014c17500da01ac01487c30ab60434094880911320b0c2f8820118f900a6067829b02e2109c182806f00d6006401383870f8607441ff802901ba07bc06fc81b1011037617d858f2725033e3e1806d08ae126c06f80dd019e398c15b84bd0f8a0c24404806f04023e2a3e2c839252e22820b8c42700da01ac0128019028a05c23e1c2d502e91d562c284dd0ea905d63e18aa1051a05d455287d70f8e365c80c92bd0fc21f1419e87cb0f9d05d614687d9025205d43ea47d995420a3445791bb093601b4961842700d605dc03780250032050c3ec8f051de621f43e785270a460efa146c06d00d60a32552c06d00d605da3e1c06d00d605dc14687c29543211406f860d0ab60374184806f113245ec40440e181c2037c03785f325312a1e10f8e4890fb01bc96f938b0a9221f252fc05f09cd05d6035806d02e928ee0ea85b693cb15741ab86090c5a45b24efc5e10c3a40d49af44418bc6047c22089f093b331ec16749d389de070428a49b3970e455c2bb49959b3a1ef65ae850d8f7a2d3a060c05303821434060498381160244753497f95760a8458f42e985e60ba24bec2a1157125ce194897c8a1b4c8c4b9850c92fb01a41f0912292e74c8c029897292ef4d041394425884a108c01b497588b6288a286c50d0382014c0fa84eb1cad25ce0e090ce92e3276c2d5c581134514361bd850c8af32c442bc8b1c8a1b0eac0e0932300a607d428685aa87af0f5c1fb496f8c822a1a158c2b1019525b602c81f480e72154550807292d31574306493f90ea)) (q (ReplayFast.packedGroup 6 0x44ac27c854b025211849a744198a9201ac1af8a3d0fc617e420c912b09a204a45a99067210a124416186db200a1b9c5388451029224d49828be894e3126c255877f17d128f603587e106bf0d7c51a8bfb1479277e3f586150bd64c44407c80f149515465ea855114590d7e03589df0a9228944d1906d06bd277e5c78bfb13bd29a650a854f17212996523854f1821292e50a855117151f8e98883ff0fc5152e2a58930947b23542a88930946b2ee42a88a22929328fca428aaa90bb2a2496b8ad490231f3c4ba845b0aa22ee23e7c7cf17dd1fae6028551148d14b62a8857f148d0ece296854910ba01ac1d987e300d61fac5d489488a5b01ac42e83b30a9214b43f1c35106fd14b62fc83b3102201ac42e87cd0a9214b42bc8b532622387c3ad8a3f0dd21bf43c791768a5b14b43f149df926e153c46a485d90ba01ac4a48beb0a2e01ac4a4854916a6277c4a987ad1467188c4b286e528a528a651185730c461b94160945303aa3c8c54449df97d61eb4a1e49298c8a48fa408c94910221f84035481190222172462c57308b62fdc2c08b82902323144a485490f5a2042462c06b103a365c46243b3929201ac49483b29023276c4b289b1138e160c22d8b928767252403583b310222ea43f5497792ee251a4dcc48d133525de248894a90230ecc28bcc6713610ece4a483b312ee50f45a9806b06ae152489a8517025220424d1ca2506260a5c8b143b392ee26e41f8943d16a61e0c39091b5210a26c44d189db086a0ecc1c5838d20aa26fa4dccb53287a3ca48da499d8c26292a4bbc54912921eb442e49499c3e273a494cbeb10bb2cbc4a9481d9362124c4e347d7a0aa12ac47c937b0a251f3e2a88a388f5b2a641cdc4eb07360c4a3c3c445103a04e23a4c6190c2a27fa397c40d243918ee6f9892889f328d451944e9a11a13462fb8479882a1e9489544478066107c30043618bee11e21aecb3b12910c4e2fb924e80d701ac57342458926438a035c24506c217e4011854900d61eb42c78a99088e13b442e406b848a0b5c2fc806b05aa15242758f2306c22a640118cad0fb2163c28984ed14e213c432d85f7003244aa035c3610a92091416b8a99004613ac65687d90b1e13b4791835d06261f5c0118361048a0b5c2c7854909d613b4656806b0c3a1cba189c5e30bf229c482f82d909e2196a035c24505ee091416b854909d63c8c0ea836106ba01ac16086e50c462a842a4824505ae13ac79181d505821b6c80285eb06c232b454c80230b1e13b43ec835d0bc617e426882d909e2196c31d859506251346011863c85af17e43d6424589a217e427487ad06c2178c01185f7082a25dc846830305ae362c1228ac31f7113a62a483610bf21eb41ae89b9159e01ac20a90190f721f3ca1244d189a215241b085f90f5a0d743a4854906c2277c26885f90f5a0d743c38147211a23b427c912b02520b0c36d86e522a21e5c27492d7016a267247dc5eb282248e2268c54906c217e43d6835d13be1f3c20b89b90c8a406426888fb0911277e1b0806b159e1f424dcc361159e15242fc87ad06ba1f5c03587d0933b29942488a688fd71fac4d1497789d617dc20a8aa920320d3c4ef48eda5ea4d3a3a4c645155228f426c435d89d60d72189c5f7062624ec93e897701a64eea35ac5e30e9118f609c912a8a1b26e4248899c86c32cdc28684eb06c2152479181d50c7a2be450782c10db61b9436e86e70f2e1bf48bb463d8a1a0d842a482f709d6163c2898f2303aa264c915937d0c8a136431e8a29161606221b0c361166d18f62fb841f10c2113a274cac1204e23b21b0c4e90a1a152431e848f092e117c27585e126fa24045968b3d0bee163472783610c361ad420e9055258a053482988888c7b2b3c03585490c7a2d7a634c14100192e4e8da861513b528a62f0858d1c9e0f045148b60959f2d642c18a6e8c73516416144e989d217fe0ea922a89d314342a484e9258a16342be8b5318d21524962858d0afa13a419e8b530bd618e42ff84970f1e29ec5c986f324724b5c09492b5159d31a619e863918cf125c4d14c658db61b9c8374c09845a200a5fdc5eb036d2fb6161893502aa4d325f1c59b045d212684092d68f4707949e18665162a249c36d85950936052437387a310912f3e30c861514a92e3e511854f17792e06504854f162d2dd65b3854f17b52d9e608858117210d761ae8e4e96c319148104b5b8b1e417a5a9c6130c2a3062495c92b23d62eba5a8c49716ed2b0e5ac8ac3045a29ba5a4c5250c752d1682a84d1073d2cee24b8946966b153c60a45178a2e175c2214b33966625d64ba8a389667153c5f9845b17792cc62c788cc965f153c4eb4a4b8c2a292a563c033004242b42c78ac696572c942a78bbd09262fca594c28920952c9651c849314452c8e7ff89f6956330442c18ab0960b034c073840695cf283c2a78b56954330642c08b9a888f00741b18aa10a9213b42f080230a26175c2e885cb088d299e53380ca958f008c2a48845115e144a562c35728710e2601185490a260e2403d88ae8163034c0584aa5979e116ca394aa18046152428d851506c622ba494c92908b62452547c34710b9211e2c2884694672a3c5194a93a60a0fac9084a8f8a9e2fb2533c71714cd29c609c8444932309bc4b68272888f27c4223498f834603a24c6d10d1459) (q (ReplayFast.packedGroup 6 0x1c4e2bf8581159115be2f588030ade1c4a3d6c581092e1c722e0c0fb1a1d15de30a85ab21c515b6939906504ed07a62b682d51fc104be46785eb0bfa1e3c36e82c300921e3437386f318120b844018577059a045c0de81e90b8204ba218c43119f910ae2158cfc85770bcc53c82bb02711dcea2989448d030bcc15d43638bd618542098cfc85770aec11d9062869717aca29892e865b065c68741b7836e25d449c41b786c606dc46541f78bd6185467e41b786c6268c19685eb0c2a06dc01385fd0f1e1e3436e900503ee24641a585830e3a10cc161434b869623ac9c785950b2e203c47141f7836e0cb44d183630d0217ac01385fd0f1e1d7c30a877303ee160c38e8431091e2e1c3e9891e83ef009c47081f711d51dce0db89a306c6009c0ec89148d0317ac01385fd0f1e1bcc2fc88db028e4b5c478436386c606dc01389a6871f051c5694363836e117c4d1832d0bd6009c52c85fd0f1e1b743d6432d865a06dc0138363134617ac2fe878f0dba233c16181d503b249b42c788c111861a442149373119107662f585fd0f1e1b7416188cf0f1a1b9c66e81d886c70cb40db80271346117c2f585fd0f1a1b9c9648159126a26d2196c027036e260c4dc83630bd617f43c786dd05861a041c787910c2a1f4c196843311ca1c72196c9050ae6033c48841d9809217f43c787730c2a137c89b91bd03b2194408a832d19e233fa1c7c5eb0bfa1e3c36e86150bf20b0c340838f0b021c74219849512250d8e2f580270bfa1e5c381878d0dce1e3c37986dd0ebe1e4417d82c105861a040ea8129272e11142249139067a2e1c498858f06c63d3445088ef11e6271e2c080ce914322840fd82ca937306dc2f580270bfa1e3c36e878d0dce268c4dc86150fa6117c2f580270bfa1e34373878f0dba0b0c34081590ae624d4163871c9373118422f82c302b224d45d949a78bd617f43c686e7059a057457d49a3804e26662f5885b90b617f24c1c8f712eb17ac0db8027259217f40ac91fc929308ec11e410d8582009c2bb89f5021a27fa32fd485156506de0db802711ee23542f585fb0f1a1b9c3c786dd0aef17ac160865f0426522a0dbc1b711da009c2f585fb0f1a1b9c3c786dd272a15da0dbc8ed036d24be502852f14051eb6a298a028eaf15643d641b78bd606dc58446c9851e09ba143c275050e09da09dd28124c6063a099c13b026622ba118c8171755005e2f585fb0f1e1d7c9638b870ee615fc3c686e70de61b7430a90e3278608c400b46538922269a2bbcbc517da24620dbc1b711ed11c62d48fea88df160c53144138b022c0a118c57f20061e3430a85eb048a438a00bc04d226e137c30a85eb058607643ab8cdd065a045400b86530d92104c23784710aee437c1708283046123962c0890c91bf125438e48cd89c24f5a450c7d904764a22443c9cf0d7a2592430c9b9133120de4c481a9138d01b62fc806c80534914014440185ee10021ebc0ff07ad204607689ec817f0f5405f452d81fa14b20d9c0fd03651a0e07a8682901f156451243138ab20c4a3f5c033125d1f8e04689828f9f064c669467d8c52189c13b867d04e91d363098bde8e63018c65447218c3a22821a2cab506891a4e30988de8bff15fc54f43678bea0d9a297c4930a5d16f613f87308b63066c3a645798b0e16f2254c6150951155614d85b08aa305942aa4127832e049a05fc197017d152e07b8b9687d70fac41b452d87a6364a0d9c197036513e630c902a847b51d411e442b91ca2e1c5b98bc888334844549839e8767017c1b543a5804e33f21afc02722c21062122c4df237a10ac32b41f3804e1c72064c373211a0b62035cbc115ae4b5c546402781920ecc2f5802706be01ac2a485f90f9e1f7c3f5861503e6188498891cf0a5a2cfc17d80ad17722044801878d221e1b9c205922f271a052424d89c5059e221c0fd912c83e717ac84687cf1022091451a40c9874a01ac0648beb09d60ecc01380230a9207cc89f8a81028e2a642c788cd1e462b1c49743a580d603245f5835f07662b1401385490afa23142ff92c483e7009c035835f07662b140648beb08b2188c3ad86e50f1e400c013806b06be0ecc56280c917d61164275854912ea514c3d68a2908b62a8a064c06b06be0ecc562802714ca18542f5806b0a922ccc064922b14762dd2064cb2b1666438a013c5f90a96009c1af83b316a642342f5806b0a920b543ef87eb0af228d406483ff06fe134c25984ab074a4d9c0f991cf1fa613e4247855089f3188c842870308524ffc4a440c98bf2009c3ef85f706be0ecc8468a350a9615e43f58b530bd601ac01185492622292c4ef84970f3a188c84290050e061b94094842909f20b044e593ff09a64e4426a81d5029e25241fe80c90d2616de316862f04dd152e013835f07662d4c84685eb00d6191449484d92622292c51a83f1092e203c3c1872121090e262478b50804f1524035835f0766152c3f1908d0bd6009c1c4454b934617dc43084d287132e3c2a58b80804f15241ff83530b6e163401380ad14b60e222a5c54b16a629a45ba8a3d892e1e74816902b200a08845a447e386be0ecc5a9908d00d61524322892909b20fc44d18b8f14d22dd424b9085236a1e0c390c129086a0ede3908a9b01320eda2a5cb35149d13e624d91ab14e1106642e8bbe86bf28f420c835f09a2) (ReplayFast.packedGroup 6 0x10cc524455984022322294ccef1b9e3c3226dcdf9042637ea252c57f147d128ea2680cb21fa42ec9dd442988522d62180c3011c8a147c726447b84121974190447188e24a9c71b82191ee111c67c68a871ec90c06290830088830f34636400781ee09f415386d30c923274003443d807a00ec00641b581ea06d2062c853018a1ea2043c109010d10ce50b838d145d10a69b48b5e882739ac8b184d2871f039c8a743899fbe3e842918fee86bf141c238434b864a0c7c566828b20990cb620a912b0bea1e92170c61b246d0b361c4863e848b125424889b6836f105c20c8331091104be248899a821b087c3984017802e009c467812f03b604344a8412f802e04bc4b1810d802e04bc2f58027021a29842f580270bfa1e3c36e8244821b17f43c7878d0f2e1b7437986e70e0606dc0864245a8a6281a0dbc0270bd611ec964414b812a024c903412f802e01b44ed411b8b7610f2036c5eb004e17f43c786dd00d7478c21f4017836e0d2c00b812f288201ac0a98027059901ae035812f036e005ca2082450bd60d2c01385fd0f1e1b740a9806d1436052ca36406d897601b42f580270bfa1e5c381878d0dce40143c786dd0c2a046c2478cfd0b0651bc410830f130a4e3c49a859d09464f2c161411b8bd617f43cb87030f1a401454b887b17d221e41878985271e1dfc2ce82a3085101b601385eb0bfa1e5c381878d0dce40144348a89178a2e94467830f271e1dfc2cb84a3094a41bc151928a80d704bc0db8017288209141a5815300da051c2f580270bfa1e34373878f00d6160c9608a5708b6046a036c1470bd6009c2fe878f0de6217200bc245002e17ac01385fd110e1e3a035c5eb004e17f43c786f30c2a21742978ae525ae2a8a00bc2e10c2a0d2c12291cf004e04bc38e806b091e06dc84680170bd617f43c6900514e2134c1ff806c85c3185412291cf004e04bc38e806b091e06dc19680ab17a901ae0db8245025e42342f58bb901560d7a00bc615239e009c38e85eb0bfa1e3c3798147002e051c2f580270bfa1e3c379838f282e01aa122c027036e054c1a58245025e510420982cd936217ac2fe87970e061e3437390050f1e1b74161812b0fd2278c1878985271e24d42ce859b25e109162098027048a26644d842458826009c98385eb0c2a33f44e785eb0bfa1e3430a824482371bcc170934d03261bcc2f582e10ade0b3408d840d19e910c604a809304e9005e297801715c64b5c54e40178bd6009c21880168853065c5f1434b804e10a41a585eb0bfa1e3c36e877312b10d2e21481b7069642340138b090bd611bc30a8cfd0fa6123c586434b836e4234214802708de18542f585fd0f1e1b74219852f06962972219c5eb0bfa1e3c36e846f0c2a0d2c52c44299312104e0978027073717ac22092c8865b1074244887d164107a62ac839a82974154255814b09a504be0f48615004e50f4097871d1346145a097c1e9287a04bc30a85eb036e054c013908d08260cb467e87ad091e1f4c5bb4413825e06dc84681e9287a18542f5802706c62a4467e43638bd6009c50d90550956134c0a5828d031d08c627085970a5107a6013861503d2268c28b85ab0e3907a62f581e9004e17f43cb87030f1a401409784bb036e054c846832d0f5a2e6c9c7877f061e26142ce859b109a2144118432d8bd6009c2fe87970e061e3480284bb0c2a15cc3e9871d058e4e3c3bf830f130a16742cd819710d221942e0423181f60cb20f4c2310b1e268c09780270bf207a41b18a9109561074269938d0ac61f5a0f4c12f0462268c2f580270eae17f43c781e90dba415425584d326f623e426d82c08463268c01385eb0bfa1e3c3af8b091622287458141e98f1a2c2430a8b0d11822c5a0ecc1290bd6009c964412f8c2a009c09781d903d2268c55289970e3907a60ec812f0bd606dc0138147211a17f43c786f303d20e3c3d6823114e90e3e54192d7071d07a62f585fd0f1e1bcc22d81e914e608c696b86a283b307640978615004e268c4cb88c50e3907660db908d025e18542f58153004e17f43c7878d0dba076411884130f5a2c9c3ab82c316fe10a446644138bd6009c2fe87910bf22d942c080cf102a2e7a118c027036e054c097908d03b217ac2fe878f0c2a17e422d88150d9e15cc3ad41e98c2a160446f41d98bd617f43c786dd0c2a07a49da871d03b20b0c2198baa83d3185422d940f0e3a076440b412f83d204bc30a85eb004e23b44cb880321e21eb42c1895c825f06dc84681e9028e104c801878f0dba18540a98027046213dc09782c31186400c3c786f30b0651cc52982e1269a15bc8fd840d24e904be30a85810f5a1c7424a812f15a508c6013883f114208c20f4c1e90bd623b44cb857683d3009c0db908d0e26238c3d688cf03aa163c30a85eb0bf2205422c83a321e207a49778b7691c7009c30a85731187116438e48c189c210349eb4713836e4234061841320061e5c381878f0de61b7401382311142233c16181d502521c4c2be8f4c8e274ad438948a18f5a18542f5852f002e2df23d6c6150f5908c630a940f0e3a005c11844138826504c30a85eb004e2282209c1b7211a18542f580270bf61e3c46084130eb614bc24b8b00902b163c06185e10c362052460c615160e2bf42c0849519f9228620990f0886318542bf84312379200e013947319f9)))) (q (q (ReplayFast.packedGroup 6 0x11140948bdc824317bc16581210efd10a647b8b5716be283c2da86630f6a10a49c7490184022764a2948f78be6155c30485f316be18b43208e29168e075458a8927093612740a4897b167923d61009453054232aa36fd2f50dbd0a061408b1083db07b40f5803680f303d403c48ab915623d4112821d1f1523d672c821b1c85224e1d883438cee1c24890832905220d0c28e8892866b047419a89f091e718b41e648f188aa115c20e906091df0dec57048ed8aae3c8a475ca1f15092396013934291c716349a8425b84b64ada46fc5e110ed235e225844d20a509ae02c8ccf1e2a09ac26748d182823b6a430c04100ea3eec07a8f4890b7216c43088d6913323d46f6889913e6058c70248999bda261c6fb48618542239a42dc2a111ed1fee07391048fbb0a3c992826c8fb325444a1894b12823ef44a343ef87de151a3cbcf9507be3e720dfc067037d0a0651f82a1155506fe0df82810e351e4682985028e93186c212446f88de2c623a0cbfd09262f0a367c58717111af65878493161119860f281e113ed183e2c389f68bf7003430782511dfd179e0f281e111a116ae3168635064912565fe84951731142e24b87548a0b137466a4503a3a219aa20dca8f11310816377841b04090e6e3ec87868697037c00b432385f6062a143d175167104ce2d5891a81bf009c143834b073617e419186450a0a0d2c2f182870f96037c16c8132864714141a584f7028e473c2f387f1067a1e3c3af8b870a161af428181e1064629522f3c505089204a462545c787021592282c2870a0a179c1a5452f88ea27c2282c5c709ee473c1a58147150217ac282852e8bd317249ab45e7815a47ca2e3c28709ee1f341ff82d6850f0a1c0364475806a4d62191c7430f1a1b9c3c786f30bce0c8c2f4847505bd162661f81888a2f07c4036434b804e0d2a191c4df064617f21a5c34b119e078452745038a0a2ada1a5c5030afe0d2a281c7430f1e1b7495b8a4689cf1064143c1d5119d07f60fe8286883301b400b43a38a9a1fea122c24510c104be246812e86cb185c809436381fa36021aec44914450d160ed8aaa80db009c0364323a37a1e3c3c6833d176d01b6191806d068a2f2c52743458b0a2e6a191c06d004a3032036c02506464c441b1834500da0d721b1d31117de01b45c5434596d228e2191c3230a2e1d0c3c7861306c60d941a2835c86cb2da45114363804a4c445c59377092e2ee21a2c49706890d765b48a148697179c4a9935b13b50d162c2875a8647179c012885b139e4c441914333a62233f2191cbcb06ba4dda170c66115550b362e382c0851b1d0c3c786dd28a5091e17d82e0826b04d427341fd80ae091a0fbc7e70f9906de8f3916706621062099c64505f20d2a036c49526ed0096012806d026617ac013913f03f904ce09981f7002e01b40db8a81004e17ac01281fd819e2f6c67e41b78b1e2bbc17d8323197207f452f81b706ca0ccc1a2413383ee01b401280270bd650f40a3874919fa033e51c8495142901b60fb85e100da163c00b905f15de4b4c3e685d107ce07f47918377080901b61b180250bd6009c2fe878f0dba0b0c094912b0bd617f43c88589019e0b349bb40258bd607dc0138025002e1d043cb806d051a163c57783a30bfa1e3437386cf004e0a3428187dd02660d5c2f585fd0f22238c230908d12010a362f585fb051a44d22fdc5eb11be29ba036c74103ee009c03685fa826707f40998bac91c72fdc5e689c717051e5e01285eb004e0a3489c45fb8bd617ec3c888e3028e2f3ca1e8aa3242a29ea3a0c1f7002e145c01246cf8ba2032c0fe8f23207a522c32d8c951a5a2b7a012c1f700da00922ddc129087d0b1e2c08c18804b16ec01288e50d9d00962dd8017004e0094a2986db0dca1d043cb92d30e86126c1634025a5a6126ca1e8ab314f62a2454b82cd071a00922ddc02706c623aca2985bb11c523ae1b188e5287a17ac0138bcf0a5f2a242978aa286c70d8c0fb42c797362f141638c190e5e2fa2472c1f7028e005c30e85e116c2051c17c91e90a76454c3e645bb8dca1e5c3a185ba8a2f17e406443238fd60c8c65c81fd06b60d244228029116a219c11d81a305fa315a0fbc9711346145c4ed802703ed238e2f5909b28a5237e6909452919b0a1498148c59eea3e441098fc0819f28640678a309187076c46745ab88b616aa123c66b0a62034c12348c18c8a2d1243ccaa309262a22252c8791499082e2528a46839b073445780d90415228604a8093019a0364906488798c61bd4139487d960a379a43cc97d163921965c68bd7071a301a426d0532089066699281989007200c50946cfa87a1b3c426485d8402214a40ac815147d214e5c885851801213654081f2907f270424889a4902f0ab448b4755867e1d5240ac585142916264fb85891429200e246849514211fd660b857f1815009620680248aef15dc5cc448b89ba122a3ebc03f1cd91eb63078ee088870dec22147a995ca124c56a4773a0fa2f342478bae8e63298c2c38b1089170cfc9c3848a8e270ddc26c46d3978a4d945df46a38b0a2e62335cbc704dd18fe4868585126117062859179067e2e422ddcbc508b62ffa2d5c45f12591676335893c8b372ee490c8bd48aef0cfc5e144418c36189c0658ed1088115ce0d1838f097115be0c989a08ac7180401987f48867) (ReplayFast.packedGroup 6 0x2fe7ca80f31f26040475a804702123e641d8886b0e1a44f405f425782a6029c3c981231b6903ce7cd8f9101e6390412b81671e8d03ce05385cf0bb611540808eb500aa029c2e785db02123e6406681230c023e540b48ef3008603cc7cb833110ce42e212bc1091f3239047a3810f9f2a2e9c35581b91a91042e1388f36814f04247cc80a707a63e52053cf9b021e39047a3816702123e64264889d02163e4c7a3810f1c82029c0848f99019a34d469b803d007e3bcc7b18f950d063c84226844b0669042e7cd810f1c82095c75a8f4702ce04247cc84c902063e24430866d0ce21aac395810b018e06d418688191f21095e7a3810f1c8200ec7cd81091f3213243c281670cda06fe35589ef1e6d043e7ca81011d6a3e6c05381091f32043c7c981bf074e0eb46978f96837f04247cc83d31e8e3e6c29687270e4a448489e8d39017f040405f8eb4821f3d1c0808eb502123e641d88fcd0a59041e7e683f4817f03ac04e40a782123e647ce80a709823e6a053cf9d1f2a029c75a8f47011601a40848f9906c602fc0848f9907aa043c72081071f1209ec7c3810b0e4e1c94890913d037e217c7cb41bf82123e6407580d3037e2de47b190ef049202820dfc3a707620fb41988f92821f065c0848f9907aa03ac06a810f0e4e1d3c1f983a7075a0ec47cb8f93094e49fa087c03b0c9206fa05fcfa11e8e01a40848f99021e1e843938723045a1d2c2d080be845b4484732410f9e8e022c08483631f31029e7ca8f9d014e3e747cb832f1e8e065c0818f8900d204247cc83d501d6043c7c392fb0b49043e7cb8103020204247cc80d3021e08b412e90ee845b39043a287d71ec5043e19781091f320f5495740a782063e240848f9907aa03ac05386670ce243e4395810f07e60f5c19383a707da3e82053c1031f1204247cc83d5014e39a2087c1091f320f541b640a79e8e01a40848f9907aa1c9c3919121014e4c8409340a782063e240808e4102123e6406a827f04f63e847c380a7073e439c01a832704c2383c1b7851d0a6d029e0818f8904f63e1c13f8fa1020239040848f99014e0ef41498f930e8a043a0dfc7851f35042e0848e691f310426075810502123ad4720803b045a01d4334913d037e3e840848e41020a3ad401d810b1f1203ac04d86c5102209247b182931f0d08b60848e411e8e07ae0b38f9a837f042c7c4827f0212390403181051d6a00ec0458f4701d63e541f08f9b0f0a199c38281b983263cda0cdcf471c821e4c0b08cd71de505ee6528ca30c6d03c60bd81b9033608b40788e0b05422c920dcc81d02f609240a387a881e31af422c81b9004e037c0f5817b01e22fac12b8af72456076c0df4257903a05ec124814703721ea43b088490e8507ae5928761037205ec0f58bf30a9e0a320f5c7610372124c5fa41b983721d0440e87730c36178417c864310ee11620dcc0f102f6092440e81470f52066c0bd822d0ee606e43708777277a437a0dfca37092628820dcd3c302f5066e5df849317ed05ee43c84590f8e2072078cbb909262fba05bc837119501be2e8858f00de144c1a980b480df18741d3858f049201bc9a080b703d6095c288825d144e383c1e6868f18722bcc88d8aeb13422b7c4dd8c3107c2011c56c80f0816f187403793410d9a18a430d85d50ba217242e983a70b1e09242ee8353069a15b44d08ad115b6019c05b827713761c5c02283b927021df46128c310336233205bc61d26822b6c03380950c360e9c12481b9014e0f0412c80cb1842309456f83d101fe084c13e80b7186220245798c2d065e15040cd8c76816f28ac516817b140101be2e88ba10c52186c3e3858f00de09d405b88010372419438b406f8c52163c28883cb08e601bc1399075079a0f940858c3901d20a2c33d406f814e1f1c84f84730c52163c12481bf00de0c841c9856f24e62fac2ae83c5002e141a1c9c7c70b1e11cc0538249037e01bc1c9867b078b49cc5f585a920750e4e84f8d6d07ba030433d406f8a220f1484f86cd0b7a1fbc1c98acb00de35d46be8ceb0f9e35c4699852701fa25ca037c7ef0c3615242e885c90c22174c2a383dd13b6353c2b5856f24e6110c2ae923f13521b4c283806f10e915be2b789fc8b7b186c14c87be87bb446c36685d10b92174c1d385950a8e276c1ee92730886157491f86d30b7a141c43a845b1bb90f762de8c24837f427c8278c390196268456e8adf13fa30848b2819301f630c41c9857507ba06fc56d44738b1e17445d0851101ca034407183cb08e6373433d80d1029e329a239d0390b92174c239423b847602aa284ce2302520b0c36d86dd22a21bf434b82de831b17bc0c6411b858a498437185090e6a046a496c55f0fbe3fba48dc61320591d9607a8d008bbb178428c86270bb90ede3b28129076d245e936834b098d245629a82972399244e39e84668f5b0f9c4c745fb8bf61eb2486c01f1c691eae0478da68bff094455c444193f229040ed8aac88531874939808301aa042485c844085af068c41c40b5816a2d740138b5f016a2d7416b80b516ba1d0c3c786dd275e264c05a8b5d0e861e3c36e8025270a04a47118a6f28a6283a05ac5ff16be24345a384290db6401405a942f167910a621487aa8bff2cdc5078429169e2d7c0f085ff16b12436664854908522d3c5ac8cc7141d24162ab8c4e91ef)) (q (ReplayFast.packedGroup 6 0x11c049886310121eb440282491f42494c13c8f890f5608d48ca81930f0102767cd80031de601147cc84c9013a390401e889c817f06f42a9409d9f363e640238f9700063bcc7ca809d1f260ea405f80ee813b3e6c7cc80011f3a042475a809310123e847ca80471f2e0cbc06a8f9f06f60272077c3a91079035606a82b8813b042404e40d5a2421c9c45f409da4e63ad2040c3d325d61a6438a8d90808f02747ce8f9b1f2a000c7798f370226020475a8045008e040c7c9409d81aa3e4c7a380031de63e6c79b8113008a33fc34581930b4e3e6407981a10139035604081031d6902fe38487270a59020679b8f4701023e740018ef302123e6c0898193013a0684079868b0b9a02fc7c986a7205e44043e14081871602040018f9b008a03bc0cb84c3021206bc06a86a91f2644844408f9481033e6c7cb80031de6390401e80450102394c7cc40819c8200041f28081080e000c779803d008a0e9c1dd81171d6902067ca80811e6d04267cc8f951f363d1c02284c9117e06fc394410380020ef48e990db000610fa05fc0031de6044c0228f9b017e33fc72080d51f2503ce0018ef30226064c34f818108d200044f380f31f423e6c8178f9300063bcc089804519fe1a1c87c81091f2903ce14c8f9081ab0cc402a837925d102fe0018ef3032619647cc80f50aa23e4c817846909e902760c980031de6044c790809d1c8203d453685510d3e3e4c0c08469205d027600181731e423bcc089804503fe3e4c67f8d590d0d020625d8f9b00063bcc08983df008a16c4234902f1f26011e440817f19fd000e0018f94802301043c240038006011c80c40038022020475a800301aa3c82001c149013a000400880811d6a50fc2c880471f26000c0228d351a6e115c06184cf1e6e08fc7cc409d800200442988eb50103000c25d804501023c847a38f370d1227ba040c011027e02fc7204047808e3e648198e410022274475a805f008a2d04333866d219a1cf40408427028a04740858f2081033e6c00184bb008a1192023cf950022011400083d3008e1c9c391864907923e5c0408eb51682390403f8f211e8e06540094081877a14c2023cf951f3622fc7a34011800601140088f93008e3e647a38f37032612ec07e81af0d52448412c404780223e4c7a38f370326000c25d8045008e390402080f50ffa06ba023c0471d6a061402b8003000234d469b8f95013a0ffc1e18081099e05a422b409d80223e4c1948069008e3ad47a38f37032602340c280570006000469a8d370166027455f8265238a133c7b18f871f3a01340de88810e1a192c03f80f2813b092425d8045000234d469b8f8901f606bc35491210d5e22047ce826b07ce133c7b1840504c601341be8f871f3e381c0de8d0a8023011c75a8f471e6e064c0018011013a03ae8198e40813b12ec02280f5035e1aa43558649013a0c547b1409d90c60f0469a8d370a6609741358f891f0e1e5c5aa40479e6e3d1c0238e41000612ec02289ef0d5219245a040479e8e011c7cc8003024e000425d80451f2a0f4c04e807f1e4102760ca867900261a92023c003008e3e4c09384bb008a040c7908f4704ae19e2023c1270002011c790809d017f3cdc00184bb008a2d0433686ab13de3d1a04ec07f1c81011e0018373013a1c440238f94813b000c25d80450d5619e47a340478652011c25d804510d60dc41b6885f1f32147406383e11f2e3e847a3906904922d2c7c4824d21823e1a001c045000200440018f93017e043c1d383bb1d6a011c08b8e4100fe3c840cd80eb0139066e008810f017e0eec75a812781de3d1a08bcb4101da3722087c011022e02fa084c3e11b2102fe05f8f9a81ab047445440bf8002035403f8e411f2e01147ca80bf1f2e00447ca83d900063e4c00080d500fe390402080630122024c7a38f3701ea1e142d781930cce3e7438283e7034209e407440d59e423e5c02280d51f29000e00880b5008a0de47ca80031e42042406a8f96821339047ca81b3022d000e008800100060ee408440bf817e3ad2001c001016a00441bb8f9f00463d1c79b81931f2a3e5c1ec83791c8203d47cd8045021e3e741f381a101d209e4001410f8336212a008cf991f36049c7cd8f99008a00047a380fd021e01fc7ca8f2107a600440ca827900261a9439192cb1cd20c349868f88802743e4866836d00264562087cf471c823e6c7cc8045021d095e3448f36847f1adc43541eb98ca0b0a0d9c04507820ee475a80bf1f2d066e6a9885e824f13247a34117800204261f28406820705a40ff40eb8cee441c08540d590be1c4482d810a817f0cbc1ec92af168101160228f46814f480c29740a192561672022c153000207ac72080451e42055463a8ef2808b07ac72080011f36058c03f8ef2800303440008eb50202045c0008eb5020239040818f89017e3e747a381091f3202847c3804504ba1d1403c87e50ce10286031808f04f60d8a022c0a701a6073c11f82e71f21000605f8f9d1e8e065c0848f99098a0f54075808b01aa0fcc39287230e5244f435581b3035e02740a98001008a00ec0938f631c821bd47c4829d014103560848f9907623e4c0cd81091f3203541d383ad24fe3e5a0cdc0bf014e176c242411782a6066a079c1171e4102fe0848f9901e63e4c12b80bf1c823eec33390f904b321ac7ca425784ae) (q (ReplayFast.packedGroup 6 0x28e452782c30db640143bf942f09362632039d12b00e6293400b895305f20622039c073267602d40398643149e177c02580f1144628e446a812d08ba004c3bd8c5d147e32842a48a4509ba13943678a1513ee078c4a9407392a602d40398a450ab628245278013019e28fc3d18e2313ed01ce05a8073002628fa039ca2309ba293c0cd8e231412202c40389f70c1e1984039419b89ee282450a8815033506f6248872e83734c8c3ee4015820a00520d9c48f201106c627588ec835f0c6440b41ad8c36128a086c03f0219064e20e88c0830f0a6420940078432001a025ca4f009628240c384bb002e29345b7849b0efe4a5c5e991850f5e065407d86dd0cf2345c161417f802602d2025c953009642340bf404b8096254a0bfca23084e064c526933b02fe23520d4c2d106e5064e0c98645092e28540d0d23f0169012e02588d48327064c4ce88e5149d05fe025814102fd064e105819301de2c8a0c9ca47164601bc5ec417fa256288c1c882c30dc21d8c6648549016a12f40098481148a28fc3998a1480970be40c481290326288c0258a4d02fe117c39a92190fa628b2025c12905f2054c66492f309f64b4c2a485b907ce28b4259848f081a335c6149393009612f40098481148a28fc2458a14832719140a98fad06e6335c16c85f52541061e0c38a2303421dfc41787ae830f061c0d481931471068624d8187035228e418685ef02a6135489590190c82134c09482d3149a114481992392312059c72f41878342061c51c41a183261b7c51141938fa628b40a9848f032611b45264193861a46c20c3c1871446461424d849d260a28b20c3c5ef084e28e407881a908ba133424d849d131905fe3ca8a4d08be400a067ca4f0026205450a8a3f1016184c0c38a45097a28e40678847205a32f437487af01f605fa0c3c613061a004c40a8a15147e061c0cd82d30326288a0cdc51d0bde184c51e850a832742344a941878026205450a8a3f267a18340678549210a1d547e48129067a0d72037c62500dd05fe9c7877f0f3e41bc1f18197251505ce27081b0829f16042bd414392fe293a09fc85b11a9049e474812d1515004e2ae8012822f0e8c3b492be82270a3c85b826e821f05544d5410b913e22f42cb88ac82134f6452181db155d02ee2f380ba820711047be40fd898e31a2025c18b0a76041402540f3809e062a077c5e116b503ae494801681ab0bc411c82fd05d902ee47081db11a5027605d809d01aa28fc4618aaa81ab02ec04e8661119d02ee013809d856612940f8844105aa3dba04dd2c117ed024e70b8f3104323cca039d3c30dba1bf436d86e70af21e7c3328d57124e2c548378311050a0a8c0ce83e3097e08ba031c5db18ad011e0b6816f139501160228017182501160008be50711004e3bd860d0bea190c009809b1835004e3bd86250c5a17d4664801313a6011406090b7070a011c4228df108ad011628d8e290a2a0d6c0e64013999217d44f280f10c1a1dec317862d0c86004c022807308ae4b0c22a849b0a2a144c049840b0bb610740ea805306a6013c78b8a7722fe50f489f878b0c460c0c38180630fb2262432f9485203e257a039c60d0ef618b4009816d00e6014c65380d102a101ce28d851506b60b9406688ae808b01440b7814280271dec312862d0bea27943068cc9008e4dec22b8515002605ac8d64013870e33241c283530bea1dec3168625008e4dbc20e835b0c8618bc9bd809322a621f44f2801314ee054ca1e913f01e201144a288271979011e1c2835b06a60e1c2f083e7080e03344788845115e112c829851480271dec317862d0c864dec9b784570a2a024c2ed841d03aa1e2c3bd8643070e0e141a9835b22a629dc664887d0bea27940238387062633241c28353160a40bc3bd864306b6454c53b85f513ca03c443e83490c5a18340a7830b115601cc009409b829a0b4a049c14b166101ce2fc8a7d0b520b4c4a881530a4a3dfc7f98ff1264602441ed8fa500e62f642b8835320e646047df407380ce03c43118703128a32f418780fb032e130c13e89130d75018e4b884f912d5011e46a80458ea21f6a009c74d149d00060008f46800701d4009866680030114000819700063e6407e84c5035e1aa47ca80471f2e0cbc89080030f8a3e62025c3c3056a454a001cf9b00963e4c0238f9700063bcc0008f37022611dc2e692e310a9012e8198f371c8203d40018ef300c6011c7cb800107b6065c048804508ee01cc42a86a10d361aec3528279035a0c3414f8de71f11004601e8785137a3392000c0471f2e00041ec8f9480033e447cd8f9d008e3e5c0018ef30002068c04e83e710723e1c04d8f93009610d419580bb1c82018c07a80110cd219243838341075e3ad404988091f4206e43d540bb80063bcc7cd809b1f2610d47ce80471f2e011405d8fa116f63ad41d78d6102263cda05dc0031de6026c7c9804b1f3a068c000809d07ce20e47c380471f2e0a0c05d880501263cdc0c38eb50f6e0ebc3d340bb808e3e5c7c385751f2600047c480d506fa30e47b191950d961c2c38780ba81ab3e1c14180471f2e15d47c98f9f1f2a32d428f8cfa8137027407580f500063bcc01e8f9d0346000404e83e710723e1c7cd87850cd244f406a8eb5013620441248f890516412a06ac6670d86192407a8063034600041f388391f0e) (ReplayFast.packedGroup 6 0x11e2028c1fd003e140a021caf50f8e518a006c05100aa010c00691c702be0304001828f18c6200402b806317d6021417288ef019a034c068818f03ee245c10980fd0bf60b82042c15f18c6471c18d85ab0cba0f3400f897880c7318c570808711e60c9202bc44906a22b82028c00d00ae018c32a80d900a1018e00691c7051e01540af801f040e329c068831b00c6111202bd1c701820a3c631826d0006057c03680550086003402b801f005a081c653808501a216ac07981f70d2203f202bc0030182471c0af800d051e318c136806d00ae010c32e831d0c8a028207ec91701fa3c047848ee504a2236a093cc99193618da02bcf0911b2049a021c04300ab0834107801f1c25010e17b82f118860be48a08635001a471c0af80c1061a015400f8031194e0214068869102a2253c7bc8f6f1dca3abc78e8f3f0aaa056402181951b0d01568e3815f0cba0c6a028c44900aa2942006d1c702be0c6c00682f9037100368e3815f063616ac08981b5018205c48e3815f01820c9432281fb063606640da80df001a477414a80511b4618ec018824111b10146060805700a2106c0e48d97082a013c22180270305015e94081ca801b050402b800d037e072e5a18a6a8373243432e41b58006307409481fb03d506660948003033207ac55e419982e2037c3228aaf153a2384a4686b882e306fc019400d801a10620afc00305b1048e4499050822f07044b640b1926e153449840af851e4c94137403382820056631818a8007033c0af8002801b050402882048007475c16885f508f2066405a864322e21dec2fa811723ae0b442ef81410006003463188ef06fa00540f8894f04ba32446ff4015816a190c3bd800d06fa475c16888ef18c6000c0e58117028206648b8825f0ba6186c81b80150ae64dba00ac0c30c8600546d58320802b0b4463181410c86030c12f83210d1a19f2006d1d705a2000c08b8141033202d432191710bea177c4ea8dff001a07c40b8910902a200c4019842102464112006c0030332045c05a91d705a205043219171018600542ef85f513aa37fc3bd8549001a078416186e10d7e0a6c113820113ad00561908231218900360a0800d1bf608044e6400d8282231c00682011801003677d81671db1000e8eb811705a205040cc8643016a45c42fc830d047e000c12480150372003444c8cdb0ab237ea00ad1d705a205044ea86430bbe09a406189d50162099c9cc4003913207c405d8df91dde3b5c76680f5032a09840018eed0992119c35681b4800702bc00a8ee900723bac1ec800284c33b5c21e8842847f475c08b82d10282066432180b50ef645c42fa8c6311de0df400684550ba6097c0f8894f1dce3bbc7748eed1da63b3497f823e84bf09240dc826504020a0a058c171186a083410781b91002007c058423180621a1410681708397045c0cc80b504d6475c16881410462475c0e582f10c8645c43bd85f505a2177c22380d504ea0c5c17f923504be05c41308c6311de0df4862860104f2120c22b427585e217d48eb82d10bbe09d2141c9af139a046c212899e8463475c0e582d10282190c8b8877b03e208c418b817118c623bc1be800d03e2253c4648eef1dd23b9c97f8eec84f30f1c294899e84d7475c17882d10c8602d48b885f50bbe09ac13ac833088e09843e0860084d7045c05a864322e21dec0cc91d705a2050413581cb05e217d42ef831705fe0bf413a825f8d0a431430e860108ae176c20e81c518ae467c0fa825f00a60e041f384cf262d09d6124817118c623bc1be820104c909ae8eb81cb0c8645c43bd82d103e208c418b817118c623bc1be825d801a07c44a78edf1dde3bb47738ee925fe1562118d1d705e217d416882eb0bb60af430041cb986a072c48487ba845330d40e5890905d1066608b91d705a204a489587508237125c0f08585067e046a08bc11702bf190c62e80b4822f045c05a815f0c8617d4304854923ae0b448b8832d126e30045de885303c204b493085c082bf190c2fa86090a92057c8b88c01198e30420afc6430bea182417c856102be174c46f415f85f2190c46f861b04b9045e08b80b482af24240cc4117a3ae0b4408b92510aba07c4196815715122aac13588e682af475c302854905a2177c0ed851d0be20804a2989010dc21b8c3b186bf0e6a4c9c47f822912620a6c038817d02ae057c238876f0b35045e28e91d705a208c463181b90c861dec8b8832d0a9223bc1be890f0f9a045a132cef9001a3bdc97e8ef4822f092408b8bb912622fbc100845d1f4e3ec475b92fd1f5508c68eb82d10c86177c92885490c0a15741968231022e078c8128749015a158c5334117822e078448c8b6b0be2080413241178a3a09ac987863f0c9a045a135c2010be2078409685450dd20b2a118d1d705a22ee4498812d181a3014118923b0ed509962c291790eba1d9c37386c10dca0b3c114815705890986018801d20f21c8212ed1d70b920be416885630196162422a425995b6449c21442578d0a46b211ac8090641084e16c89171e1505c60b884db043e086476f40938126386c1098e188467206c067420b882a1e920ffcb15252e084c09041d998fa0b0a02bd09500ae05041029280839b137495b81e10a9a48ca0dbc4170dde06da0dfc2330049066e3a280ce83132934039c1d900e5033e03981290096))))) (q (q (q (ReplayFast.packedGroup 6 0x55405741518c4207320a6c2b31edd04f63018a8882730c1430f81cc823f50b47e1410d8402033a081c1f10205026e04d845b087103ce07981db12c5042e342806c81fb01f416c40f38b062592022c301008903860ce8094817b4e3c3bf83e30e061b94331830f06220b0483780fb032e02f200cc4ed027213bc28980190a2901be03780ee802300446a040cb80220432064c0111a1d0316008822e817b004494540af80224bc2053c01124ed025600890e881230044108408f802245f2046c0112195022e99180ae8113000c2af4085911a0fbc9c64073883a1cfa02bd2dd191a13ca027c04f049e09446aa404f9a120934686404b8672151a022ce4b1cea149c73e402f91c60092010c58f152a03ba008c01100420c3400b4029901e0eac1894021802200842f585fd004e0042010c83b0042004406f888e80431e3c36e801100422084a2980728043004416081d5004a1f1c3f440118fd222c402b8011005200840a3402980422084418883b011a023c17186f30dfa52140674021864600840468091110622dc43d847f093a1eca010c0b5116e0234047802110620b8c37b87b5086e4432010c0ad116e21440548089012200a43f588a70936018c2c0940b0846226c244855b005e0cc41bf401180220bec3668641008a0212008c6cd00ae4bcc00880950096100c92c4011812a012c9c992f305ea12f425d808b030a013c43191530042004450d839c802302f404680911e7a3b5479780111c39022e44d808d0116023c75187e3188643047508ea90a4e3a9204ac641247e012e320804b27260954664809511be143c4b7901910a2125c2488858812b012c9c982550c8202541d3849706ce210204ac8510c82177c44787cb10420254418404b85ea2dbc24d808d011e012c40988290bde21ba025c08d011e012c415883525b21fda04ac08d011e012e84381db009502162ef939303c60954434849710a1015e00188b080a300ac05a4045a11a0cb2016c20117e500ae01684d1008a014401580df20320d5c01685070b520b64496402b808a40641ab81b7181640641ab85eb0faa009c0158d9726220cf42fe878f0ebe10aa02ad18b04ed00ae6cb901906ae4c443ea8051008a0d641a3802d00ae178c89581930c8a13547d684b1010a04f41e7850d0056047c44680550bca0e9460940558a1a2434a2685a9018602542af838700aa380c86b841910c902562f8944d0c8a16a498887d506ee0c844f58e03074a2192042c051008a0322028c051008a00b416d90191b2e109c25d801706be141c2d484630e7243e43dc944d1fc6217c7ef4051802e0144022901906ae0cf45d88d97172a304c24a87df1f910146022802d20320d5c20a8051162624cc47b8bf080a32fbc498846111f50116196802da032030c6cb8045005a10640288003116602149698645096612c448140859b2e423420a802d010a0d5c20c805100062e540db8a7d107e0cf40538eb90129029e6cb908d082a21c40168357008a10640288003172a06dc459839b006220fc02b80a70456073c35a808713ba141c25440a7818619ac316831e812b48bc60987df1f92021a042c045068e105443888b480a301141a3841510e2030c0428949211a06dc6cb8051048a51340428a7d005a01141ab833d082a21c402b80c30bc602548e8866b0afa1f4204ac4190bea17dc04a4051810a00b402280c500a217dc0534051a25605ac99e908d1b2e00b420c841502d2015c06185e300a24294316871310e62932062c02d008a10549178455014f365c0db944d08320d5c19e85f5012b03146094085805a0d1c450863c805b01141a38357082a21c4061802d262608f2016c05706ae105443885e31a8a17dc2fa85e51b2e42340db944d14fa030c02b8045005a07541ab833d010a20fc5ca8c13018a029c04a84b30349031616a8fcf0866096c43240a78bee17d4609908d1b2e20fc1ab833d0186025440f8645035e0c8204ac505010f2fc45eb818d181d021653e834b004e1434199402d868e0d5c19e8d97082a00b4015921728ea477c9178085010e489c00b4085882a178c0424087804617d40858857112a21fc07088ac810b0afc4264063806e219c7954045a11a365c47e8045010a0e3c031408591fa0114895908d1b2e10640438095010a000c4594087868e1a0409c40859032410c6234045868e0d5c20a887100ae178c02285f7245e414c0a68037014e477a022d12b010a01141bb88fd06ae10544388087014e0e3c18187cd0971029e34081f4810f04c4022834706ae015c20a85e3242e1dc44f84085808a0d5ca23855e808b44ac042860d11fa0d1c1ab841510e2423402b8d970186178c09880a70b9e42c40fa81c3010e01f484a807f08ae3594062828b04e616ac02240c585760c2a043c357082a04c42f18057014e173c042838702ee0d5c20a887103ea070c90188fd068e015c6cb80c30bc6235c36a8c5725a62c12042d08d082a44ac6e18c3b068e0d5c02b85e3082a21342fa85e5216e23f4438908d1b2e030c0b78dc3070e48047d1845707ce021440281c305aa09cc2be81b70fbe44fc25c80c512ee33f45264085882a1e1a031d0b9159a436c41c826c80af365c06184150c3a189c30d844520325134065838f2176015c84680630a6223f463840638c365134065861d035a23f456640578b92) (ReplayFast.packedGroup 6 0x343411181f8810f056c11280871a3631bc01d8124810f00fc0e58669227a2de463f8a0d0a3a147c2d68c8880b70564003807300b60e9c1dc83c11a3e35dc0ce8c8280b70564003804d00be05c401180730bc2178c04381051146016c6df8d1f1aee0dac01f81cb064e199c33690f90d560ae46eb83e9080e03a425d819119ca33da043c159000e013403986330bbe18c413b81610832063c686808712cd063e0268225000e10642ef895482ef177c2ff416182b601cc0b08d1f1aee320c110904722ea1b120b0c5e10c66178c19883b3031d0566003804d00be05c42f086330bc60564628833111460ee41d9818f02c105c62a485c30b7e0a5c29e8fb482b3056402681b9004618ac0b88105080e03a426a81a3188905c66268007186601cc61e804d0bc2177c60f86c50cee44840c18ece82c330cc0398c3d183e0944318863304ee177c20c896682b3313419781b9000e30cc0398c3d00be01341d383c1183e2de433b912105723b3c630851d052e16b203bc177009901d67da804c80bf01342a485e10b8616fc2ef80ba809b02d400385e10bbe01346f18d25036a157a026c1b7016a001c02f816106ee013403b80750cce43e487981bf00e605646b98d311ade0ca410a81ac82b3087c7ee8171263634ea03bc007016a05640db805f02c20ddc02680770392197203bc0770cce01d603a878500e633a40e5c21f0ffd01de03986330c6209bc1bb90f9037e01dc6ae931b1abd06fe68d931b1a3101de87c807300ee35cc98d8d6e80ef17842ef821f01ee09ec12580770cde1b5c153830d013905860398d831a560e146e5821f01ee00fc03b866721f23b3c47c8dd480bf06dc05a800700e618cc3158631037e360c69583851b96087c07b803f074204940bd8dd500be05820dfc51d1a4506e62df85c507ce113a0dbc1590bbe178462f855f0b8a22449178c3f188105c60398d731fba34fa0acc1590a3a001c05a81b7186634ac68d8377009a34640b8807580e6343407b85df00ea054c16c8d10836f31146d280b5036e0ddc6d941b7807e056405a81b50a3a01cc1c281b71ade087c07b80770cce43e48798fdd1a7614d47328dbc836f00fc28e8073065206dc0dd82151a6214d46c283e106ea1c5433881b8837700fc28e80730376199c87c90f306ea06b41f08d310a6a36120ddc07303731e1467441b7865200fc28e821f01ee01dc33390f906e106d628e80731bc631646bf8dc506ee00fc10f80f71b7201dc194866721f243cc1ba83e11bca14d46a581ad83764a0a0d2c3a102f5067610f828716f1056e03980f701da31e20accd231b6501360ad8c49009a30ca003c159000d0666039821d043630f2003c007016a06362a48384830b148c60941838a3a1f7a003c0b50306001c1c2414980e617843198631022707041478041932207c2003c5e10bbe17142af8007029248ba003c5df0bc201042af81f10d0a480c03985c30b7e18cc31585e30c62001c69490d7262a06142a380550386495c1f48105080e13544048cba800f177c2f080410abe14740f8824900e618cc3158631031a325c16a82d9061a054c19080070226324a0c6c5df00820b642ef85e10082157c28e81530bc207c412480730c6618ac2ef863105aa0c3419081130742352c0038d7e830701042f085df189a312462f83290abe316428e8183184e222c0c2c5e10bc605ac12b41838bc2178c1d0837118461c4412b905b02a609c461541778bc2177c3de41618bc2178c19883b906d501060208d8d02b3018403985e10c66178c31881f108ea42fc1b583c100a9010603985e10bbe35ac620804102c236742af851d1b1e36640ac80011c5a05c633390f9263505660398d6b01ee18cc3158631122a05646cf812707c20594854416180e635ac11280ce82b7010401f8d1882b3017426b40bb8a861f7a043c1e51f9501ce0b881590b86489c03991092352021c1838aa71e25021e04385e100e607c40c181590bbe171405d80e508821d0c3c69005086e4e32072c1771a2102ee0ac85e10bbe15243de818516520e1a043c5e100e607c40b885df0bc60b6468884410176037c475845f1b3101ce0b881590c66177c2f182af00e6021416c8033112d02162e2922f02da2532039c0b5031a05c415782ad0306184c91381590bc216fc31985df0bc618c42e2819901ca26cc078815b010a4e34505807304120aac35985490b8e1fd419e8243015a2774a02808682b70664072818d0bbe0b6449e8c4119da18cc315863102c2056c0938cd7196d06660c68171055e0ab491381590c6618ac2ef85c5111a0d8416c893d18820c7c6768dcd02b632da0c6c0b502e20564319862b0bbe17140c6836105b223f418f418d82e20abc06f82ad244e17842ef85e31366063416c863b1b3106360b8818d00da489c06f85e1010a0a3c0e889ce831b05640ea893b119e06162e1854925b9060e0b8818301be178460641838bbe3072042c17102b2170c2df85c506c202120bbc5c5245e05ac3584171a31e177c16a90431b1105662f085df0abe17842ef87df02b2177c2d485071bd105a660285971819056601385a91bd205642f0834b180105662f081590b2e057e1a58c0c82b317841a58c0482ab110464740bd8eb6188c3d780bc822b188c372875b0f5e1ba42f684dd20364e3c1618935197a246c08a85a10b3e)) (q (ReplayFast.packedGroup 6 0x26fc5f387c7004a07545f4803d804e4e8a01dc57f17c100ce08a80bc802b1be43a98091014e019c164400d832e0232003d007016a001c315803306fa00340b684d90079003600385c3002a00cc2df85df0bc201cc318855f0a8e03043198c6304ee003404e40338076005400385e10c6618ac2ef85e30c62010401993e30fbe0692020c015000e17842e185bf0bbe05b46ce853d0fbd00ee00a8073000e17842e185bf0c66177c318803b0abe033c2a380c11a4a0a3c0ed81e104de2aaa01dc5df1bc617843ef801500e635fc6f180070b8616fc29f80c11a4a08840674015800e18c4319803b002a17840f88053217e171403980550ce616fc2298007007618c431980150bc207c402990bf0386221c0b7805e802b011c1d0804d002a011c3f680410076001c03985e10c66177c3188d251bc60df41bd8ddb1b8a36e422082770202318c3398153198204440408de1101236b2026c01500e6178431985df0c6215240278d25009a1b24220404f8742011a026cd4b1bc6170c2df85df1b8a150c0c24047800e18cc2f1804f006618c40398633008e09dc00a85e10bbe0552023c04f18c6001a020c0070076013400a803b000e01cc2f086330bbe178c31884f1250204ec13b84c70082055200ac5e30b2a3fec24d804700b60efc03a8015130101d67fd80470252017e05a800700fa00ec0b680730c6618ac2ef89cb244e08d202dc0b51ff600ec00380730c6618ac2ef802301fa20246434047816a3fec24d85e30076165400386330c5618c40238041193e013c013817b077e0df426c8132809f00ec003804d82da401a023cffb0076001c03986330c56177c7358321008e005600386330029010600385e302de050201dc03b016a00f4020800700fa36742f085df010a1f7a020cd990bbe178c050403d800e16fc2f185c5007a115444b811d1b4500f6003837b1b1a36641be8d950b7e18cc31585e30c62171467684c9175e10d42b4812680772d8c00385e10b8616fc2ef803b06fa367405d800700760df46ce8023052e3ebc3f3403b8bc2177c2b285df0bc22652003c5df031200ec020851d007a001c03985e10c66177c318804d03e209cc027805b18aa30dc0cc8c5f0aca017c19e838080bf178423a85e31892228c45c8c4d18b231441d38ecf22421c9c2968c2e80b718c403986330bc207c44c8801f04e611d434285e3139208646a3805b02a6095c64981651a95016e28e805b1a763eec33390f9052234fa02dc5e10bc6228c45c8d3f1a8602b46db81450e2a017c649404f807618c403986330bc200f402681f11322007c13984750d0a010428e80070bc635ec61e8d6b1392016c6b78d73114622e46bf8d77015a013c6db81450e2a325c02fc6711215016e28e80730bbe35cc1e98bb52151013e03985e10bc6054c0b28257192d00ee00380730bc2013c0f881c32302092485f806100ba00ec6bd8c3d18f235bc64b83b10f1205946bf403b8076013c0e190bf00c200e42f081f10492460401e80070bbe016c11282191a8e31cc69d8d5120a20ec41a18d3e80b7001c02791810076070c85f8061007217840f88249007a177c62a8c37183e31240cc90510762317c1a18c4c809f177c01e8189009b01340278c3304323412027c21f02e901360398c3d1a1a08546984041807a01cc2f085df0abe1f7c62f8d831aa208640c4403d80e6178431985df0c6200f42af87df186a317c6c1804d008234ac137821f13ed010603985e10c6618c40e08040809b178412481f100e6360c695824b1acd00f62f0803d03e2013461980cf0cc20d12026c03d009e17840f885df019e087c68880e505b100f601e800700e6178431985df0c62013462f856500be0e02026c04f009a033c10f81491a350136027803d0a3a001c03986330c6201d429a8ddf016a0e0c02682771a56228c01f81cb00b6375203ac0070bc2170c2df85df0a7a15941c080730c6618c402fc04d0d91016e11b8db6809f00f400380730c6618c46c18d7b1ae6016c3648073000e147401e8c3d1b0635cc29a8d851af6013c63c805b1a1a17842ef809d088201b41d3805f00ea35bc4518d771b6e25843868d55226202fa03ac0f90522448439383f480bf001c0398c3d1ae602d41c08d7f114635dc19781db0375013e0398d831af603e402d8d0d007e178431985df0c62026413b809d088201b41d3805f051e013a02fc09f045a19da02dc0730bc2177c02684d7022e07c46b7803918f20924091403d80e617843198631022601cc01e8c3d0bbe34341118188809b018426b403d807a089401d403d80e617843198631019e08840898c32800f01dc003818d009900ee2ef8188800f001c01d805b007a374202dc0731afe3494319863111460ee413b8c85083205da01ec03b18b201cc6bf80071a4a00fc6e2804d141a147403a403b80e6056402d803b024a03d4674403b800e00ec02685e10bc6021c33f805b02b2017c0b88023007a00fc0e581610cda1aac0828cf3109636943d68dc6807b04140b880230bc6346c0b0803d191e1a540a98ce10e7619b468a86ab0f5a212c693403b80b60564003804d02b604940c18d1b18de00ec0b04183807e072c334913d02c21b1463f41618bc2177c0c18a0c824b001c02680730249021e02d8159000e013403b805f02e201cc1d383f90782056c04381259ae6) (q (ReplayFast.packedGroup 6 0x502c02d4021800a008407980d5080202ae06280c71045008602880b500421d5c04f40218a3a01e400280350f8e00ec038805b071a02ac010940a81e70bd407280290022025c2eb83370b1e018c0f68a5f0a3103be284807480df1234248806e81d711a425c4011890a0042072c48700210386244801081bf0e6400840cb895a0042064c4af0021031e25a8010818b12dc00840c18956004205fc423002102ee20e80108173186c00840a785ea029a057c0f7019502ae27085ed0c2605cc20687790ee9029e15e9062802f005c60540a1802e040a04fc0171825026e00b86a28113005c5ca4079802e141a03bc0170fe901d600b8b1c80e7005c5b64071802e2e62037c017170901b600b89e080bf005c5fe405b802e3072027c0171739011600b8af08087005c5e1403f802e02ac5a68c0a807b2bfc074403b802e010a01ac017182d00be00b8ab880534eb4008402782d23002012c0fb04fe013a010c49d175d005e01a80170fc202d200bc035002e02d42758029005d005e00b80f1004e0084540802500762ac438e403b807a00ea012c025019d00f63e3803c804b009c3f8878d0dce3832010c035004200f43e3802503aa00fa01ec02700e5008600b8027019e1fc43c7814701e200f43ad80f3004100f636e8613007900fe01388ce802f005c07580b4807b1854a298ab6802f00f401a861b002e03bc01290ad0326005a01ec035004a075401e8011227e00fc00b80050ca62e6c01e82c7205500fe01f8035004a005c17c85390f9a454c0c5403f807a00443298a7f227e07ca01ec03d007e009c3a1878f0dba017a01ec035002e01bc01281d5007900fe01d80350f8e00fc0089441016a256c5f583ff0716011424d84d2808b009c3a1878f0de2027c0d986d2807f00d430d80270e861e3c36e80cf0b1a005c048805a806b00d41a589ce806b005c05a8035000a191491f8516806b009c0af80cf06962fbc72e935d180202840084021813648aa004d305002100160048003000a0b640f74009801248841b992d3096606ba004c003000a0be409d91f305b207bc32d826700ed001605a864503521f341fe92d3000a152401380090b1e03bc123938315320ac40f48506801306a43e68929211a0014013800900860fc45e18c0b182e2e64067849703c2046c1db8cd08013152419e8021001100163e689292442191417c8005067a00d42c780ef048e17a42e985d10baa0e5c2ee833b197e07b201ac00525a6126c3e6892907fa42340d4922105f200241a5810b00da11d429c8b71006e071c0e0803513f60ac42e4818702d24cfc29f92cf180500d6322807523e500262bb8c0a800b191449487cd211a054c25d824905f20c3405f80b90d521a9c890864922020114038817d19b61d9403c807701de00e40048005007e0224389836b006a11d423d8eb104ce16ca044c153061a02ec044851d014e3e0403a8ec4814f3b3c1ba80c7014e3e0c03a8ec6814f0e5c9d5846908ea060479a404582a612ec18680bf01721aa489092d306e61f3420189290c8a011405380af017603bc044851d1cde3b3c1f58e70808b191481988f90e2639d473c8ecf0a3a055c2d48044817f0dcc3e684030c8a12ec18680bf018240cc3898e2a818302bc71340bf8c8a24a4846815304920be4186817d19b601dc07780c11d5601d413382631e823d4c05f8f4e818309240a98cdb026a1c4c1b58ead08ea099c1318f431eaa3d4405fc27b0a9502ee1248f5f1ce6336c3b28ec9007e01d47c240af82a633e403d816d1ab63c447968f5f174642d405c40a795d636ec03d8d5a814310749c68cc3245d027e01383be81330e0405a4007800e1e42048c00716c1023600389f0810f001c45d4085800e44ea040c007221501de003905e80eb001c134407393b6275c4f185970f31017e067805ba8a62592027c3e30191010607d808c8077009c27340118022000c0204011961a01d401d804f17d200444df805b006601cc846805f027901ce0278be90076016c0198073002101d601d8041009e2fa4008864100b600cc039c07301e1016e2c38a96807701040278be9002226fc01d807700ea016c0a984bb16de262c24d82c1256e461494b8bd3024203ec33c90ed1fb901de01d8041009e2fa42f78011137e13740a8807500ee2dbc4c5908d09360b0c349842d174901de07890ff204a200a03ac64100b500ee0278be9006600ec02740338c2600ca039d08d137d016e84680f0809f2f540bf804080232fa402d84bb00222494027805b80b62fa40208bcd0c82262c412405b80e6016c5d2407380222fa202dc0410c82249402d8be880bf262c9e1405b93164e52027d2f517b9012670080ce802303c4027805b1222004437486fd0f5e24d4837830f06221dfc13e849f098602bc08c81110e6d004630989bf0dba1d6c16082c3002204a40958049061e094c46e8e23120e160449140498356069c37f86fb0e021bac8028759126a41bc9c7877f13d2132c142809480230b0c09582c1009207542be87c90bde01048c281df062212844d686ff0dd624d4008840f03a613f4271891f1c52248202dcbdd025a2e92027c86d175e24749ca812d0db61b740f590050dfa4e3c3bf830f06220a140cb83e301f60312026c3e301c1011e1ca83b480832f9c00b8be701be2f9c5f480270e861e3c36e8bd508fa) (ReplayFast.packedGroup 6 0x184c38c803500b5008605a8031019e1d14000802100de18b4317807700da005c003809d00aa025c0074055815a015429c81f4813b01dc42e409780ee1a14003931502f1008605a8077004200c605a80a3019e01dc0368c0100da0a6c02981e11aad006e067801b016a01b404b809b009601bc061862d006200041008c1480632ba4442401b8062305401480cf013a02d461a806f0c5e18b402180190035028e067809d8402000200dc1f10212006a04ccfed008607c404e86611ef501b6028806c8107020c04c402183e2066a001c003004102860018136800b3174002409f8362001204ec0030501026e00187fa812f000c8c74091920a0012046c00308dd022600189c2810b000c43e408180061cc203cc0dd000901de4b4800480eb2fe40024073897a0012038cb6f000901be305800480db313c002406b8c0e0012031c5f5000901862f9800480bf000c584405d8006262202dc003162101660018b1880a7000c58b40518ab60012025c0030565011600182d280871574002403f8006298a01dc003161d00e60018b1e806f1dec00240138026001201ac6130f3a1b9c70680bc805f332400240298c1a001200ec0050c1a033c002801d1eee02d42ae87f90b523fa40f08026803b000c00280b50aba480c3428475003a07c403186c6803b02d400e8fe51e7601ec030805900ba39847eb8ec11e0e03b42a8401d800a02d401780cf006e00d412482f3003a157401481e11eee07140fa805300720164730879b1d8100a60178930803b007401880291fce00dc06782f305de30d4000821b042e3f0c9858f7680533f9c011802f019e02d42ec8029166202c2018c0050ff202d200ec005016a1fe40018031041a00dc15e801d005e033c014928705de206411c82b7194e047a01bc0030d8d00d6014802f806a00bc73040359eb6054c7f2815d02c63c9c58d8f06805f3d6c0b38fe48053000c09f864e8037000c0a1814c801f000c3a8800e802f4cf4002401189361274008400380060012007c0b711a10016003801700da00a40078045000a03c43e386190035001600780050c8a0682007c00f000a0bdc0218071092e00a402d86130c461b9431c806c801f010c03884970052016c309801a800b01b40178005001d00be021803500ea01240174035808a00a40778071092e16ec9c4402b84022eea014c03b00d9006e396907b005e514c0674019932207042db4017801e0014036400f800e010c036800f0036051c00b80350c2a1634316803b091e1e0c3a384d5093606f403840178176030400840098bde077a003c0b5001213a4003806c8013001c01587e10abe1f7c0038017211a01b2003d12b016a17d40048415000e316c0b58454800f4064312802b000e17d40f880030566105400c87f90c1a021c1bd819a8033189401580070bea00240f8800305661054303816b02de48bc0438232801317d41054007865a17d400180072296155c275862d0c4a18bc89580190a2a052c9074007882a43fca2085f5203244ac73d834f026211546e0860b0c1a18b4312862f0a22001c004841521fe17d4629933c8013000c1598009082a43fca20812f00510026895813120320d3c20a8e7b21fe17d400180b901c2002404380971112126c046903508aa0c0c6e088c5128a250c34e89568053185c20a90ff288250f451980ce800f10c4003803680432c0c2c08b188037187400d80910051006e03a801b1c020622007c005001e051a00bc2d90141003e00b803f001e016a00bc61d01220082007c005002e164c00740178036005c02580350c26161c0f2902b091e4a4c039404b806a124400b801b00a2012c0ee80ce80a30cf419f90190085012e26f86130b0e335201fc62d000a00fa00dc005005d003e30e800f012e033406b80d901b6006c07280911045003e00282f5001e175c2ec85cb0109003e00780bb01c1003e01480510c3a024417a8005001e00442cc818b0a76017c831804b10ce034c06f80b280bf0bd499a80a501be20e4427400f8052014400282f50bb602fc831878b17a20e7c11d80a5002e062c007851880a3032c01e4029800a051a010c09d000b008400b82f500520014176822b006a137c3e380810eea41ec03540058f8e017c010800500de01dc0d18e6b00520bd40288ffd0612173c2ec82950a8e00d404f8079018a029a040c14f00e101be02f82f5010201bc0028ffd0b9e113a040c19f08ad01be20f805f000a006c17a818b0152403c031403d81760042014c2f50316017c002801b05ea02a40518029019601bc064803c80df017c002801b015200a4051806e805300a400880bf00c501be02f800500421f1c04480cb05ae01bc02d405f8f8e017c05582f50c8e020404d80c705d9026e01080170136017c02d82f500de031e131818a80df00d417a90630bb6173c2ec80e100220e2c0258caf0fe60a542a3809e80bf00d43e3806f00b6017c24e8021002e137c2f78071071a0d942068051008502ae06a8401017602ac00840218042013e3ab80b48043008401a87c70076027c03c804f018b18540b9849121e9013e2708615009e17b4028912500e5029e02780730bda123c406404b85ea0fec17640218042006c01a803b05ea187407992370936191c06480cb0a76062c05180e90472029c83182ed00c6176c2e78e6b052a03841c5804b013e)))) (q (q (ReplayFast.packedGroup 5 0x7601580290056018403a80cf004e016c00e8bee8057033c013802518020026004802a8063001c03880f080534b1431680368033006402b807b070a4e9440d8355010900460178029002200c4013801d019d00c600380cf01e2009c309805b005b022438c4011800e033c07880270c260044016809f1532014c2d4820d040200247d9402d811a523c01f4011800e00a406780f1004e00d40ff857d0a2a175c0084029819e009c010803b003e38040f08aa317de027c49f802d1775009e5a98007005e03c401280cf181a07844e2902a804b004c05a401b8072305447a8aba802b03ec37487af126a41bc9c7877f04fa0132007c007178900360f0866500124adc0f081ff0db6520c6ab83e30dce065c13f80fb20de005410d8cc70b4500260868008801710ec1604009804a003c2cf85a1003641bc00680090dd21bac2a686dd0dfe0b04005830e804b003c9e1858703ca1b8436d87630dce45e4290906e801f003c00dc59700b1003e02485970b3e168428e80cf040200640a9805903fe16d400486e90dd6065c36e86f30dfe0b0418781d503ae02bc1108027054a0a6c0ff8009032e07ac00d858f004a0b7411482f3114a09dc0479101105a024c0078f38804b2294576871b05bd00860a98018801b13742f68009059604840cb86e90dda1bac36e876d0dfe4adc295830f00d20102000c06b0001002e26e802103ce03ec01281e50bde184c0068067001601a466e81d917761ba437685970e3e19443b682a90cea14ac36886d90dae13fc2808cb10e5600cc25f842d08d612641fb8046801b03ec0068020804b065c1f1849f271e1ebc3d886dd0dd60b0c087893480432c543bf812117a646140f287af0406065407d86dd058645cc9738e5a803f520c58a89270cca355c0cb80650049006e00d801d154607fc24d8070803b07fc24d849d0079006e15080ce8033011400040178c5e18b41478019051224ec050400f808649ca000c06f0c5a18bc000800f051e005c04580910032026c57482aa802f02d403786250002018c03680870176006c00b800f00ee001c07886130052473c396907b059a127410780e701d6012c2a480991f8d003e06880e3000200a400b8007041e19540488051003e0da420480828003008405a8007002e01bc317800f00f601f4067800100520df400e837b00ee01b401880f100c6006c04b89b100aa21741d3802d0146027403f8c1b0289028e7e28fd91fb603fc083409d89923d6421a8eda812f001c00b8021019e000401480b500ee01b4078801b00aa217448791ce80ab0154067400f98c6062c0074021816a01dc00b800701e2006c067802100ab) (ReplayFast.packedGroup 3 0x9c01080190006016c5c58bb90582355c4939483162a007c24b86e30dba005426187350231000e00180750b9201e2001c04f000e03c400281d5004e184c16086db0dca1b9c31180170005006600c804f139d0066003800503aa0b0436d86e7002226c4633805d002f033c01380350b6a2d9a008c7c700ba001c3e389b1000a0e9c12480cf03aa009c01086130bde07fc33282c11aae249ca41849b032e0f8c13f86db20f603ec0328031011e1cb42c585670cae104404a4005800e007427b80110046009c30980cf016a00a4002807301e2006400b802b007e0204a47402b819e00340134029819e1534013800d00a5)) (q (ReplayFast.packedGroup 2 0x152428e801a800f001c005c009019d001e003800e800300040014007819e13742a681e1001604e40f0842f0a8a1ba4706400580a2000e00380050006033c0138011001a017a008c011000a000c0678027001a00bc01d4011800a000c2498027019e184c006802c800b001401281f08007001c008800503aa) (q (ReplayFast.packedGroup 1 0x3052001c05b019e000c2a48cc700b10006067800913c6000400782fb000e033c009858f0a3a022c1008259246d001e00580071819003e00580cf0006) (ReplayFast.packedGroup 0 0x2d400280250002001c0018025019e003460040078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32689 : (runProg 6 (evenMask 217) (s32689,get4 s32689 0) p32689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h26 h27 h28 h30 h31 h36 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4171 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z926 27),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z2071,(R (R Z5854 u56 56) u120 120),Z2071,Z2071⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6746,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z189,(R (R Z4662 u56 56) u120 120),Z189,Z189⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2320,(R Z6076 u99 99),Z2320,Z2320⟩,⟨Z3386,(R Z6885 u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4846 u36 36) u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1600 u91 91),Z5601,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2576,(R Z6342 u80 80),Z2576,Z2576⟩,⟨Z3618,(R Z7118 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z621 u14 14),(R Z4984 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5734 u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 Z2780 62),Z6524,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R Z7539 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4243 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R (R Z5153 u84 84) u117 117),Z983,Z983⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5956,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6780 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4706 u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1193,(R Z5294 u117 117),Z1193,Z1193⟩,⟨Z2411,(R Z6156 u108 108),Z2411,Z2411⟩,⟨Z3446,(R Z6919 u77 77),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),Z4878,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1656 u80 80),(R Z5652 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2620,Z6380,Z2620,Z2620⟩,⟨Z3677,(R Z7217 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5008 u14 14) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1921 u117 117),Z5762,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2843,(R Z6568 u28 28),Z2843,Z2843⟩,⟨Z3875,(R Z7596 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4475 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5181 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2171,(R Z5990 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3302 126),(R Z6808 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4739 u14 14) u36 36),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5525 u36 36),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2459,(R Z6218 u108 108),Z2459,Z2459⟩,⟨Z3515,(R Z6996 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4904 u14 14) u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1734 u36 36),(R (R Z5686 u36 36) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u99 99),(R Z6424 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3733,(R Z7403 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z5034 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,(R (R Z5785 u117 117) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2950 121),(R Z6632 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3998,(R (R Z7688 u28 28) u31 31),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4574 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5243 u117 117),Z1110,Z1110⟩,⟨Z2261,Z6026,Z2261,Z2261⟩,⟨Z3337,(R Z6843 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),Z4778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u31 31),(R Z5565 u127 127),(R (R (R Z1470 u25 25) u30 30) u31 31),(R (R (R Z1470 u25 25) u30 30) u31 31)⟩,⟨(R u57 Z2518 57),(R Z6294 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7083,Z3568,Z3568⟩⟩,⟨⟨Z557,(R Z4931 u14 14),Z557,Z557⟩,⟨Z1757,(R (R Z5707 u36 36) u127 127),Z1757,Z1757⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6468 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,Z7490,Z3778,Z3778⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5054 u14 14) u56 56) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1996 7),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4100 u14 14),(R (R Z7755 u28 28) u108 108),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2081 u120 120),(R (R Z5859 u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3118 u108 108),Z6751,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z194,Z4674,Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6098,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3413,Z6889,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z367 71),Z4852,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5614 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2585 u58 58),Z6354,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3635,(R (R Z7133 u28 28) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z4988 u14 14) u56 56) u120 120),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨(R Z1870 u108 108),(R Z5739 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2792 62),(R (R Z6534 u28 28) u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3841,(R Z7578 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4251 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z994 u28 28),(R Z5167 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2140,Z5964,Z2140,Z2140⟩,⟨(R u126 Z3199 126),(R (R Z6789 u80 80) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z290,(R (R (R Z4712 u56 56) u117 117) u120 120),Z290,Z290⟩,⟨(R Z1205 u56 56),(R Z5299 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2426 u43 43),(R Z6172 u77 77),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3471,(R Z6931 u77 77),Z3471,Z3471⟩⟩,⟨⟨Z440,Z4883,Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z5657 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6392,Z2635,Z2635⟩,⟨Z3692,(R (R Z7253 u28 28) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z777,(R Z5013 u14 14),Z777,Z777⟩,⟨Z1925,(R Z5767 u127 127),Z1925,Z1925⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6580 u31 31),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3879,(R Z7612 u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5188 u84 84) u117 117),Z1076,Z1076⟩,⟨(R (R Z2188 u108 108) u110 110),Z5998,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3318,(R Z6814 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z316 7),(R Z4746 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u27 (R Z1362 u25 25) 27) u28 28) u31 31),Z5536,(R (R (R u27 (R Z1362 u25 25) 27) u28 28) u31 31),(R (R (R u27 (R Z1362 u25 25) 27) u28 28) u31 31)⟩,⟨Z2472,Z6232,Z2472,Z2472⟩,⟨Z3524,Z7014,Z3524,Z3524⟩⟩,⟨⟨Z493,(R (R Z4911 u14 14) u84 84),Z493,Z493⟩,⟨Z1741,(R (R Z5692 u36 36) u127 127),Z1741,Z1741⟩,⟨Z2666,Z6432,Z2666,Z2666⟩,⟨Z3747,(R Z7418 u80 80),Z3747,Z3747⟩⟩,⟨⟨(R u65 Z849 65),(R Z5040 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u110 110),Z5817,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2954 121),(R Z6644 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4017,(R Z7695 u28 28),Z4017,Z4017⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z5250 u36 36),Z1119,Z1119⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨Z3352,(R Z6850 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),Z4782,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1495,(R Z5577 u117 117),Z1495,Z1495⟩,⟨(R u57 Z2525 57),(R Z6306 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,(R Z7088 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z574,(R (R Z4967 u14 14) u36 36),Z574,Z574⟩,⟨Z1762,(R Z5713 u117 117),Z1762,Z1762⟩,⟨Z2722,Z6492,Z2722,Z2722⟩,⟨Z3784,Z7500,Z3784,Z3784⟩⟩,⟨⟨Z887,(R (R Z5061 u36 36) u84 84),Z887,Z887⟩,⟨(R u71 Z2013 71),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z6710,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4111 u14 14) u56 56) u120 120),(R Z7762 u28 28),(R (R (R Z4111 u14 14) u56 56) u120 120),(R (R (R Z4111 u14 14) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4188 u84 84) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5140 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2093 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3124,(R Z6755 u31 31),Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4684 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5286,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2356 62),Z6116,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),Z4860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5640 u56 56) u120 120),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2602,(R Z6362 u28 28),Z2602,Z2602⟩,⟨Z3647,Z7150,Z3647,Z3647⟩⟩,⟨⟨Z705,(R (R Z4995 u14 14) u36 36),Z705,Z705⟩,⟨Z1894,(R (R Z5744 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R (R Z7588 u28 28) u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4411 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z5171 u84 84) u127 127),Z1044,Z1044⟩,⟨Z2147,(R Z5972 u80 80),Z2147,Z2147⟩,⟨(R u126 Z3204 126),(R Z6796 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z295,(R (R Z4723 u56 56) u120 120),Z295,Z295⟩,⟨(R Z1229 u84 84),(R (R Z5304 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2432 107),Z6184,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3493,Z6957,Z3493,Z3493⟩⟩,⟨⟨Z470,(R (R Z4891 u56 56) u120 120),Z470,Z470⟩,⟨(R u65 Z1692 65),(R Z5665 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z6406,Z2643,Z2643⟩,⟨Z3710,(R Z7307 u77 77),Z3710,Z3710⟩⟩,⟨⟨(R Z781 u14 14),(R (R (R Z5018 u14 14) u56 56) u120 120),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1937,Z5772,Z1937,Z1937⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6592 u31 31),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3883,(R Z7623 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4543 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5192 u84 84) u127 127),Z1088,Z1088⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6006,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3322,(R Z6820 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z320 71),(R Z4751 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1439,(R Z5541 u127 127),Z1439,Z1439⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6248 u77 77),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3546,(R Z7049 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1749,(R Z5696 u36 36),Z1749,Z1749⟩,⟨Z2681,Z6442,Z2681,Z2681⟩,⟨Z3754,(R Z7432 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z856 65),(R Z5045 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),(R Z5822 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z6658 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4034 u117 117),(R (R Z7736 u28 28) u31 31),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z4628,Z141,Z141⟩,⟨Z1125,(R (R Z5257 u36 36) u127 127),Z1125,Z1125⟩,⟨Z2302,Z6048,Z2302,Z2302⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),Z4816,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),(R (R Z5584 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),(R (R Z6316 u31 31) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7096,Z3589,Z3589⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4972 u14 14),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5725,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2729,Z6504,Z2729,Z2729⟩,⟨Z3801,(R Z7518 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5067 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6724 u99 99),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,⟨(R Z4122 u84 84),(R Z7786 u31 31),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R (R Z5147 u84 84) u127 127),Z976,Z976⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6766 u77 77),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4698 u56 56) u120 120),Z247,Z247⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2370 u14 14),(R Z6130 u28 28),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3430,(R Z6897 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4865 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1650,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1650,Z1650⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3665,(R (R Z7192 u28 28) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R Z5004 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,(R (R Z5750 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2837,(R (R Z6554 u28 28) u108 108),Z2837,Z2837⟩,⟨Z3866,(R Z7592 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4458 u56 56) u120 120),Z35,Z35⟩,⟨Z1051,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨(R Z2157 u58 58),Z5980,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3232 u64 64),Z6804,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5310 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2451 u127 127),(R Z6196 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,Z6969,Z3503,Z3503⟩⟩,⟨⟨Z481,(R (R (R Z4898 u56 56) u117 117) u120 120),Z481,Z481⟩,⟨(R u65 Z1704 65),(R (R Z5671 u36 36) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6416 u31 31),Z2652,Z2652⟩,⟨Z3725,(R Z7330 u77 77),Z3725,Z3725⟩⟩,⟨⟨Z811,(R Z5030 u14 14),Z811,Z811⟩,⟨Z1951,(R (R Z5776 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u57 Z2940 57),(R Z6614 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3903 u84 84),(R (R Z7643 u28 28) u31 31),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4559,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5237,Z1105,Z1105⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6014 u108 108),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3326,(R Z6830 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R Z4772 u36 36),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5559,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6264 u77 77),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3551,(R Z7069 u80 80),Z3551,Z3551⟩⟩,⟨⟨Z550,(R Z4924 u14 14),Z550,Z550⟩,⟨Z1753,(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),Z1753,Z1753⟩,⟨Z2695,(R Z6456 u28 28),Z2695,Z2695⟩,⟨Z3762,(R (R Z7445 u28 28) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5050 u14 14) u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1990 7),(R Z5827 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4046 u127 127),(R (R Z7744 u28 28) u108 108),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4637 u56 56) u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1129,(R Z5264 u117 117),Z1129,Z1129⟩,⟨Z2313,Z6058,Z2313,Z2313⟩,⟨Z3376,Z6872,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z341 7),(R Z4838 u36 36),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5595 u36 36) u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2561,(R Z6328 u80 80),Z2561,Z2561⟩,⟨Z3613,Z7102,Z3613,Z3613⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4978 u14 14) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1857,Z5730,Z1857,Z1857⟩,⟨Z2741,Z6512,Z2741,Z2741⟩,⟨Z3811,(R (R Z7527 u28 28) u108 108),Z3811,Z3811⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5071 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2057,(R Z5848 u117 117),Z2057,Z2057⟩,⟨Z3071,Z6734,Z3071,Z3071⟩,⟨(R (R Z4142 u36 36) u84 84),Z7841,(R (R Z4142 u36 36) u84 84),(R (R Z4142 u36 36) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4172 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z935 27),(R Z5117 u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2074,(R Z5856 u127 127),Z2074,Z2074⟩,⟨Z3102,(R Z6748 u77 77),Z3102,Z3102⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4663 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,Z6078,Z2332,Z2332⟩,⟨Z3388,(R Z6886 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4848 u36 36) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5605 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2581 u58 58),(R Z6348 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3619,Z7126,Z3619,Z3619⟩⟩,⟨⟨Z625,(R Z4985 u14 14),Z625,Z625⟩,⟨(R Z1867 u99 99),(R (R Z5735 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2781 62),Z6526,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7540,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4244 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R (R (R Z5154 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6782 u80 80),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z287,(R Z4708 u127 127),Z287,Z287⟩,⟨Z1196,(R (R Z5295 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2415,Z6162,Z2415,Z2415⟩,⟨Z3449,(R Z6920 u77 77),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z427 65),(R Z4879 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1657 u80 80),(R Z5653 u36 36),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,⟨Z3689,(R Z7223 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5009 u14 14) u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1922 u117 117),(R Z5764 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6572 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,(R Z7603 u31 31),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4494 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),(R (R Z5182 u84 84) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5992 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R Z6809 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4741 u14 14),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z5529 u36 36) u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2461,(R Z6220 u108 108),Z2461,Z2461⟩,⟨Z3517,(R (R Z6997 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4907 u14 14) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1735 u36 36),(R Z5687 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2663 u99 99),Z6426,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3735,(R Z7409 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),(R Z5036 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R (R Z5786 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2951 121),(R Z6636 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4002 u36 36),(R Z7692 u28 28),(R Z4002 u36 36),(R Z4002 u36 36)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z5244 u56 56) u120 120),Z1112,Z1112⟩,⟨(R (R Z2263 u36 36) u43 43),Z6028,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3339,(R (R Z6844 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z330 71),Z4779,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5566,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u57 Z2521 57),(R Z6296 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,Z7084,Z3569,Z3569⟩⟩,⟨⟨Z559,(R (R Z4933 u14 14) u117 117),Z559,Z559⟩,⟨Z1758,Z5709,Z1758,Z1758⟩,⟨(R (R Z2717 u84 84) u120 120),Z6472,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3780,(R Z7491 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u26 Z881 26),(R (R (R (R Z5055 u14 14) u56 56) u120 120) u127 127),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1997 7),(R Z5833 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6694 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4104 u14 14),(R Z7758 u28 28),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z966 u84 84),(R (R Z5132 u36 36) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R (R Z5860 u56 56) u120 120),Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z6752,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4676,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2347 u77 77),Z6100,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3415,Z6890,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z370 71),Z4853,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5626,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2586 u58 58),Z6356,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3642,(R Z7135 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),(R (R Z4990 u14 14) u127 127),(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1871,(R (R Z5740 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2795 u56 56),(R (R Z6536 u28 28) u31 31),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3854,(R Z7579 u31 31),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4371,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5168 u84 84) u117 117),Z1023,Z1023⟩,⟨Z2141,(R Z5966 u77 77),Z2141,Z2141⟩,⟨(R u126 Z3200 126),(R Z6791 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z291,(R Z4714 u117 117),Z291,Z291⟩,⟨(R Z1207 u56 56),(R (R Z5300 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2428 107),(R Z6176 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,(R Z6938 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4886 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1666 1),(R (R Z5659 u36 36) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,Z6394,Z2637,Z2637⟩,⟨Z3696,(R (R Z7261 u31 31) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z778,(R Z5014 u14 14),Z778,Z778⟩,⟨Z1927,Z5768,Z1927,Z1927⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6584 u31 31),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3880,(R (R Z7614 u99 99) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u107 Z2228 107),Z6000,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,Z6816,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4748 u14 14) u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31),Z5537,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31)⟩,⟨(R Z2475 u64 64),(R (R Z6236 u77 77) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3525,(R Z7038 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4913 u14 14) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1743,(R Z5693 u36 36),Z1743,Z1743⟩,⟨Z2668,(R Z6434 u108 108),Z2668,Z2668⟩,⟨Z3750,(R (R Z7419 u80 80) u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5041 u14 14) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1975 u110 110),(R Z5819 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2955 121),(R Z6646 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4026,(R Z7703 u31 31),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4586 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5251 u36 36),Z1121,Z1121⟩,⟨Z2296,(R Z6040 u77 77),Z2296,Z2296⟩,⟨Z3353,(R Z6854 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z334,(R Z4783 u127 127),Z334,Z334⟩,⟨(R Z1496 u77 77),(R (R Z5578 u56 56) u120 120),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u121 Z2535 121),(R Z6308 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7089,Z3575,Z3575⟩⟩,⟨⟨Z575,(R Z4968 u14 14),Z575,Z575⟩,⟨Z1763,(R (R Z5714 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2723,(R Z6494 u28 28),Z2723,Z2723⟩,⟨Z3786,(R Z7502 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z897,(R Z5063 u84 84),Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z5837 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6713,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,⟨(R (R (R Z4112 u14 14) u56 56) u120 120),(R (R Z7765 u28 28) u108 108),(R (R (R Z4112 u14 14) u56 56) u120 120),(R (R (R Z4112 u14 14) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R Z5141 u84 84),Z971,Z971⟩,⟨(R Z2105 u43 43),(R (R Z5866 u56 56) u120 120),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6760 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4686,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2360 62),Z6118,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R Z6894 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z4861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2607,(R Z6364 u28 28),Z2607,Z2607⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4999 u14 14) u36 36) u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1895,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1895,Z1895⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6548 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3861,(R Z7589 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4412 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5172 u84 84),Z1046,Z1046⟩,⟨Z2149,Z5974,Z2149,Z2149⟩,⟨(R u126 Z3206 126),(R Z6799 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z296,(R (R Z4724 u56 56) u120 120),Z296,Z296⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2434 107),Z6188,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,Z6960,Z3498,Z3498⟩⟩,⟨⟨Z473,Z4892,Z473,Z473⟩,⟨(R u65 Z1694 65),(R Z5666 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z6408,Z2644,Z2644⟩,⟨Z3712,(R Z7309 u77 77),Z3712,Z3712⟩⟩,⟨⟨(R Z782 u14 14),(R Z5019 u14 14),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1945,(R Z5773 u127 127),Z1945,Z1945⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6594 u31 31),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3885,Z7632,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4544 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,Z5224,Z1089,Z1089⟩,⟨(R (R u107 Z2238 107) u108 108),Z6008,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3323,(R Z6822 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z321 71),(R Z4762 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5544,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6252 u77 77),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3547,(R Z7054 u77 77),Z3547,Z3547⟩⟩,⟨⟨Z546,(R (R (R (R Z4918 u14 14) u56 56) u84 84) u120 120),Z546,Z546⟩,⟨Z1750,(R (R Z5697 u36 36) u127 127),Z1750,Z1750⟩,⟨(R (R Z2689 u36 36) u56 56),Z6448,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3756,(R Z7436 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z859,(R (R Z5046 u14 14) u127 127),Z859,Z859⟩,⟨(R u7 Z1984 7),(R Z5824 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4036 u117 117),(R (R (R Z7737 u28 28) u31 31) u108 108),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨Z162,Z4632,Z162,Z162⟩,⟨Z1126,Z5258,Z1126,Z1126⟩,⟨Z2304,Z6050,Z2304,Z2304⟩,⟨Z3372,Z6861,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z338 7),Z4818,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),(R (R Z6322 u80 80) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4973 u14 14),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5726,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2731,(R Z6506 u99 99),Z2731,Z2731⟩,⟨Z3803,Z7520,Z3803,Z3803⟩⟩,⟨⟨(R Z913 u84 84),(R Z5068 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2052 u36 36),(R (R Z5844 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z6729,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4123 u84 84),(R (R Z7793 u31 31) u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R Z5149 u84 84),Z977,Z977⟩,⟨(R u121 Z2119 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6768 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4699 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1182,(R Z5291 u127 127),Z1182,Z1182⟩,⟨Z2401,(R Z6132 u28 28),Z2401,Z2401⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z405 1),(R Z4867 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1653 u80 80),(R (R Z5649 u117 117) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2612,(R Z6374 u99 99),Z2612,Z2612⟩,⟨Z3666,(R (R Z7198 u80 80) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z720 7),(R Z5005 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1918 u117 117),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2839,(R Z6560 u28 28),Z2839,Z2839⟩,⟨Z3868,(R (R Z7593 u28 28) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4459 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R (R Z5177 u84 84) u127 127),Z1054,Z1054⟩,⟨(R Z2159 u58 58),Z5984,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6805,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4730 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,(R Z6198 u31 31),Z2454,Z2454⟩,⟨Z3505,(R Z6972 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z484,(R (R Z4900 u117 117) u127 127),Z484,Z484⟩,⟨(R Z1706 u99 99),(R Z5681 u36 36),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2657,Z6418,Z2657,Z2657⟩,⟨Z3727,(R (R Z7357 u28 28) u77 77),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z814 1),(R Z5031 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R Z5778 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6624,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3978 u84 84),(R (R Z7648 u28 28) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z5239,Z1107,Z1107⟩,⟨Z2254,(R Z6016 u108 108),Z2254,Z2254⟩,⟨Z3328,(R Z6835 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z326 71),Z4774,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5561,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2507,(R (R Z6268 u77 77) u99 99),Z2507,Z2507⟩,⟨Z3563,(R (R Z7072 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z551,(R (R Z4925 u14 14) u36 36),Z551,Z551⟩,⟨Z1754,(R (R Z5703 u36 36) u117 117),Z1754,Z1754⟩,⟨Z2700,(R Z6460 u31 31),Z2700,Z2700⟩,⟨Z3763,(R (R Z7448 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R (R Z5051 u14 14) u56 56) u117 117) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1992 7),(R Z5828 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6674 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4052 u14 14) u84 84),(R (R (R Z7750 u28 28) u99 99) u108 108),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4639 u56 56) u120 120),Z182,Z182⟩,⟨(R u7 Z1132 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2316,Z6060,Z2316,Z2316⟩,⟨Z3382,(R Z6879 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z342 7),(R Z4841 u36 36),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1546 126),(R Z5596 u36 36),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2566,(R Z6332 u80 80),Z2566,Z2566⟩,⟨Z3614,(R Z7103 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z615,(R Z4980 u14 14),Z615,Z615⟩,⟨Z1860,(R Z5731 u127 127),Z1860,Z1860⟩,⟨Z2744,Z6514,Z2744,Z2744⟩,⟨Z3823,(R Z7528 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z917,(R (R Z5072 u84 84) u127 127),Z917,Z917⟩,⟨Z2058,(R (R Z5849 u117 117) u127 127),Z2058,Z2058⟩,⟨(R (R Z3092 u58 58) u64 64),Z6735,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R Z4144 u36 36) u84 84),Z7842,(R (R Z4144 u36 36) u84 84),(R (R Z4144 u36 36) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4176 u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5120 u84 84),Z940,Z940⟩,⟨(R Z2079 u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3106,(R Z6749 u80 80),Z3106,Z3106⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4664 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6086 u108 108),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),Z4849,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5609,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2582 u58 58),Z6350,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3620,(R (R Z7130 u28 28) u99 99),Z3620,Z3620⟩⟩,⟨⟨Z695,(R Z4986 u14 14),Z695,Z695⟩,⟨(R (R Z1868 u99 99) u108 108),Z5736,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2789 62),Z6530,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,Z7544,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z5156 u84 84) u127 127),Z989,Z989⟩,⟨(R u121 Z2128 121),Z5960,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z288,(R (R (R Z4709 u56 56) u117 117) u120 120),Z288,Z288⟩,⟨Z1199,Z5296,Z1199,Z1199⟩,⟨Z2417,Z6164,Z2417,Z2417⟩,⟨Z3469,(R (R Z6925 u77 77) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4880 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1658 u80 80),(R Z5655 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2630,(R Z6386 u108 108),Z2630,Z2630⟩,⟨Z3690,(R Z7244 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R Z5010 u14 14),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨(R Z1923 u117 117),(R (R Z5765 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2849 u56 56),(R (R Z6574 u31 31) u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3877,(R Z7604 u31 31),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4502 u36 36) u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5994 u31 31),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3306 126),(R Z6811 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4744 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5532,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2463,Z6224,Z2463,Z2463⟩,⟨Z3519,(R Z7009 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4908 u14 14) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1739,(R (R Z5689 u36 36) u117 117),Z1739,Z1739⟩,⟨(R Z2664 u99 99),Z6428,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3737,(R Z7412 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5038 u14 14) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u110 110),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2952 121),(R (R Z6638 u99 99) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4006,(R (R Z7693 u28 28) u108 108),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4577 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5247 u36 36),Z1114,Z1114⟩,⟨(R (R Z2264 u36 36) u43 43),Z6030,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3341,(R Z6846 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),(R Z4780 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1475,(R (R Z5569 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u57 Z2522 57),(R Z6300 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,(R Z7085 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z561,(R (R (R Z4934 u14 14) u56 56) u120 120),Z561,Z561⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨(R (R Z2718 u84 84) u120 120),Z6484,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3782,(R Z7497 u108 108),Z3782,Z3782⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5056 u14 14) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R Z6698 u108 108),Z3018,Z3018⟩,⟨(R (R Z4105 u14 14) u117 117),(R (R Z7759 u28 28) u108 108),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5133 u36 36) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2089 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u108 108),Z6753,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4682 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5276 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2351 62),(R Z6112 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,(R Z6891 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4856 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1606,(R (R Z5629 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2596,Z6358,Z2596,Z2596⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z4991 u14 14) u36 36),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6538 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z7584 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4406 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨Z2143,(R Z5968 u77 77),Z2143,Z2143⟩,⟨(R u126 Z3201 126),Z6793,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z293,(R Z4716 u117 117),Z293,Z293⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨Z2429,Z6178,Z2429,Z2429⟩,⟨Z3475,(R Z6944 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u26 Z456 26),(R Z4888 u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1668 1),(R (R (R Z5660 u36 36) u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2638,Z6400,Z2638,Z2638⟩,⟨Z3703,Z7270,Z3703,Z3703⟩⟩,⟨⟨(R Z779 u14 14),(R Z5015 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1928,Z5769,Z1928,Z1928⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6586 u31 31) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3881,Z7621,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4541 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u107 Z2234 107),(R Z6002 u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z318 71),(R Z4749 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31),(R Z5538 u117 117),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31)⟩,⟨(R Z2477 u64 64),(R Z6240 u77 77),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,Z7039,Z3531,Z3531⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4914 u14 14) u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1744,(R (R Z5694 u36 36) u117 117),Z1744,Z1744⟩,⟨Z2670,(R Z6436 u108 108),Z2670,Z2670⟩,⟨Z3752,(R Z7421 u80 80),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z853 65),(R Z5042 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u110 110),(R (R Z5820 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6652 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4028,(R (R (R Z7734 u28 28) u31 31) u99 99),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4621,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R Z5254 u36 36) u117 117),Z1123,Z1123⟩,⟨Z2297,(R Z6044 u80 80),Z2297,Z2297⟩,⟨Z3355,(R Z6855 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),(R Z4814 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1497 u77 77),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u121 Z2541 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3577,Z7090,Z3577,Z3577⟩⟩,⟨⟨Z580,(R Z4969 u14 14),Z580,Z580⟩,⟨(R (R Z1787 u36 36) u43 43),Z5715,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2725,(R Z6500 u31 31),Z2725,Z2725⟩,⟨Z3789,Z7510,Z3789,Z3789⟩⟩,⟨⟨Z909,(R Z5065 u84 84),Z909,Z909⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6718,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4116 u14 14),(R Z7766 u28 28),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4221,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R (R (R Z5145 u56 56) u84 84) u120 120),Z973,Z973⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6762,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5288 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2362 62),Z6124,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z396 1),Z4862,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1634,(R Z5642 u127 127),Z1634,Z1634⟩,⟨Z2608,(R Z6366 u31 31),Z2608,Z2608⟩,⟨Z3651,Z7172,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5001 u14 14) u36 36) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,(R Z5748 u117 117),Z1897,Z1897⟩,⟨Z2825,(R Z6550 u28 28),Z2825,Z2825⟩,⟨Z3863,(R (R Z7590 u28 28) u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4419 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z5173 u84 84),Z1047,Z1047⟩,⟨Z2151,Z5976,Z2151,Z2151⟩,⟨(R u126 Z3208 126),Z6800,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z297,(R (R (R Z4726 u56 56) u120 120) u127 127),Z297,Z297⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5308 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2438 107),Z6192,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,(R Z6961 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z477,(R Z4893 u127 127),Z477,Z477⟩,⟨(R u65 Z1695 65),(R (R Z5668 u36 36) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z6410 u28 28),Z2646,Z2646⟩,⟨Z3713,(R Z7312 u77 77),Z3713,Z3713⟩⟩,⟨⟨Z783,(R (R Z5020 u14 14) u127 127),Z783,Z783⟩,⟨Z1947,Z5774,Z1947,Z1947⟩,⟨(R u57 Z2938 57),(R Z6596 u31 31),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3886,(R Z7633 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R Z5231 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6010,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3324,(R Z6825 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5548 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6256 u28 28) u77 77),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3548,(R Z7062 u77 77),Z3548,Z3548⟩⟩,⟨⟨Z547,(R (R Z4919 u14 14) u84 84),Z547,Z547⟩,⟨Z1751,(R (R Z5698 u36 36) u117 117),Z1751,Z1751⟩,⟨(R (R Z2691 u36 36) u56 56),Z6450,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3759,(R Z7442 u80 80),Z3759,Z3759⟩⟩,⟨⟨Z864,(R (R Z5047 u14 14) u117 117),Z864,Z864⟩,⟨(R u7 Z1986 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6666,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4038 u56 56) u120 120),(R (R Z7740 u28 28) u31 31),(R (R Z4038 u56 56) u120 120),(R (R Z4038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4634 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨Z2308,Z6052,Z2308,Z2308⟩,⟨Z3373,(R Z6867 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),Z4819,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1536 126),(R Z5588 u36 36),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2556 u117 117),(R (R Z6324 u80 80) u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,Z7099,Z3593,Z3593⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4975 u14 14) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1791 u43 43),(R Z5728 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z6508 u99 99),Z2735,Z2735⟩,⟨Z3805,(R (R Z7522 u28 28) u31 31),Z3805,Z3805⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5845,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6731,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R Z4124 u84 84),(R Z7821 u99 99),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4241 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5150 u84 84),Z980,Z980⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6773 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4700 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1184,Z5292,Z1184,Z1184⟩,⟨Z2404,Z6148,Z2404,Z2404⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),Z4876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1654,(R (R Z5650 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2613,(R Z6376 u99 99),Z2613,Z2613⟩,⟨Z3670,(R Z7205 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z723 7),(R Z5006 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1919,(R Z5752 u127 127),Z1919,Z1919⟩,⟨Z2840,(R Z6562 u28 28),Z2840,Z2840⟩,⟨Z3873,(R Z7594 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,(R (R Z5179 u84 84) u117 117),Z1060,Z1060⟩,⟨(R Z2161 u58 58),Z5986,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6806,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4732 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),(R Z5312 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2455,(R Z6200 u31 31),Z2455,Z2455⟩,⟨Z3506,Z6980,Z3506,Z3506⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4901 u56 56) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1712,(R (R (R Z5684 u36 36) u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2660 u99 99),Z6420,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3729,(R (R Z7384 u77 77) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5032 u14 14) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R (R Z5780 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z6626,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩,⟨Z3982,(R Z7654 u31 31),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5240,Z1108,Z1108⟩,⟨Z2255,Z6020,Z2255,Z2255⟩,⟨Z3331,Z6837,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z327 71),Z4776,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R Z5562 u117 117),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6272 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R (R Z7078 u80 80) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z553,(R Z4926 u14 14),Z553,Z553⟩,⟨Z1755,(R (R (R Z5705 u36 36) u56 56) u120 120),Z1755,Z1755⟩,⟨Z2706,Z6462,Z2706,Z2706⟩,⟨Z3775,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3775,Z3775⟩⟩,⟨⟨Z877,(R (R Z5052 u14 14) u117 117),Z877,Z877⟩,⟨(R u7 Z1993 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R Z6676 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4054 u14 14),(R (R Z7752 u28 28) u99 99),(R Z4054 u14 14),(R Z4054 u14 14)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4640 u56 56) u120 120),Z185,Z185⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2318,(R Z6068 u31 31),Z2318,Z2318⟩,⟨Z3384,Z6883,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z343 7),(R Z4843 u36 36),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1581,Z5598,Z1581,Z1581⟩,⟨Z2567,(R (R Z6336 u80 80) u108 108),Z2567,Z2567⟩,⟨Z3615,Z7105,Z3615,Z3615⟩⟩,⟨⟨Z618,(R Z4981 u14 14),Z618,Z618⟩,⟨Z1863,Z5732,Z1863,Z1863⟩,⟨Z2772,Z6516,Z2772,Z2772⟩,⟨Z3824,(R Z7529 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u27 Z919 27),(R Z5110 u84 84),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z2061,(R (R Z5850 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6737,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,(R (R Z5123 u84 84) u117 117),Z956,Z956⟩,⟨(R Z2080 u120 120),(R Z5858 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,Z6750,Z3115,Z3115⟩⟩,⟨⟨(R Z192 u84 84),(R Z4670 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5273 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6094,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3412,Z6888,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z366 71),Z4851,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1603 u127 127),Z5610,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2584 u58 58),Z6351,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3633,(R Z7132 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R (R Z4987 u14 14) u117 117),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5737 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2790 62),Z6532,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,(R Z7568 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z992 u28 28),(R Z5165 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z6785 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z289,(R (R (R Z4711 u56 56) u117 117) u120 120),Z289,Z289⟩,⟨Z1203,(R Z5297 u127 127),Z1203,Z1203⟩,⟨(R Z2423 u43 43),Z6168,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R Z6926 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R Z436 u77 77),(R Z4882 u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1659,(R Z5656 u36 36),Z1659,Z1659⟩,⟨Z2632,Z6390,Z2632,Z2632⟩,⟨Z3691,(R Z7252 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z768,(R (R Z5011 u14 14) u127 127),Z768,Z768⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R (R Z6576 u31 31) u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3878,(R Z7608 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4506 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2187 u110 110),(R Z5996 u31 31),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6812,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4745 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5535,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2467,Z6226,Z2467,Z2467⟩,⟨Z3521,Z7010,Z3521,Z3521⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4910 u14 14) u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1740,(R (R (R Z5690 u36 36) u56 56) u120 120),Z1740,Z1740⟩,⟨(R Z2665 u99 99),Z6430,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3739,(R (R Z7413 u28 28) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5039 u14 14) u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1972 u110 110),(R Z5788 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6642 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4010,(R Z7694 u28 28),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4578 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5248 u36 36),Z1118,Z1118⟩,⟨(R (R Z2267 u36 36) u43 43),Z6031,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3351,(R (R Z6849 u31 31) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4781 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,(R (R Z5574 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u57 Z2524 57),(R Z6304 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,Z7087,Z3572,Z3572⟩⟩,⟨⟨Z564,(R Z4935 u14 14),Z564,Z564⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨Z2720,Z6486,Z2720,Z2720⟩,⟨Z3783,Z7499,Z3783,Z3783⟩⟩,⟨⟨(R u26 Z884 26),(R Z5059 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2012 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),Z6708,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4110 u14 14) u56 56) u120 120),(R Z7761 u28 28),(R (R (R Z4110 u14 14) u56 56) u120 120),(R (R (R Z4110 u14 14) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4184 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R (R Z5135 u36 36) u56 56) u84 84) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2091 57),(R Z5862 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3123 u108 108),(R Z6754 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4683 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),Z6114,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,(R Z6892 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z387,Z4857,Z387,Z387⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5635 u56 56) u120 120),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2598,Z6360,Z2598,Z2598⟩,⟨Z3645,Z7147,Z3645,Z3645⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4994 u14 14) u36 36),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,Z7586,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5170 u84 84),Z1038,Z1038⟩,⟨Z2145,(R Z5970 u80 80),Z2145,Z2145⟩,⟨(R u126 Z3203 126),Z6795,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z294,(R (R Z4722 u56 56) u120 120),Z294,Z294⟩,⟨Z1222,(R Z5302 u127 127),Z1222,Z1222⟩,⟨Z2431,Z6180,Z2431,Z2431⟩,⟨Z3491,(R Z6949 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z462 u14 14),(R Z4890 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5664 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z6404,Z2640,Z2640⟩,⟨Z3708,(R (R Z7301 u77 77) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R Z780 u14 14),(R Z5016 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1931,(R (R Z5771 u56 56) u120 120),Z1931,Z1931⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6588 u31 31) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3882,Z7622,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4542 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1082,Z1082⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6004 u99 99),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3321,Z6818,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u14 14) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z5539 u56 56) u120 120),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2488,(R Z6244 u77 77),Z2488,Z2488⟩,⟨Z3545,Z7040,Z3545,Z3545⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4915 u14 14) u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1746,(R (R (R Z5695 u36 36) u56 56) u120 120),Z1746,Z1746⟩,⟨Z2675,Z6440,Z2675,Z2675⟩,⟨Z3753,(R Z7426 u80 80),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5044 u14 14) u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6656,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4030,(R (R Z7735 u28 28) u31 31),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4626,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R (R (R Z5255 u36 36) u56 56) u120 120),Z1124,Z1124⟩,⟨Z2300,Z6046,Z2300,Z2300⟩,⟨Z3357,(R Z6856 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z336 7),Z4815,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u77 77),(R (R Z5583 u117 117) u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u121 Z2542 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7091 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z586,(R Z4971 u14 14),Z586,Z586⟩,⟨(R Z1788 u36 36),(R Z5716 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2726,Z6502,Z2726,Z2726⟩,⟨Z3799,(R Z7512 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5066 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6720,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,⟨(R Z4121 u84 84),(R Z7768 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4226,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R Z5146 u84 84),Z974,Z974⟩,⟨(R u121 Z2115 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6765 u77 77),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2365 62),Z6126,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R Z4864 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R (R Z5644 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2610,(R Z6368 u31 31),Z2610,Z2610⟩,⟨Z3663,(R (R Z7184 u77 77) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R Z5002 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1899,(R (R Z5749 u117 117) u127 127),Z1899,Z1899⟩,⟨Z2836,(R Z6552 u28 28),Z2836,Z2836⟩,⟨Z3864,(R Z7591 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R (R Z5174 u84 84) u117 117),Z1049,Z1049⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6802 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z298,(R (R (R Z4727 u56 56) u120 120) u127 127),Z298,Z298⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5309 u117 117) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2440 107),(R Z6194 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,(R Z6967 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z479,(R (R Z4895 u56 56) u120 120),Z479,Z479⟩,⟨(R u65 Z1703 65),(R (R (R Z5669 u36 36) u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z6412 u28 28),Z2648,Z2648⟩,⟨Z3715,(R (R Z7322 u28 28) u77 77),Z3715,Z3715⟩⟩,⟨⟨(R Z784 u14 14),(R Z5029 u14 14),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1950,(R Z5775 u117 117),Z1950,Z1950⟩,⟨(R u57 Z2939 57),(R Z6600 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3898 u14 14),Z7641,(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R (R Z5232 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6012,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3325,(R Z6829 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z324 71),Z4771,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5550 u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6260 u31 31) u77 77),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3550,(R Z7068 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z548,(R (R (R Z4920 u14 14) u84 84) u127 127),Z548,Z548⟩,⟨Z1752,(R (R (R Z5699 u36 36) u56 56) u120 120),Z1752,Z1752⟩,⟨Z2694,Z6452,Z2694,Z2694⟩,⟨Z3760,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u26 Z866 26),(R (R (R Z5048 u14 14) u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1987 7),Z5826,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6670,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4042,(R Z7743 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4636 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1128,Z5262,Z1128,Z1128⟩,⟨Z2310,Z6056,Z2310,Z2310⟩,⟨Z3375,(R Z6868 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4835 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),(R Z5591 u36 36),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6326 u80 80),Z2560,Z2560⟩,⟨Z3596,(R Z7100 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z4976 u14 14) u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1856,(R (R Z5729 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2740,Z6510,Z2740,Z2740⟩,⟨Z3806,(R Z7526 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6733 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4135 u84 84),(R Z7822 u99 99),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4242 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5151 u84 84),Z982,Z982⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5954,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),(R (R Z6775 u77 77) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z270,Z4704,Z270,Z270⟩,⟨Z1187,Z5293,Z1187,Z1187⟩,⟨Z2409,(R Z6154 u108 108),Z2409,Z2409⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z421 65),Z4877,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1655 u80 80),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2619,Z6378,Z2619,Z2619⟩,⟨Z3672,(R Z7211 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z748 71),(R Z5007 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u117 117),Z5761,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2842,(R Z6566 u28 28),Z2842,Z2842⟩,⟨Z3874,(R Z7595 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4474 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R Z2162 u58 58),Z5988,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6807,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4733 u14 14) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5518 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2458,Z6212,Z2458,Z2458⟩,⟨Z3512,Z6990,Z3512,Z3512⟩⟩,⟨⟨Z488,(R (R (R Z4902 u56 56) u120 120) u127 127),Z488,Z488⟩,⟨Z1729,(R Z5685 u36 36),Z1729,Z1729⟩,⟨Z2661,(R Z6422 u99 99),Z2661,Z2661⟩,⟨Z3732,(R (R Z7401 u28 28) u80 80),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5033 u14 14) u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1962,Z1962⟩,⟨(R u121 Z2949 121),(R Z6630 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3984,(R Z7659 u31 31),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5241,Z1109,Z1109⟩,⟨Z2258,Z6022,Z2258,Z2258⟩,⟨Z3333,(R (R Z6839 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),Z4777,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u31 31),(R (R Z5563 u56 56) u120 120),(R (R (R Z1469 u25 25) u30 30) u31 31),(R (R (R Z1469 u25 25) u30 30) u31 31)⟩,⟨(R u57 Z2512 57),(R Z6292 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7082,Z3566,Z3566⟩⟩,⟨⟨Z555,(R Z4929 u14 14),Z555,Z555⟩,⟨Z1756,(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),Z1756,Z1756⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6466 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,(R Z7466 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u26 Z878 26),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6682,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4056 u14 14),(R (R Z7753 u28 28) u99 99),(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4644,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5267 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2319,(R Z6074 u99 99),Z2319,Z2319⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4845 u36 36) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1582,Z5600,Z1582,Z1582⟩,⟨Z2573,(R Z6340 u80 80),Z2573,Z2573⟩,⟨Z3616,Z7107,Z3616,Z3616⟩⟩,⟨⟨(R Z620 u14 14),(R Z4983 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5733,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 Z2777 62),(R Z6518 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z7538 u31 31),Z3825,Z3825⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z5111 u84 84) u117 117),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z2067,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6744 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4166 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32689 ok32689)
