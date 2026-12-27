import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870016523) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360920) (lf 96766955929620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1155085) (lf 123154362826848) (lf 1155085) (lf 1155085)) (node (lf 16644513974) (lf 100062269456436) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 1103503965637296166) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 127555697704992) (lf 3326231) (lf 3326231))) (node (node (lf 10182836931262867980292) (lf 109963377180726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235326147) (lf 1053942375477182518) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 7231790284410349322248) (lf 7047274569) (lf 7047274569)) (node (lf 3457353) (lf 999913477626380326) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 918820090991247388) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 1071971069651173384) (lf 131407076245678) (lf 131407076245678)) (node (lf 3473785) (lf 1044953874765250648) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335431) (lf 1116987273641295883) (lf 1335431) (lf 1335431)) (node (lf 105564995961004) (lf 1053968763756265512) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307530437) (lf 1130507970141470742) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941693) (lf 1044916484390305812) (lf 1941693) (lf 1941693))) (node (node (lf 918828892453732493) (lf 112160655638556) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992669) (lf 981894675969933364) (lf 12684992669) (lf 12684992669)) (node (lf 193520556769312) (lf 16443375792) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326247) (lf 96768029671460) (lf 3326247) (lf 3326247))) (node (node (lf 819742003734659206) (lf 136351925076026) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747322053) (lf 9150503897146556252218) (lf 117111747322053) (lf 117111747322053)) (node (lf 16644907238) (lf 882780298318970888) (lf 16644907238) (lf 16644907238)) (node (lf 3342681) (lf 122058140155998) (lf 3342681) (lf 3342681))) (node (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 1053962166686482522) (lf 59928551710733) (lf 59928551710733)) (node (lf 13651122103079349665842) (lf 8191020978444014092300) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 1116992772206690358) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461703204) (lf 9150404810258172526636) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254427451542) (lf 138001460477984) (lf 135254427451542) (lf 135254427451542)) (node (lf 3260675) (lf 855785094336987158) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 14630469672) (lf 1302663) (lf 1302663)) (node (lf 7084410014100092207262) (lf 1035951066443415604) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 138002669486142) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 1044925280483328036) (lf 3391797) (lf 3391797))) (node (node (lf 156132597465100) (lf 128656551526476) (lf 156132597465100) (lf 156132597465100)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 1126030764565946570) (lf 101164196904968) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3228003) (lf 107764488126532) (lf 3228003) (lf 3228003))) (node (node (lf 57727112241189) (lf 1053928081826021404) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963875027648652) (lf 1130493675550572552) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 972854491231895564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12886007872))) (node (node (node (lf 1368199) (lf 1117002667811340360) (lf 1368199) (lf 1368199)) (node (lf 135802102669479) (lf 8634058105779951190060) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 137999715713060) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 8560289131788860375062) (lf 3244301) (lf 3244301))) (node (node (lf 14027202705) (lf 128654404042796) (lf 14027202705) (lf 14027202705)) (node (lf 106115557171377) (lf 864791190724673590) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 134705745363048) (lf 135805726957799) (lf 135805726957799)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 1826975) (lf 15435874404) (lf 1826975) (lf 1826975)) (node (lf 128107668906181) (lf 1116998268758032448) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906480301) (lf 1044936277747367944) (lf 15906480301) (lf 15906480301)) (node (lf 3375473) (lf 1071975470918910040) (lf 3375473) (lf 3375473))) (node (node (lf 11068532857727317475340) (lf 119852807651368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573321) (lf 1103509461182251016) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 96766955618324) (lf 2040055) (lf 2040055)) (lf 16644104312)))) (node (node (node (node (lf 155659) (lf 136348502523944) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 1117004865827602472) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 134704134258708) (lf 1728659) (lf 1728659)) (node (lf 2056427) (lf 101165002440724) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017446539126980612) (lf 128649974808587) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 172627486793778) (lf 954865381221548084) (lf 172627486793778) (lf 172627486793778)) (node (lf 12913153249393756454942) (lf 138001460477994) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 13959217184) (lf 3473693) (lf 3473693))) (node (node (lf 85771907383428) (lf 12214632502) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 7527136375461634375738) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 8191020976244990836744) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440973) (lf 11811733546) (lf 3440973) (lf 3440973))) (node (node (lf 1351717) (lf 1116978477548339228) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 9150639015030982262860) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696963176) (lf 666609712812425228) (lf 24696963176) (lf 24696963176)) (lf 3219847))) (node (node (node (lf 1597603) (lf 109955995041803) (lf 1597603) (lf 1597603)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098997070630109380) (lf 1130514567211335702) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 210014640652382) (lf 1071971070456479764) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 385041) (lf 10469802012) (lf 385041) (lf 385041)) (node (lf 4362592315) (lf 1008918473160097844) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062288) (lf 138004682637422) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162411) (lf 1071953479344177188) (lf 3162411) (lf 3162411))) (node (node (lf 14698127507) (lf 12885721152) (lf 14698127507) (lf 14698127507)) (node (lf 954875284611965122) (lf 1008908577824047162) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16644907208) (lf 1044909887320227848) (lf 16644907208) (lf 16644907208)) (node (lf 3473755) (lf 972885283463430212) (lf 3473755) (lf 3473755))) (node (node (lf 88859811084653856798556166) (lf 9150485866255372320796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 1053965465221365856) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 828744804203675660) (lf 2007251) (lf 2007251)) (lf 100064618266635))) (node (node (node (lf 11074117765) (lf 954865381221548043) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 16443375648) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 972878684648833046) (lf 3482023) (lf 3482023))) (node (node (lf 1695903) (lf 15704342568) (lf 1695903) (lf 1695903)) (node (lf 864796144030826654) (lf 128649974808628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 107598678076773038304280612) (lf 1130534361105285182) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 8781623046772594769956) (lf 3522869) (lf 3522869))) (node (node (lf 12684861581) (lf 14227898452) (lf 12684861581) (lf 12684861581)) (node (lf 57730333745223) (lf 8486457142587358347328) (lf 57730333745223) (lf 57730333745223)) (node (lf 893035) (lf 882802293115224072) (lf 893035) (lf 893035)) (node (lf 3457381) (lf 1071964475802632260) (lf 3457381) (lf 3457381))) (node (node (lf 1333122667058085896) (lf 819749693805658152) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 96766419058700) (lf 958549) (lf 958549)) (lf 13690830859))) (node (node (node (lf 9740205138888510980100) (lf 112156897542155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554312) (lf 137999849701414) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 91264163037216) (lf 3211535) (lf 3211535))) (node (node (lf 5570224147) (lf 12885426228) (lf 5570224147) (lf 5570224147)) (node (lf 1153027620231151800) (lf 9150503894947532996662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805726941351) (lf 1103512766159634536) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 1044936279760633894) (lf 3506497) (lf 3506497))) (node (node (lf 35736342732817) (lf 136354877866086) (lf 35736342732817) (lf 35736342732817)) (node (lf 119311039013001) (lf 9150539933640156676168) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960527) (lf 7969849198544423469064) (lf 7449960527) (lf 7449960527)) (node (lf 3482023) (lf 1044949475510779966) (lf 3482023) (lf 3482023))) (node (node (lf 97318390243469) (lf 128649974415400) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 1103463281961631756) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023607) (lf 972858889278324756) (lf 2023607) (lf 2023607)) (lf 864776894657298443)))) (node (node (node (node (lf 548883) (lf 837764092583575563) (lf 548883) (lf 548883)) (node (lf 12819243183) (lf 1053958868151468072) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 134700240994326) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105595) (lf 882786895523250196) (lf 2105595) (lf 2105595))) (node (node (lf 112711552868493) (lf 1117021358502264843) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819341499) (lf 900825483422728244) (lf 12819341499) (lf 12819341499)) (node (lf 14967070927) (lf 138004682096682) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 792724804888477732) (lf 3211553) (lf 3211553))) (node (node (lf 116558702747780) (lf 109963645616186) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042054213) (lf 864793389747929146) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 828744803935240200) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391829) (lf 13960151082) (lf 3391829) (lf 3391829))) (node (node (lf 55528357437477) (lf 7527109337371195686940) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768067) (lf 8486511196778003169364) (lf 129207314768067) (lf 129207314768067)) (node (lf 958547) (lf 792714907673067532) (lf 958547) (lf 958547)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 6711312395) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 1008900880973856812) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070629994644) (lf 1130534358420930582) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249018081) (lf 82468069965846) (lf 17249018081) (lf 17249018081))) (node (node (lf 385035) (lf 11543085096) (lf 385035) (lf 385035)) (node (lf 96111964126363120197550110) (lf 1008922871206674484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 114361558663204) (lf 3309867) (lf 3309867))) (node (node (lf 119857371906194) (lf 116561655005256) (lf 119857371906194) (lf 119857371906194)) (node (lf 954875284410613892) (lf 1053944574500438074) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164705535475786) (lf 8781388844198808289288) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3318163) (lf 122057602613318) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427555) (lf 8265096193911231774748) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 1053968763756265572) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 76970511826956) (lf 2023635) (lf 2023635)) (lf 11543830572))) (node (node (node (lf 13221798021) (lf 1116994970222805003) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 918828888695078956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346960968) (lf 134705744511008) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178761) (lf 7969876227838769135638) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 102266124582956) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 7527109351664846848054) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 138002265882694) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 101166882275366) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 8486484164185122619456) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 1044931879700856840) (lf 893029) (lf 893029)) (node (lf 3457383) (lf 130854232637510) (lf 3457383) (lf 3457383))) (node (node (lf 58827831894059) (lf 1008900880973791272) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 1130511267736879112) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 101164465569804) (lf 2023543) (lf 2023543)) (lf 14630469643))) (node (node (node (lf 900799099506311300) (lf 116554944118795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 9150638997438796218412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221820584018) (lf 134702523793446) (lf 190221820584018) (lf 190221820584018)) (node (lf 3326223) (lf 11811733536) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 14630469684) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 8634031089679745056822) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 7231754255613330292744) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3195205) (lf 8191237165519779430438) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516225552) (lf 864776894657396764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 972891882211803272) (lf 1053952271081832520) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076833871) (lf 7969876220142187741192) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391859) (lf 1044949475913433156) (lf 3391859) (lf 3391859))) (node (node (lf 103915460010125) (lf 1008908577555300392) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 134701986709516) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583256) (lf 792723704303091732) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 85768618082315)))) (node (node (node (node (lf 1204357) (lf 981879282806915083) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 123152013983784) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623764) (lf 137998775959574) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105581) (lf 8560172037099036901396) (lf 2105581) (lf 2105581))) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107373) (lf 105559827677236) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 134703329181764) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 909817289648717860) (lf 3211559) (lf 3211559))) (node (node (lf 1252030385236402182) (lf 123157785346106) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 97926681115941660810297348) (lf 8265042167208377647162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 7969669054559328321544) (lf 7047028777) (lf 7047028777)) (node (lf 3539285) (lf 107764488994884) (lf 3539285) (lf 3539285))) (node (node (lf 11544076450) (lf 8633913981795782049820) (lf 11544076450) (lf 11544076450)) (node (lf 1053962173263995074) (lf 1117009263874310228) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974899) (lf 666609715362562060) (lf 974899) (lf 974899)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 837769590141796363) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 16443113504) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 7231871356900223533078) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 12885426216) (lf 1187975) (lf 1187975)) (node (lf 106115691372719) (lf 119853479051316) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772475619) (lf 134704671424600) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 1071957877390688292) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 8633977051981774651456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245323) (lf 747672309632122888) (lf 131407546245323) (lf 131407546245323)) (node (lf 3440993) (lf 999917876343980120) (lf 3440993) (lf 3440993))) (node (node (lf 1035923583015338118) (lf 1008892085149630492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1103463281693196296) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 828753600296828940) (lf 2056371) (lf 2056371)) (lf 12214919222))) (node (node (node (lf 319495) (lf 1008911876090232843) (lf 319495) (lf 319495)) (node (lf 101717107957911) (lf 954857685714108460) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885013) (lf 134702523777060) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 972859988790263830) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (node (lf 106115691421873) (lf 9150422830154240180278) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 1130522267282505802) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 1044931881714122790) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 136354072559706) (lf 6375596055) (lf 6375596055)) (node (lf 12101532535098123517960) (lf 8634085138372831739968) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315693613) (lf 101164197134344) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 122059750834270) (lf 3457387) (lf 3457387))) (node (node (lf 24741897609229) (lf 1116987273641295912) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 134704134160392) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 972854491232124940) (lf 974951) (lf 974951)) (lf 15436144742))) (node (node (node (lf 109960827576452) (lf 1008926169741606923) (lf 109960827576452) (lf 109960827576452)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070931) (lf 1103489671985922086) (lf 14967070931) (lf 14967070931)) (node (lf 3211543) (lf 12348604448) (lf 3211543) (lf 3211543))) (node (node (lf 1466515) (lf 15704342580) (lf 1466515) (lf 1466515)) (node (lf 5570617411) (lf 1008906378800791606) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755045) (lf 666607513789169672) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 1044926379994955814) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1116978477548240924) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443753096) (lf 9150639012831959007304) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877774) (lf 972852292208869384) (lf 131407344877774) (lf 131407344877774)) (node (lf 3375481) (lf 127557308317766) (lf 3375481) (lf 3375481))) (node (node (lf 1062946280693858444) (lf 1008911876090232872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 747678906701889556) (lf 141303956185305) (lf 141303956185305)) (lf 3489988619))))) (node (node (node (node (node (lf 155653) (lf 119852807553035) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 109957874253864) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 138001058529300) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360888) (lf 114361021661204) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 42334217805837) (lf 123152013983755) (lf 42334217805837) (lf 42334217805837)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338139) (lf 1130534359494672422) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 104458302767136) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 112162400469046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161633475) (lf 1116992771199893558) (lf 14161633475) (lf 14161633475)) (node (lf 7047274537) (lf 666607516339306504) (lf 7047274537) (lf 7047274537)) (node (lf 3195211) (lf 1044949473900167206) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 954848888547082268) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1035940071327170636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317522370664) (lf 8560262102494514708488) (lf 202317522370664) (lf 202317522370664)) (node (lf 3506553) (lf 1071984268622545000) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597575) (lf 100059182432267) (lf 1597575) (lf 1597575)) (node (lf 97318457409680) (lf 1117019159478976552) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 1103489670912180246) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058959936815292) (lf 936859783100186644) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 864795044787617948) (lf 109957874253876) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179345) (lf 134704671359064) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408169) (lf 114361021792292) (lf 3408169) (lf 3408169))) (node (node (lf 12550660253) (lf 109964048269376) (lf 12550660253) (lf 12550660253)) (node (lf 112713432342661) (lf 8265096210403906191418) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638249672) (lf 74771488571400) (lf 15638249672) (lf 15638249672)) (node (lf 3359067) (lf 127555698294888) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 864776897073512476) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 1117012562409193562) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 8559955859918876213260) (lf 2023669) (lf 2023669)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 1116992771199516683) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460461703188) (lf 837764095402262572) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135254830153878) (lf 16442245152) (lf 135254830153878) (lf 135254830153878)) (node (lf 3318163) (lf 882806692101259286) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 15033172008) (lf 1433735) (lf 1433735)) (node (lf 864796144299327662) (lf 1053965465221333044) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1053968771877191842) (lf 1103500668712976446) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3424565) (lf 7969903257133114802212) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305586188) (lf 136353133035596) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 48933166964805) (lf 8043735284817523802176) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126029664987136202) (lf 909801896485928968) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3375461) (lf 114362364133444) (lf 3375461) (lf 3375461))) (node (node (lf 57727112241161) (lf 1116978477548732444) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 137997836435464) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 999876089398771724) (lf 2007157) (lf 2007157)) (lf 12885426187))) (node (node (node (lf 1122313) (lf 954875276826345483) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 9150566939844758159404) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 134704134389796) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 101166075904032) (lf 3260685) (lf 3260685))) (node (node (lf 936845489248239752) (lf 136350985551916) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 141300197695665) (lf 9150449851752004452406) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 138004682899566) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 114361558679590) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 15704342628) (lf 12819095703) (lf 12819095703)) (node (lf 119310502109321) (lf 9150639008433912496192) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307833036972) (lf 1071957875511640072) (lf 130307833036972) (lf 130307833036972)) (node (lf 3408241) (lf 1071984267011932264) (lf 3408241) (lf 3408241))) (node (node (lf 1351139264859291660) (lf 123151745187880) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 123709085556937) (lf 1130531058946473992) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 101165002129428) (lf 16712130743) (lf 16712130743)) (lf 16643981323)))) (node (node (node (node (lf 286731) (lf 136347495235595) (lf 286731) (lf 286731)) (node (lf 7449468967) (lf 981901273039798312) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1130525562193559572) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 114361558532116) (lf 2056411) (lf 2056411))) (node (node (lf 86321394720901) (lf 136347495727115) (lf 86321394720901) (lf 86321394720901)) (node (lf 172627486793770) (lf 1008908577555300404) (lf 172627486793770) (lf 172627486793770)) (node (lf 15101321435) (lf 138002265882666) (lf 15101321435) (lf 15101321435)) (node (lf 3490077) (lf 118753161953312) (lf 3490077) (lf 3490077))) (node (node (lf 116558702747794) (lf 126456051843126) (lf 116558702747794) (lf 116558702747794)) (node (lf 42336097181763) (lf 7822284280641524072506) (lf 42336097181763) (lf 42336097181763)) (node (lf 8121032805) (lf 8559955857719852957704) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 118759067680810) (lf 3457357) (lf 3457357))) (node (node (lf 29139809902627) (lf 8264961085922410414108) (lf 29139809902627) (lf 29139809902627)) (node (lf 129206375243971) (lf 8634058127770183745620) (lf 129206375243971) (lf 129206375243971)) (node (lf 24696946792) (lf 6051198665889813790732) (lf 24696946792) (lf 24696946792)) (lf 3375485))) (node (node (node (lf 873787397950718084) (lf 112155286732811) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1466419) (lf 900814488306352172) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 1130525562327777302) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 210014640652350) (lf 8560262109091584475156) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 647185) (lf 126454307012636) (lf 647185) (lf 647185)) (node (lf 4362592311) (lf 112156897542196) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668568) (lf 104465953628222) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195179) (lf 855785095276511268) (lf 3195179) (lf 3195179))) (node (node (lf 14698373277) (lf 128655746220096) (lf 14698373277) (lf 14698373277)) (node (lf 7822338331541218279556) (lf 8486511182484352008250) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 792723703497785352) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 999906881227702340) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120682653817520134) (lf 918820092602056732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495254455082844172) (lf 1117015860944076896) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007219) (lf 7231799293808627335180) (lf 2007219) (lf 2007219)) (lf 10470088732))) (node (node (node (lf 13221601413) (lf 981886979388424203) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 8043681230626878980140) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 16846028832) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 1695919) (lf 16643981352) (lf 1695919) (lf 1695919)) (node (lf 860289795624386718) (lf 136347495727156) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 107598678058756990325784612) (lf 134703328313412) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 8781695104366632828964) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 126458065109076) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 8634031095177303195712) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 96766150623240) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 13960151110) (lf 3506533) (lf 3506533))) (node (node (lf 1333122667058069512) (lf 864785690750451752) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 972874285931233292) (lf 958517) (lf 958517)) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 1053954470104891403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322663) (lf 1035922479141126188) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 134701986922534) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 114360349671456) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 13422362676) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231151792) (lf 8043735279319965663286) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365787996386) (lf 5460866824533992112136) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293661) (lf 136355146301546) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035209) (lf 8634058121173113978952) (lf 128107132035209) (lf 128107132035209)) (node (lf 909415) (lf 882780298453483528) (lf 909415) (lf 909415)) (node (lf 3506545) (lf 114362363199556) (lf 3506545) (lf 3506545))) (node (node (lf 130304007577765) (lf 100062269456424) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 1130484879725854732) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 1044916484389994516) (lf 2039929) (lf 2039929)) (lf 918820090991050763)))) (node (node (node (node (lf 548899) (lf 864785690750451723) (lf 548899) (lf 548899)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 137998775877654) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 936856484565254164) (lf 2056429) (lf 2056429))) (node (node (lf 95118293049477) (lf 10469310492) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819325107) (lf 918839882200645684) (lf 12819325107) (lf 12819325107)) (node (lf 14967070879) (lf 16443179184) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 112162668904506) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 8486367067296275890234) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 7231799291609604079624) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424597) (lf 127555697705002) (lf 3424597) (lf 3424597))) (node (node (lf 55528894308389) (lf 7822257242551085383708) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300482) (lf 9150593983432754987092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 958515) (lf 828743704692031500) (lf 958515) (lf 958515)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 128649974415371) (lf 4630585349) (lf 4630585349)) (node (lf 3959840803) (lf 94564711301164) (lf 3959840803) (lf 3959840803)) (node (lf 14967054547) (lf 137999715434528) (lf 14967054547) (lf 14967054547)) (node (lf 17249018049) (lf 1044917583901622294) (lf 17249018049) (lf 17249018049))) (node (node (lf 647199) (lf 426024) (lf 647199) (lf 647199)) (node (lf 106115691405495) (lf 116554944118836) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 16443179078) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 972878685588357156) (lf 3375405) (lf 3375405))) (node (node (lf 119859250970780) (lf 123158724870216) (lf 119859250970780) (lf 119859250970780)) (node (lf 954875284611965060) (lf 1116994970223149114) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13355938164705535475754) (lf 792724803009429512) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3342687) (lf 127555160834118) (lf 3342687) (lf 3342687))) (node (node (lf 127005875298467) (lf 954848889621086236) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1117019159478976612) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 738667307521572876) (lf 2023603) (lf 2023603)) (lf 11543085067))) (node (node (node (lf 1105927) (lf 918839882200645643) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578646) (lf 8633995055385167888428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248956297288) (lf 134706147213344) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211529) (lf 8191237156723686408214) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 105564659515436) (lf 2214731789) (lf 2214731789)) (node (lf 175926223028256) (lf 7822257256844736544822) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 134705744511046) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 96768163889190) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 14630551642) (lf 4228128799) (lf 4228128799)) (node (lf 57729259970569) (lf 9150566950839874437184) (lf 57729259970569) (lf 57729259970569)) (node (lf 893005) (lf 1071953477465128968) (lf 893005) (lf 893005)) (node (lf 3359083) (lf 114362766786634) (lf 3359083) (lf 3359083))) (node (node (lf 90067113590792198824411146) (lf 94564711235624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 134699301781512) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 1044936278015803404) (lf 991351) (lf 991351)) (lf 15033491552))) (node (node (node (lf 900799099506311300) (lf 1053958868151468043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076626847213796245654) (lf 837769590141796404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221820584010) (lf 138001058676774) (lf 190221820584010) (lf 190221820584010)) (node (lf 3195157) (lf 118759067680800) (lf 3195157) (lf 3195157))) (node (node (lf 1237139) (lf 15033172020) (lf 1237139) (lf 1237139)) (node (lf 4765294659) (lf 9150539923744552026166) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 630578719320277000) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227973) (lf 909818389160575014) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 1008892084880736284) (lf 1335331) (lf 1335331)) (node (lf 1044949476249731208) (lf 1117002666804543560) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927759) (lf 8560172030501967134728) (lf 7449927759) (lf 7449927759)) (node (lf 3424627) (lf 1044946171204288582) (lf 3424627) (lf 3424627))) (node (node (lf 130303739076749) (lf 1053944574500093992) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 134699570216972) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988130267224) (lf 828752501322055700) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1053928081825431563)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 106114751783085) (lf 1053965465221333032) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974708232082422267924) (lf 138000521674774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105533) (lf 114359141974036) (lf 2105533) (lf 2105533))) (node (node (lf 774704907479523460) (lf 102265050841116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685107357) (lf 1035933474257109044) (lf 12685107357) (lf 12685107357)) (node (lf 193520556818520) (lf 16443113542) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227943) (lf 972867685371428900) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 12483067962) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 112713432342723) (lf 900822186766958650) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500509225) (lf 8191029983444245594120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178841) (lf 12349472838) (lf 3178841) (lf 3178841))) (node (node (lf 11074289796) (lf 9150422815860589019164) (lf 11074289796) (lf 11074289796)) (node (lf 1053962173398212802) (lf 9150639019429028773972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 811091) (lf 7453151215494289850380) (lf 811091) (lf 811091)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 981884780365135883) (lf 4630683653) (lf 4630683653)) (node (lf 12550824099) (lf 7822239236948668891180) (lf 12550824099) (lf 12550824099)) (node (lf 135254830153938) (lf 16845766688) (lf 135254830153938) (lf 135254830153938)) (node (lf 3195139) (lf 747680006213517334) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 13422362664) (lf 1302673) (lf 1302673)) (node (lf 106115691372703) (lf 1053962166686400564) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 134705745166440) (lf 15504007363) (lf 15504007363)) (node (lf 3506477) (lf 936856485638996004) (lf 3506477) (lf 3506477))) (node (node (lf 18143888187405) (lf 116561923440716) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736542807803314182) (lf 918839883811356736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407411962059) (lf 936839991085285384) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490145) (lf 1044953872617767000) (lf 3490145) (lf 3490145))) (node (node (lf 1035927981061849222) (lf 8486511165991677591580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697860) (lf 1130484879457419272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859795) (lf 101164465340428) (lf 1859795) (lf 1859795)) (lf 12483354682))) (node (node (node (lf 581639) (lf 105559827677195) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 8634031084182186917932) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 138001058660388) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 999881586957139990) (lf 3326217) (lf 3326217))) (node (node (lf 14026940557) (lf 119858310889516) (lf 14026940557) (lf 14026940557)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 1130525565817438282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 855785095410728998) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 15033204832) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013061) (lf 9150593972437638709312) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315497005) (lf 114361558433800) (lf 7315497005) (lf 7315497005)) (node (lf 3506539) (lf 127557308973160) (lf 3506539) (lf 3506539))) (node (node (lf 59926403964965) (lf 100059182432296) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978771065200842) (lf 138002669043720) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974903) (lf 1044912086343794700) (lf 974903) (lf 974903)) (lf 15435874315))) (node (node (node (lf 106507) (lf 119853479051275) (lf 106507) (lf 106507)) (node (lf 12886417590) (lf 954863182198259764) (lf 12886417590) (lf 12886417590)) (node (lf 14967070923) (lf 134701315047462) (lf 14967070923) (lf 14967070923)) (node (lf 3227927) (lf 13960151072) (lf 3227927) (lf 3227927))) (node (node (lf 1728659) (lf 16643981364) (lf 1728659) (lf 1728659)) (node (lf 6644359235) (lf 8634085132875273601078) (lf 6644359235) (lf 6644359235)) (node (lf 57731273498697) (lf 6051198663690790535176) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260743) (lf 8560199068592405823526) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 774704901304713244) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 954875277900152908) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 7969903241739952013320) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408249) (lf 1044949476316086346) (lf 3408249) (lf 3408249))) (node (node (lf 1062952877965025420) (lf 105559827677224) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5704933395) (lf 1103473178103300116) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185273) (lf 936839991890591764) (lf 141303956185273) (lf 141303956185273)) (lf 102258474024971))))) (node (node (node (node (node (lf 286725) (lf 123154362794024) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 1035937872303685672) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 134700107087892) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812229816) (lf 855785094202769428) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 80999653353768227677749252) (lf 1053965465221333003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16644571321) (lf 864793387331960884) (lf 16644571321) (lf 16644571321)) (node (lf 6376087631) (lf 16443113514) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 107756837699616) (lf 3391773) (lf 3391773))) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 936830095480487944) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375437) (lf 8781695105466144456742) (lf 3375437) (lf 3375437))) (node (node (lf 15235080355) (lf 981870486713958428) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1053954470105088076) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522370664) (lf 8781695088973470040072) (lf 202317522370664) (lf 202317522370664)) (lf 3539321))) (node (node (node (lf 1335443) (lf 102258474123275) (lf 1335443) (lf 1335443)) (node (lf 864788446912544912) (lf 1117021358502264872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 134700241305622) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986733119) (lf 972891878654148628) (lf 7986733119) (lf 7986733119))) (node (node (lf 139275) (lf 119857237147676) (lf 139275) (lf 139275)) (node (lf 1564735) (lf 1053952271081603124) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 134705745100904) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457321) (lf 972874287541846052) (lf 3457321) (lf 3457321))) (node (node (lf 14698143901) (lf 116561118134336) (lf 14698143901) (lf 14698143901)) (node (lf 117111478853765) (lf 954865382295502906) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 114358336356360) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 1044939578966605886) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199971) (lf 8486367050803601473564) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455082893380) (lf 9150639022727563657306) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056437) (lf 8781316788803793485836) (lf 2056437) (lf 2056437)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 864793387331960843) (lf 13221568645) (lf 13221568645)) (node (lf 11363716796102272647188) (lf 7822284272944942678060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254830104726) (lf 111058526748704) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 101165136658454) (lf 3416479) (lf 3416479))) (node (node (lf 1695879) (lf 819240) (lf 1695879) (lf 1695879)) (node (lf 864796144299327646) (lf 1117015860944044084) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731139018789) (lf 1130525565012131902) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 972891879727890468) (lf 3473717) (lf 3473717))) (node (node (lf 10537312397) (lf 119860995244116) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 8265096213702441074752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498763978) (lf 972852292208640008) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391845) (lf 972885284000301124) (lf 3391845) (lf 3391845))) (node (node (lf 57727112224777) (lf 8634112140179386712092) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 134701986676744) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 101166882062348) (lf 991349) (lf 991349)) (lf 13422878792))) (node (node (node (lf 40134926016521) (lf 981896874993221643) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015642841239) (lf 1008900881242652716) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026697) (lf 1103500666968145956) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 90164651393056) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 12214255668) (lf 1204243) (lf 1204243)) (node (lf 869299194305118384) (lf 8633977046484216512566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805324288167) (lf 1103509466550960216) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 972878685722574886) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 16643981412) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 954873078876897352) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 855758700689211400) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 8191237178713918963774) (lf 3441009) (lf 3441009))) (node (node (lf 11068532857727317475340) (lf 6711312424) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724066449) (lf 1103512759717183496) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023655) (lf 81368558338068) (lf 2023655) (lf 2023655)) (lf 774704900767711243)))) (node (node (node (node (lf 548875) (lf 94561490010123) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 1008922871206674472) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1103509461987557396) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 1044936278552674324) (lf 2056379) (lf 2056379))) (node (node (lf 95118293082253) (lf 1117019160485757030) (lf 95118293082253) (lf 95118293082253)) (node (lf 172627285393450) (lf 102261292744756) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101321423) (lf 16846028842) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 127550328717344) (lf 3522845) (lf 3522845))) (node (node (lf 116558232961156) (lf 128655075131446) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 8043645209526441345082) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258185) (lf 675614713043927048) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 127555160834090) (lf 3490125) (lf 3490125))) (node (node (lf 29140078338083) (lf 819740900799725596) (lf 29140078338083) (lf 29140078338083)) (node (lf 129207314784459) (lf 9150566961834990714964) (lf 129207314784459) (lf 129207314784459)) (node (lf 974965) (lf 6124985642184786214924) (lf 974965) (lf 974965)) (lf 3391869))) (node (node (node (lf 872488965) (lf 116553870114827) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 954857684640104492) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 1103509462121775126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640521278) (lf 101165136347158) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 90119) (lf 128653330300956) (lf 90119) (lf 90119)) (node (lf 4228341815) (lf 1117004865827602484) (lf 4228341815) (lf 4228341815)) (node (lf 140752589668560) (lf 134702926594110) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 882806693040783396) (lf 3244331) (lf 3244331))) (node (node (lf 14698373267) (lf 136352327729216) (lf 14698373267) (lf 14698373267)) (node (lf 918844288368394372) (lf 9150593969139103825978) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61030211084331) (lf 828752500516749320) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539291) (lf 13960085574) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 8634112177562782056544) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 8559964867118130970636) (lf 2056439) (lf 2056439)) (lf 10469212171))) (node (node (node (lf 11074183301) (lf 102261292744715) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 8633977040986658373676) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 134704670638112) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 855766397270605846) (lf 3547567) (lf 3547567))) (node (node (lf 927837191354318982) (lf 11543150636) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1581121) (lf 1117019159478976564) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 1103500669115629636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 101166210170918) (lf 3408183) (lf 3408183))) (node (node (lf 103364630315148) (lf 128657088397396) (lf 103364630315148) (lf 103364630315148)) (node (lf 57729259986953) (lf 9150539929242110165056) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 114361021562888) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 118759604551750) (lf 3539301) (lf 3539301))) (node (node (lf 25841543503907) (lf 954857684640038952) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731143) (lf 1130507969201946632) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 1044931879969292300) (lf 2040053) (lf 2040053)) (lf 14227767307))) (node (node (node (lf 9740205152082650513412) (lf 1117004865827602443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7010591510958326464662) (lf 1053936877919043628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 138000521805862) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 4697964576) (lf 3260687) (lf 3260687))) (node (node (lf 1220755) (lf 13690830900) (lf 1220755) (lf 1220755)) (node (lf 1153027620231119024) (lf 8265096208204882935862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1071984270166999206) (lf 5534653800828964536328) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3547567) (lf 882796791127900198) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 774704900767809564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107668906121) (lf 9150566955237920948296) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927759) (lf 7453367386077380771848) (lf 7449927759) (lf 7449927759)) (node (lf 3539313) (lf 1044942872669372484) (lf 3539313) (lf 3539313))) (node (node (lf 103915728511117) (lf 864793387331960872) (lf 103915728511117) (lf 103915728511117)) (node (lf 8265082710607389065360) (lf 134699569987596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466164312) (lf 1071938082556870676) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 981870486713761803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226791) (lf 1053962166686400552) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 7969876226739257507860) (lf 2056381) (lf 2056381))) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004373065261234) (lf 954868679756480564) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926708908190) (lf 16845832368) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 936839992964333604) (lf 3277089) (lf 3277089))) (node (node (lf 10256632915856606773254) (lf 116560715481146) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 9150449853951027707962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032777) (lf 675614715594063880) (lf 8121032777) (lf 8121032777)) (node (lf 3473749) (lf 13959217194) (lf 3473749) (lf 3473749))) (node (node (lf 55528894341157) (lf 8264979100320919928860) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053955576194228418) (lf 1035944469373681748) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 136348502523956) (lf 1409392645) (lf 1409392645)) (node (lf 12550856883) (lf 1053936877918650412) (lf 12550856883) (lf 12550856883)) (node (lf 14564352151) (lf 134701314785312) (lf 14564352151) (lf 14564352151)) (node (lf 17248821441) (lf 7231862349700968775702) (lf 17248821441) (lf 17248821441))) (node (node (lf 647215) (lf 12214255656) (lf 647215) (lf 647215)) (node (lf 106115691405487) (lf 1053958868151468084) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 16443375800) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 999900283352629284) (lf 3391789) (lf 3391789))) (node (node (lf 119859250954386) (lf 13422592072) (lf 119859250954386) (lf 119859250954386)) (node (lf 56630151028807) (lf 900825485301841984) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355938164705535279146) (lf 828753600028393480) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3375457) (lf 118761215885400) (lf 3375457) (lf 3375457))) (node (node (lf 127005875364007) (lf 9150539909450900865052) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 1117021358502264932) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 7231862344203410636812) (lf 2056419) (lf 2056419)) (lf 425991))) (node (node (node (lf 73735) (lf 954868679756480523) (lf 73735) (lf 73735)) (node (lf 105015777091763) (lf 9150503889449974857772) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 138004682096672) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 8560172038198548529174) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (node (lf 21475368992) (lf 8264979114614571089974) (lf 21475368992) (lf 21475368992)) (node (lf 61029942616103) (lf 138004682096710) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 114361021808678) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 126458467762266) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 1008911876358930496) (lf 57730333745161) (lf 57730333745161)) (node (lf 892973) (lf 855785093397463048) (lf 892973) (lf 892973)) (node (lf 3391851) (lf 972888582535184458) (lf 3391851) (lf 3391851))) (node (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 137997836664840) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 882782497476739084) (lf 8121147495) (lf 8121147495)) (lf 15033171979))) (node (node (node (lf 109960357789828) (lf 1117009264881107028) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 864791188308672564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 190221619183690) (lf 1103486373450989606) (lf 190221619183690) (lf 190221619183690)) (node (lf 3227925) (lf 104465953177632) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 819252) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 8634058111277509328950) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 936825697433911304) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 114360349933606) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 85768618180636) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874296242312) (lf 8634112164368642523208) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131407411994831) (lf 8781532959386884407304) (lf 131407411994831) (lf 131407411994831)) (node (lf 3539315) (lf 1071967769371164742) (lf 3539315) (lf 3539315))) (node (node (lf 846773498580074636) (lf 954868679756480552) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229187940496) (lf 1130525561656688652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775456441) (lf 936838892378947604) (lf 136905775456441) (lf 136905775456441)) (lf 1116978477548142603)))) (node (node (node (node (lf 1597573) (lf 94564711235595) (lf 1597573) (lf 1597573)) (node (lf 106114751766673) (lf 126450683117608) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 134702523662358) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 972858889278636052) (lf 2007277) (lf 2007277))) (node (node (lf 918820095555379332) (lf 105563585773596) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953559213) (lf 1053947873035026484) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315872) (lf 16845766726) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 101166882258980) (lf 3260711) (lf 3260711))) (node (node (lf 12282159251) (lf 126456320278586) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853827) (lf 8265060181606887161914) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835915977) (lf 8559964864919107715080) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227993) (lf 13960151216) (lf 3227993) (lf 3227993))) (node (node (lf 94569074278532) (lf 7822284264148849655836) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1008926170010091610) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 936830095748923404) (lf 811059) (lf 811059)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1008906378532012043) (lf 4630814725) (lf 4630814725)) (node (lf 12550824083) (lf 819749696892747820) (lf 12550824083) (lf 12550824083)) (node (lf 122060287918230) (lf 16443179040) (lf 122060287918230) (lf 122060287918230)) (node (lf 3227907) (lf 882802294054748182) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 13690830888) (lf 1433745) (lf 1433745)) (node (lf 105015911309487) (lf 1117012562409111604) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 138004682702958) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 114360215715876) (lf 3522861) (lf 3522861))) (node (node (lf 156132798865428) (lf 13691027532) (lf 156132798865428) (lf 156132798865428)) (node (lf 12027736546106405347334) (lf 8486421113790339317824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9224444023324234498250) (lf 7969741112153366380552) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3514795) (lf 1071984266475061352) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652230) (lf 8634085118581622439964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062963875027697804) (lf 1103464381204840456) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 909804095509184524) (lf 1859763) (lf 1859763)) (lf 12482723851))) (node (node (node (lf 1122439) (lf 1053947873035026443) (lf 1122439) (lf 1122439)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 1130511269615927332) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 972891878788366358) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (node (lf 141300197744825) (lf 7822284278442500816950) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777123) (lf 1130534361910591562) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522875) (lf 882806693175001126) (lf 3522875) (lf 3522875))) (node (node (lf 1302679) (lf 128657893703776) (lf 1302679) (lf 1302679)) (node (lf 128107132035269) (lf 1035933474257403968) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 972878683709308936) (lf 15906726093) (lf 15906726093)) (node (lf 3539307) (lf 130855843856494) (lf 3539307) (lf 3539307))) (node (node (lf 1351104630041640972) (lf 105557411659816) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912858317001) (lf 1103500665089097736) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 7231799298206673846292) (lf 7986798647) (lf 7986798647)) (lf 15704580202))) (node (node (node (lf 352267) (lf 1053962166686400523) (lf 352267) (lf 352267)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 14698569931) (lf 114360350318630) (lf 14698569931) (lf 14698569931)) (node (lf 3277079) (lf 118759604551712) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 102266795671606) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 6124985639985762959368) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293511) (lf 8781559997477323096102) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 774704904525938716) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 9150539935839179931724) (lf 50033081294923) (lf 50033081294923)) (node (lf 1076488969238724782) (lf 972891877848842248) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3424633) (lf 8781695125257353756746) (lf 3424633) (lf 3424633))) (node (node (lf 1062952877763625100) (lf 1035933474257109032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1745107) (lf 134700106858516) (lf 1745107) (lf 1745107)) (node (lf 141303956054201) (lf 114359141744660) (lf 141303956054201) (lf 141303956054201)) (lf 105557411561483))))) (node (node (node (node (node (lf 548869) (lf 123151745089547) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1117002666804314152) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 909808496441638932) (lf 1728707) (lf 1728707)) (node (lf 9187586568371679461560) (lf 882806691967041556) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 81000833945388945089052676) (lf 1117015861950873696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1531963) (lf 918836583665713204) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 16845766698) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 1044942872669356064) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670533) (lf 119858981978166) (lf 117108525670533) (lf 117108525670533)) (node (lf 1017928978064244931) (lf 7379562422871689527354) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500754985) (lf 7969660047360073564168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391821) (lf 12349472810) (lf 3391821) (lf 3391821))) (node (node (lf 1017911383462019235) (lf 85768618278940) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 129206509478091) (lf 1117004865827799116) (lf 129206509478091) (lf 129206509478091)) (node (lf 24696963180) (lf 5534689831825006821388) (lf 24696963180) (lf 24696963180)) (lf 3187075))) (node (node (node (lf 1597587) (lf 105557411659787) (lf 1597587) (lf 1597587)) (node (lf 105564995960976) (lf 819749693805723692) (lf 105564995960976) (lf 105564995960976)) (node (lf 119311307415701) (lf 909809595953266710) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449862207) (lf 1044949472692207636) (lf 7449862207) (lf 7449862207))) (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (node (lf 35738356244535) (lf 1117002666804314164) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441489) (lf 134706147754094) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522857) (lf 1044931881579905060) (lf 3522857) (lf 3522857))) (node (node (lf 12550643859) (lf 119859653066816) (lf 12550643859) (lf 12550643859)) (node (lf 117111747289221) (lf 9150539925943575281722) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093896) (lf 972852292208558088) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440987) (lf 107763951255620) (lf 3440987) (lf 3440987))) (node (node (lf 88858040197222780681601030) (lf 9150449837458353291292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495254455082893324) (lf 1035951066443448416) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007267) (lf 675616912738271244) (lf 2007267) (lf 2007267)) (lf 1105931))) (node (node (node (lf 10000375941) (lf 918836583665713163) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461588500) (lf 864785693166534700) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777753) (lf 138002265882656) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 114361558548502) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 15435874344) (lf 1433759) (lf 1433759)) (node (lf 864796144299262110) (lf 126450683117620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280644) (lf 1103509464806129726) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 1044949473765949476) (lf 3506485) (lf 3506485))) (node (node (lf 12684861589) (lf 123159530176596) (lf 12684861589) (lf 12684861589)) (node (lf 40136939708425) (lf 954868680830386240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 101166882029576) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 1044942878038360132) (lf 3424613) (lf 3424613))) (node (node (lf 1333122667058085924) (lf 9150620974244193681436) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6375989323) (lf 138000521560072) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 882802293383659532) (lf 958565) (lf 958565)) (lf 13691314252))) (node (node (node (lf 9740061023700435124228) (lf 1008918473160097803) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617327796375) (lf 8634085127377715462188) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 1103509463061299236) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 101166210138144) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 12482723892) (lf 1543675923) (lf 1543675923)) (node (lf 9445602264933595545776) (lf 918834386253217846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 999900283486847014) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 128658296356966) (lf 14966841503) (lf 14966841503)) (node (lf 128107668971721) (lf 8634031099575349706824) (lf 128107668971721) (lf 128107668971721)) (node (lf 909419) (lf 936853185225015304) (lf 909419) (lf 909419)) (node (lf 3457393) (lf 114361960546366) (lf 3457393) (lf 3457393))) (node (node (lf 1351139264859242508) (lf 126450682724392) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 123709085556881) (lf 1130534357481406472) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 114359141662740) (lf 16577781943) (lf 16577781943)) (lf 837755296490422283)))) (node (node (node (node (lf 286739) (lf 819749693805658123) (lf 286739) (lf 286739)) (node (lf 11879702695) (lf 116554944118824) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1130531059751780372) (lf 1744981) (lf 1744981)) (node (lf 25502318700) (lf 936853186030321684) (lf 25502318700) (lf 25502318700))) (node (node (lf 112710479126669) (lf 1117021359509012586) (lf 112710479126669) (lf 112710479126669)) (node (lf 1414164371814629418) (lf 1116994970222805044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321375) (lf 138003608223786) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 127557308317728) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 105565599039546) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505183301) (lf 8265006138411358617658) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258153) (lf 792716006916276232) (lf 7047258153) (lf 7047258153)) (node (lf 3375445) (lf 111063023042602) (lf 3375445) (lf 3375445))) (node (node (lf 29140078370853) (lf 9150404801462079504412) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314800843) (lf 1008922871475208276) (lf 129207314800843) (lf 129207314800843)) (node (lf 958563) (lf 666609713483513868) (lf 958563) (lf 958563)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 981879282806980652) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 1103512760656707606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210014103650366) (lf 882787994900365334) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 253963) (lf 136349911810076) (lf 253963) (lf 253963)) (node (lf 4228341807) (lf 981901273039798324) (lf 4228341807) (lf 4228341807)) (node (lf 140752589619408) (lf 138001461477438) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260715) (lf 101166076182564) (lf 3260715) (lf 3260715))) (node (node (lf 102265185861778) (lf 112163608428616) (lf 102265185861778) (lf 102265185861778)) (node (lf 954873085387358340) (lf 1035930175722520634) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 936838891573641224) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162463) (lf 118759067680838) (lf 3162463) (lf 3162463))) (node (node (lf 100617059360931) (lf 8043735265026314502172) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306155323595) (lf 9150639026026098540640) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 76968632778764) (lf 2023651) (lf 2023651)) (lf 1105960))) (node (node (node (lf 13221666949) (lf 1053944574500093963) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 9150485875051465343020) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 138003608223776) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 936856484699471894) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (node (lf 21475369022) (lf 1117021358502264884) (lf 21475369022) (lf 21475369022)) (node (lf 107598678076773038304034852) (lf 1103509465208782916) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424567) (lf 909818389160345638) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 136353669906516) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 981890278594658368) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 972874285662797832) (lf 7315742765) (lf 7315742765)) (node (lf 3424615) (lf 127555697705030) (lf 3424615) (lf 3424615))) (node (node (lf 58827026571307) (lf 981879282806915112) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 1103489669972656136) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 855785093665898508) (lf 2007253) (lf 2007253)) (lf 14630838362))) (node (node (node (lf 79174032212100) (lf 1008922873824018516) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 1116987273641754668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 101166210785318) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 12349472800) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 14227767348) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620096901296) (lf 954863183272247350) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108013067185963174) (lf 828739306377019400) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3178821) (lf 936856485773213734) (lf 3178821) (lf 3178821))) (node (node (lf 10625756950164884652048) (lf 85765396955164) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1044953874766045380) (lf 1008916274405441608) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7449960551) (lf 936856483759947784) (lf 7449960551) (lf 7449960551)) (node (lf 3359091) (lf 972891881875374148) (lf 3359091) (lf 3359091))) (node (node (lf 130304007577741) (lf 954865381221548072) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 137998104870924) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 6125057704176870785044) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008892084880637963)))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 1117012562409111592) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 1130494776001740822) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105589) (lf 8191237155624174780436) (lf 2105589) (lf 2105589))) (node (node (lf 112711552835717) (lf 10469408796) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559227) (lf 1008911876090232884) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 138001461411902) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 8781397866791225835556) (lf 3162407) (lf 3162407))) (node (node (lf 1252017190627065862) (lf 119859250413626) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97926681079912863791333380) (lf 8043681238323460374586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032745) (lf 936831194992132104) (lf 8121032745) (lf 8121032745)) (node (lf 3490133) (lf 104465954111550) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 837755299309240348) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173398221003) (lf 1053958868151599188) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 136347495333899) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 1116987273641361452) (lf 12282388643) (lf 12282388643)) (node (lf 14967054487) (lf 16844668960) (lf 14967054487) (lf 14967054487)) (node (lf 141303889002688) (lf 828753600967917590) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 81605370723245044590002182) (lf 12482723880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115691405471) (lf 1117009263874179124) (lf 106115691405471) (lf 106115691405471)) (node (lf 106993846205060452603936802) (lf 16846028984) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3440941) (lf 1044936279626416164) (lf 3440941) (lf 3440941))) (node (node (lf 119859250970770) (lf 128656283091016) (lf 119859250970770) (lf 119859250970770)) (node (lf 12027628456416746422278) (lf 8486403099391829803072) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13355929156955920744490) (lf 7231871349203642138632) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3408225) (lf 127557308907624) (lf 3408225) (lf 3408225))) (node (node (lf 819750800901554310) (lf 9150566931048665137180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 9150639029324633423974) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 7969732107153134878732) (lf 2056403) (lf 2056403)) (lf 1105972))) (node (node (node (lf 188423) (lf 981890277923356683) (lf 188423) (lf 188423)) (node (lf 101717107957927) (lf 8043735273822407524396) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 134701986906148) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 114359276191766) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 112161729380396) (lf 9731940489) (lf 9731940489)) (node (lf 106115691421881) (lf 837769592960401462) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 138002669584458) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 972874287676063782) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 128657491050586) (lf 4228112407) (lf 4228112407)) (node (lf 12101532535098123534404) (lf 8486511185782886891584) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693645) (lf 882806691161735176) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 118761215950936) (lf 3441003) (lf 3441003))) (node (node (lf 1417261) (lf 1053936877918584872) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1130514566271811592) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 114358605103116) (lf 8121147447) (lf 8121147447)) (lf 1106020))) (node (node (node (lf 109960827576454) (lf 1117009263874179083) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653868811560468630) (lf 900819985864507444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1130507971215212582) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 107764488110112) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 15435874356) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 7969624018563054534664) (lf 7047274597) (lf 7047274597)) (node (lf 3211591) (lf 972868784883286054) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 1053928081825529884) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766045320) (lf 9150620998433449492552) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 131407411994799) (lf 114358336667656) (lf 131407411994799) (lf 131407411994799)) (node (lf 3252619) (lf 118761215164486) (lf 3252619) (lf 3252619))) (node (node (lf 1062952877965025444) (lf 981890277923356712) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1728595) (lf 137998641659924) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 828753600833699860) (lf 136905775325369) (lf 136905775325369)) (lf 94560953106443)))) (node (node (node (node (lf 1204359) (lf 1053936877918584843) (lf 1204359) (lf 1204359)) (node (lf 864788446912544912) (lf 136347495727144) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486509076) (lf 1103486372377247766) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007229) (lf 999880487445512212) (lf 2007229) (lf 2007229))) (node (node (lf 918828891648401540) (lf 109961632350236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953559197) (lf 1116998268757737524) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818464) (lf 138002266718282) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309863) (lf 882802294994272292) (lf 3309863) (lf 3309863))) (node (node (lf 12282224791) (lf 128655343566906) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289283) (lf 918836585276473402) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093896) (lf 101164196823048) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277145) (lf 118759605272664) (lf 3277145) (lf 3277145))) (node (node (lf 11544076420) (lf 8043645193033766928412) (lf 11544076420) (lf 11544076420)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 100062269456395) (lf 9463472261) (lf 9463472261)) (node (lf 837769598262853778) (lf 8633895976193365557292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568621060246) (lf 134702925594656) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3252619) (lf 972874286602321942) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 14227767336) (lf 1695889) (lf 1695889)) (node (lf 105015911309471) (lf 123152013983796) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 1130514569895690302) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 972867685371658276) (lf 3375413) (lf 3375413))) (node (node (lf 156132798865420) (lf 126457528238156) (lf 156132798865420) (lf 156132798865420)) (node (lf 12027736546106338197510) (lf 8633995066380284166208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764565946594) (lf 8781397851398063046664) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3539297) (lf 114361961480254) (lf 3539297) (lf 3539297))) (node (node (lf 22542605918217) (lf 9150593952646429409308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 1130485978969063432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 114358604873740) (lf 1728691) (lf 1728691)) (lf 12885426183))) (node (node (node (lf 1237127) (lf 954873081225707592) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 981879283478380588) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 134701180829732) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 1044949472826425366) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 11543543852) (lf 14026940553) (lf 14026940553)) (node (lf 141300197744817) (lf 8265006136212335362102) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 138003609157726) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309887) (lf 101166210400294) (lf 3309887) (lf 3309887))) (node (node (lf 1564831) (lf 136354475212896) (lf 1564831) (lf 1564831)) (node (lf 114912455598217) (lf 1053947873035321408) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 999900281473581064) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 1044953873154637912) (lf 3285391) (lf 3285391))) (node (node (lf 1351139264859291684) (lf 116553870114856) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 123709085573325) (lf 1130525561388253192) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 675621312663830548) (lf 16712130791) (lf 16712130791)) (lf 15704342539))) (node (node (node (lf 614411) (lf 1117012562409111563) (lf 614411) (lf 614411)) (node (lf 136352328261814) (lf 1008906378532012084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331868874) (lf 1103500667102363686) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 122058139484192) (lf 3293463) (lf 3293463))) (node (node (lf 46732801187861) (lf 105565330604086) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 1035927976699265078) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 828743704423596040) (lf 8121032807) (lf 8121032807)) (node (lf 3342663) (lf 972891879862108198) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 837755296490618908) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1008918473428697164) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344681134) (lf 1044949471886901256) (lf 131407344681134) (lf 131407344681134)) (node (lf 3449251) (lf 999917878491463768) (lf 3449251) (lf 3449251))) (node (node (lf 8707709976289488437388) (lf 1053947873035026472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 138000521658388) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 101166882127892) (lf 136904835801273) (lf 136904835801273)) (lf 112155286634507))))))
set_option maxRecDepth 524288 in
private def p29452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac43988664a1a3083c11350cf8ebe1abc0ea508381b207a484150cda15e1b9a865c91f055224aa864c94d01fe22b2863c1e90445431610781b6a18717bc860c60f0ef61e3c3c650bf8d8a1a963b486a4a17b006401f90b7829a04d2129d0b704a61824156890ca17702ec0609070a1431854308860905d612b410990a08c97192c38b5025841e4092129c253216f1824306891e84a71824129890ca16b174c2f750b1804a00640cd47258c16183409b81330c2a009400c80ed032e07a40a646cd8f3a19163c7872484a7176c11890a90c12191436685cb05121b4c36b86dd0f361dfc37686bf0d9e1e9412082530326044c5da90030902182c2d686090b6e2e8424190b117511b363228609159e42d485b86cca16b08c42ed8253022642d480190b70f3942d63058609157616b42db8481090642c456146458bb642a42e28645216a17bc85cc77b216f1e3c36a90a2a16b18242898ac88c8b17141188644a167120430585ad0c1216dc4ab848312ba42c622e843ea15f1dfc3be466f8cde02da610c19f18411c463c78710a15b172c855c22f048542a630488c8a14f037483850a5845e09020cfc15d033d428e11882ad051142861e9857e8f331e6c3cc900ea03f02ec80f509f86fe335a84ec3d90afd426e1e980cca1330f6424a506781ae419a84bc2190c1215fa84ac0ed209540d602f81632069424e62381511851416e0a78c3702a2067c60c457380b219b434e80b70ae606b2355c1d5016e416c35546a98f0e1aa2510c56714411a6e3bb869aa1231a4c32ac7770ca9423e02b8116a11b015c08d508b8f361b4a32fc7890cbd3e862d0860f1f421dba844c64f0c59421e2e2864f201d42167c68742a107012404d507780fa01640bc907703aa1a6634c90818f121aaa83fc05920ed41d633387870cb9419e01f809a8d2f0f3c83a464387920f3466846398d2e1a7c31c86430ca21bf4833507d8cd602da31fc0b70cce19ac31c863f0ca21be4833d06700d541ee3bb86f8a0f31a7c39886fca0ef05e40d450758c161824821507385ee0cfa001c06700060452838c04100dd41be1e780cca0db057c1655069a0d202da835c7770cf541a633d87770cd5046e05b866b0c7e19ec08d5067800e0ce264ac7870ced318664a821500c231840db506580c201ba817c0b7205e1942831c21500c2096c0db4c95804a412a630c25b1929317662e8bc1068e318281fd03f0d2d418610a8272a0bf05f40cd505d8f0e1a5a37ac7870de9416e3c48668a0b31a3c0b7501f8c2a1844306901ea0af183416380cd059a0f0c0b680b7205e1a3a82ac60d0c1604ca829c6150c221834161905185960844177502b8b7216b402f806104e640aa827c0b70cd618fc33d8116a09b035c037504b82be405a824c0eb0241411e33e875f0d39411608a80670cee40fe3c38650a07b1a44339c7890ce532f665e903f0c1a40f2821c3b1072d4106321869ea07f16dc2d6816702c6111281ec2c7042232a281dc03f00dd40e631785310f3a40de3c78754997b32f416d8ca8a06b0974090419f8c1a182c81841998332006c0cf503386c601d2818c0f3026d40be3c38666a05b0f2c66a502b8c1a030406182caa05302ec05e82caa04f018410a902582fa06da03ac05d00e9408e213810ca043018410a817d03711d9e2c286498c921d9a80fc0bd01ba0bbc163501d8ba618ac80dcf8f0bd901c602280708c9f1e64327878b8f16183a80cc0dd0445405e306860b026d3e4e2e98f92858b16dc2d6844085870b1406382c28e73113c28a87388da3173c19084288c9b1934368464585121b4c36a864f0c8a1afc3bc86cd048217bc0e08250a003400436950158b9e11643025013830606142e050118b9a119428e86008c97192c3c1500f8ba618b2806c77b20171e3c36046c38c1e127c361878ca013178c2e6863304f21812803c6e905a140167e3802aa007176c31646cb8f361b2a361c78f0e6d191e36182d10c8e1b9a800c79b0d7d3ffe1218fc98c1e3f243614ffd8b8a17c23b9c7730b411c4e3bf87129ff717fc2574ff98e561cf436d4ff78e1e1c8e3cd87229feb191c36782528d0f1a1c7f9c77f0d853fc6012802709853fbe14f86229fdb15741c683ba9fd718a47f4c5831fcf1e643cd87608e7317b41fac49b0efa1dfc39c43eb87d602fc1fa4fe580ba03740374fe381d604227f0cd7d1afe0d246bb4fdf821200940cd4fdd8c6214a27edc0bb017e12527ecc5e10c0d3f5e14e86229fab1bec7e9c75f0cf93f46062802a9f9f15447e6c5c7099e3f2e30787471f931dfc3c84fc782fe06042e04fc587aa0e6a7e1c5e10c013f062ff84689f7f0f640664fbd8bbe181a7ddc05d00dd1cbe3c3872e9f73292414c8b149f6f0f441f94fb580ba03740394fb384261602221c4430b6210f27d8c4a50c453ebe1e883f3017612527d6c2fd1f5901c602e80df06be01c27d6c3ad1f570f3c1c94fa98c1e0b3c3c6878f0dc93e9e2b085b70b523e9615086229f47183c3918fa18f361e2a7cfc5c50bde13247cec77b0e8b1e3c3a241df83be3e6e30786b90ed21e4a7ccc5b70b523e5e2b0862288ef121423b83c90c513e561bf847487c30f841f480cc9f2717bc7c8c62b1f1f1de47c6c79b0f313e2e07d81309f1317142eb85f088071004201802a9f0f15542c54f858aaa077a2f6c5c50bd9) (ReplayFast.packedGroup 6 0x15a608b85b90b5a15a40cf85710d5e2fdc16d82728ad3045c619860b0b7216b4306856904020b1c16582cd0492067c82a813704e604e407282db18da30da2b4c669022e03a43358569197919ae33483c3212e045a334c0e90cfa045c33382190cd1199e305860d186604dc07290550272067c08b8055058e0b2c1668249186e01f405b86670cd61e1c3bb868f0cf605b408a8c128cfb045c321cc330b7216b43068211058e0b2c16d819f04e50f2602a866b0eee19ec6628114822f0f2464b81170c12182c61985ad0c1a16dc0cf8137004e0e6c1ea8444822f045c1e480e9033e15c48718c410c161834619813701ca067c32180e900aa19f403f80b70cd61ddc33d8cdd21c230c233ec055191630a403e904e8cd3327c643852f1951045e08b83c91939045e86e906d033e19a41e48571022e327a334c15702a6304a2b8c0d51875045e17b83c500fe418c305860d186604dc072819f00aa02dc334866b0f121ddc31d867b190e15c408b8c168ae3182c3068c33026e03b4072805502f200540178bfe879303a4619860b0c12183486f83c9199204dc01385710a5e32fc1cd83cf198115c664483c99866335c1e4820f21b50f2666b8c330c16182430683c90736009c09b43c98ae2437c62e80e919aa33440cf8c8b1832055c305860d186604dc072819f01d2015403f83c90a5e31a460c824d022a19f43af866d219e02da2b8ccd71866182c30490e519ae182c619869f092a437c07485b90b5a16dc0cf82770882128c22d8c4b0ae224046468cd89203183448082ad122115c6619819f01d201546188c91190631541268570a1cb0e6c0139016a1b71854305860d21b5338e03e908c986f306460d8c3699af1a7c07483d119c60f5466b8c8d8a5e3232871c157186230a4870c52f1831437e30482130afe43762d685b707b2067c22250dba0aa04dc00f80ed21b60332625c0d51895436e06c814ca1b31bd432850d787a61df2867c0d5186d432e1ce83eea15331748548cbc98db080c6364cd18a5e334285bc6f70e071e2438150b581b2033237cc0b70cce19ac3c387770ca21be40348007066d42ce06c90a0a04b084481250ab8c1618241cd50a9841631b2850c061041e0332836c60920d933661a58cd90946335a83ac0bf0196088a3aac7550f1e1e743144ce387a20f64671506d842e15fa001c24d0005418e1048c6c8efb18243be50259896182c30483cf01c240941cd4cc9997a3322822c02d0111311e06a8c46a05b02fc113502b8caa1ab2812c0230199339e10c857e8ce319c405b4cdf884e11a266ec055022d336e05d80c7044531061028c408cb3120432c4cc5849206da31fc0550c7d190e3218cd5078a337263bc667016d317662e820b041a31da62ecc83041233223b8c78f0ee2168262dc055037e00c40334c41841a3242619c1610d3f067c32cc5ad0b6e1112001c05500061cc434f81a7001e0014822400380aa196433f80029843015408c4c0b8176031c113467783ae087a2b8c15120aa1854305860d026e03b40a680d901ca04e4101817900fa045433b867d0f0e1d7c347866d0d3a05bc05b81ad092e182c3068137003e0f0c2b880cd092a084c8168ce697ef1834108906c8d631cc435846f38eee1bca5fac0eb20691bfe37086fe92830b6c113477d842615fa3bad075016d1d0633480b68e4b433416a46d582fa418a369c6550cc11abe30686ae8d83018481246af82be17c610882c683a701f40e944b7838e1a943c0437d8b8a42d20edc6150c16183400c804d009242da0c5c2a9059d03a60c5816102be053c06482530be21b4c13c82cd033e182c304895711f225ac0ed80e9184230ac241862712ba428461840e981aa18242e9860d123e08bc2e590a90c160df40728011001e03a40738135215604e4364816d0dda1a4c3c287750eee42d42d087410a26141c25b437d81aa182c30489570fbe183448f805504a609242d285b7022a19dc33e87870ebe1a3c3368c1b02e204e42418135198a009c07682af0736302c05b8cdb027643241be8bf5085e25041db8cde83b7182c30489571882313c241862712ba428462a418b84a617c43698279059a015412490a90c1618243068133202e04e407280ed123e1f7c47c896b045e1df460d8bf70d82045433e81db0ebe02a43578c3b0e4a30cc0c5818f03aa30da360c15902ae403c144879d0a371e3c36a41db805e08bc2e580550cee19f43c3875f0ca21abc034851b216a1dec3c7878d0d821b54307824105120a340ed818b055e075260dc05501aa05440b68115182b41ac349477d8be21b4c30488f90fbe183448f819f1826035460d819f1826182c306813302720b3485482db0e4a308460a8153055e062c0c7816d1832433c34a46d38be2067c12986150c1616e42d686110c1a0bbc138909502be04cc392814d01b216e42d6819f04a609c4815821104e642a482580250372009c00c860b0c1a057c09985a5054a018c3088609123e23e411782890da61e6c3bc877d12d6180c28e893712c6088c0c98099065a31723bec5cb216a071462d45f18c12432c49582cf0c1618244ab860d123e067c30886e50dce1bac3c7877f0dda1b543be87a50512164c2cc862d090242cc241896b12ba17c422384aaa1ab01340cd505f809a417a853c05d214d431e06c90c6a197182430690caa1a7)) (q (ReplayFast.packedGroup 6 0x88a82cc03100d51cc62608730a0af130c2e0505584220b6c81d504d87a20da41f9504987fa10a2623c1ef188d41160ba8c5b034f40fc0d34cbf997e06aa81dc0e1044d40960128108a02b0b8431150118da6021a7f2c16502413f862ae85429fbf325482c4fd98426087a7e1c21304453efe06583ec856f0adc0664fbd8422059c2b44cc182ce33027d0c5810afe12e42a14cdd88ae0ff43684cd985e60cda3bfc05d0efd335e2af81fc9797058c02f8bca99ab05bc0438cd18cbe1a42664c2ff065d33161ec8c54998308647df4cbfa0f20cf265ec6750cc132a625c84ee993f42440b74c9d86ca01d264bc427065d3246014819a991b09048058c898dca0b3a643cfc7033507ce2ff852883e307cc0f8862285bb0b741424c8385ba188a63bd08b0f1530de61b865098db00a41964c15893205bc60a908e98d31bb482c4c6189460fca62ec4150205315610c8580989f00840cb4c4b81760b2a623c3b9013d07e62af81f683eb07e431081f49883154439e4c3b8aba188a61bcc950eed30ce06d83b7013d30c635881d49857157c0fd4c29810a434c0ea4c178cc2304e835908e97ff183c37582d085ff0c0417f85c08f37086416446cb84a21b2c35f47978c9e18a23cac0411f751e4e39d849a8d3b1a747e9811484eb17a413b426d84da16cc13a408980f602222b9c20b0ae518e602d86388f1f0f1c839478d8b9a3f623c4c4f51fc11e1e0268fde879305441e4477f81ba40ea3bbc15119b91dce03d90448ed3080c83b406b80aa01aa033c05500cd01b602a806c80d3015403444cb8b8e132a266c5c70999069e02c81a683ab01f40ea433b80b60cea19cc05b0671021603d8084870701fc1c1433780b60cda19fc05b067d0cf602d833c835701640d541ad80b206b20d4c0590351046602b8118822b015c08a438180fe0e02043c07b010d09162e582448487172c12142478b96091a20dc5c90835107e2e4841e883b172420e44198b921062120c5cb048117be2e285ee8be717142f944178b92105a267c5c7099d131e2e384c68993171c26446438b9a190a3afc05f20e11d663bf87728e9f1dfc3a746cf8efe1b3a3a3c77f0e8d1cf63c7878c8e0f1e3c38346b58f1e1ad2342c78f0d0918f63bb863c8e3b1ddc38e46758eee19d2376c78718ed1bae37686ea8dbb1bb436e46c98dda1b2235ec6ed0d791a9e37686a68d1b1bb4346473b8e7a1cea395c73d0e551c5e39e87168e1b1cf4386468b8e7a1a2a3a9c7690eb11d463b487508e171da438547018ed21c023a4c7690e9116863cd85a08e671e6c3a946e18dc21cca390c6e10e411c7e3af871e8d2b1d7c34a463b8f1218ea378c7890de1183e3cb860e8f231e54307478d8f1a183a3b7c7930c1d19063c8860e8b431dbc2d040158c82005231ec63d002918ee31d801497ef01848624be78b9642925f1c5df20212f7e2f0901497b717347de41b780c206da29fc6090a7d06ee03081ba837301840dc41bd80c206f2300c5cd0c0110ae2e7842a8a8718242a1447f8c1611fa090c05f024101de02e80768863173c218442d8b9e10b2214c5cf085110be2e7842e8a8318242a045458c12151229ec6090a7901ce02e80728c07173430146078b9a181a302c5cd0c090a56306829484a70dec1294bd781d22f5a5eac0e917a92f460748bd0978303a45e04bbf81d22efa5ddc0e917752f360748be29797086484d4bc79f8e06723bac05f20911cc625f802a8dbf0edc1f746b98d8a1abe3b486b88d1f15840fb464388be3f0a176c7310dbd0b96176861b05c9094e321806f84a6199c3ba86af00ba1854037904d01761a3a3bac0ed2176405a1e4c0e70229094e12983c901d21dd45e64bc383fa240606c82268793094c1e4877581ba1abc832467b804e0cc21e4c253041e0184074867b17ce073c1e481610ad116b60748bca84a7067c2dc85ad04ee094c7f286af80821854305860d21791a3e0a690548cfb064c7cf425384a603a45eb867b17ce14bc5e1467b81d2435c5ed466d80863f92335c5db1f4119a602e804300e502de33680b68ccf03a45e34571807e0174826456981c20f4406643c98c4e2f7a0e8c021003601ba044c7750111073e0748bda80f3011403c41178426089a074c1171866182c304860d01d204dc013839b01960f5416382cb059a09240e840e9833e045c1e48cbd039e03a482d852f21250f2608b8c330c12183410c82c705960b34124909d03a3182c3068c33026e039482a8139033e073c0e88c1b02b2313a0e8cc1302aa30aa0e7c117039e15a40e88c61022e073c2b481d11866183410a82cb04d2092416382cd0c16415409b83c921b604e407283d7186e081c65e4569822e30cc06a90250ae107460e78c330c161824306867d026e009c1cd80cb07860f5c8548666839f045c0748c330c1618342b48215058e0b2c166824904d2073c6258c4720aa04dc2b8813901ca435c61b852f1979073e08b85691866183410a82cb04d2096c16386150c2219a4177860b0c1a30cc09b80e520aa04e408b90950596092416382cd01d2185461b814d040e07440e78cbd122e234486b8099213e244a334c1170ad230cc30682150596096c16386150c220bbc1e4c60b0c1a30cc09b80e5004a415409c8117042a0b2c1348249058e0b34030805521b630dc05f83c300fa415c05b83c91825) (ReplayFast.packedGroup 6 0x1cd4930cf8d24bb15ac314524d8fa617dc2fe8447249a49743e082790f72176c930925f0c514986030856509e215ac3ec525f8f261e8a92ec2cd24a1496e155900324b30b3c37587a4a49b1ebc3db92590f8209e43dc822d0bb6017492690030f3a1e7c80586cf048209440df81c11aa1493615282ad249a1eea92cc06100be0b3413d9259054a0aa413b82350f75496603082cf0dc63e34316862f0bb2159427887d8a4af005c010856103394576150915ca4ab402c121525388b20cba928c0c30172089a926c29705d546ee8dd90aca493018402e9249249a493e74a81c31a5d4936030805d249707040e28d3aa493018402e92479afe3c0c0df8ec6a48b01847685243837e3a72920c7c50fa61f5c88687ca9d5f01746ac81bf1d5d44ae00b802103354436895910ca47f031405c83f2a47b0db403b523b9f76006c0db46398c7206a291cc2f306860cda91bc429021902d619c80b5035148d601f9224a0670114819523387660bf41c9447988f204da918d013036d48be14d8622860b101c18285c0a45b006c084522b840606b2914c04f065a0cc42138376a44f05140884385870a42a2912c0d700e5488e0a38110a4430a840a680ed026d14ee1eb853b060a0e5290fc76f0ea614c290ec7530e51457e14b915ea43723d4454921981fe252290bc77b0e8a131a90ac60d052e188a909c3fd242317a42e04fd78c6a3f5a907c04100e9483623286d0a27f0c4489f841b0b36167c26691d3048544fe38a87190e921b2489f520b8b3a0912904c311240f12d426351bd8b2e16648de5205880a1112901c5490906480c2cd85970eaa14c2901c4830a92459c237512b8aa211242868311225548061c683be87571dbc38583aaa3ff17a421d512d9fe61d1c896824288df120c23751fd8542158404c81fa8cf7006433d51fb8ab206440f351f985560b428e5c5cb239547de69a91f59dba0d1c76f51f38e8e1d928f8c6330c8547be2ef91ed8c66180a8f5c64123d33fcc12051e789f6131a8f2c191099d478e22f91aaa30b461424e51e188ba46aa8efc3e3095d47767c6862aa3b71c5c20b51d9a01642b28ebc32107e5475612186c90f0a3ff28e9c7490d8947461168242a39f179422051cd8b8a0ab47c95143a286183a8e5cfc917cd47263bd900b17cd47162e291c4a38f12d426451c5a182470e28b85eea383143c26451bf87f210628dec419048646ee364871889bb13742e051b9833607f28dbc7530db11d9e3b3876ea36b1dbc3a484c6a36743cc29945878ede19242c34ff59fea1e7a8d8c1eb0445469e36491a68c9b19343c251af845e3ffa8d6c48308e11b4e01680690da61dca8d5c5e10c0944168828640a35344dc20b51a78f0a17ba8d2c20f234705f40dc51a1a2760a8404e519f81c20fc28cec5d90c55466e2a891568f331e643bc519986223f328cbc3f908e1465602f8442a32712d42665191a1823e228c7c585231b19243c0518b85ee0f141a590bda17a0cda390c5450aba0e4a229c4530e42196a8c4c6310bc2117413d8604a1b7436c19e5187809a04328c2c73b0f21317601d8c5ca307157429f5181842a06da8bfc351082a11428bec211059145ee07c8136a2f31b94168504f80ae413a815d02b03a545de028819aa2eb0144015517382ee07640e951718976179c2e0516f817e02f42bf516d843a0a742b0809103f545ae1e684d3067141a60a89069023145a61528294a2cf1cac3d187290ea6159c29885950c51459622a845b0655458e0f7822981b2027a110c229017a08828b0cff30dcd457e15982350529457604c814ca2b34564177515b8ad6140c2c251599f7a12ba8abc4b3099145563198622822303b4097410b8222006408551538ace18aa8a8c5510f15453e1ff86d0a29b1d4c29a514b87fe10a28a4c4592261451e2319130a28b036c1f851438d1a05028a0c5230c0144fe122859d09990cce2e5876e86530ca400e8332a27b1dbc324858aa277036c04f5139845a1b2412051378e2e1e4289ac6312267122c255513187fe10aa897c54b21cd44b62ce84c6a2571c443a284c70b36105a894c3fd08aa10aa29ac5490a69449e1ff842ea24b0aa414551238aa61902890c55321dd447e2f48444a23b17a4138511b8ede1d4c29b511987fa10aa88bc38d20e1445636b8ff3215914d62b38534a2270e3423f51118d161e42887c7330e09443639b849aa217120c239510980fe43941fc91078e4e44163898418a207174c7fe51018ef63ff21d3c553074d43fe18484c6a1fb041c21750fb8532188a87cd0cd05a143de22a84aaa1eb03fc0a050f38ea61dba146c78b045e422c14650f1845e0a32877c07f00f60e9a873c07f00fa439a876d0af0ead43ae8608ffc827f01ec0b5813ea1d342bc7fe50e7896a14da147c231055a0a3a872c3f908e9438e3858688a1c318841dd50df8096027286ec33921b74364035478f80ae1e3c7ea8114a1a704ec04250cf897214f2862c033068e0ce485ed0d900d13c9e7948f2f06a23c9a794c34706963ca285dc03f013942a6248840508fd42960ae80f3025d427e2b083bea12f11e47c55093817e02f462a84b90afd41e6108822299a30214668816ea0ef0574090507382ae093408a5071880a122c23f4c29840605e4614506d825e04cc07d847ea0cb088c06583eea0c70da403b505b81c2))) (q (q (ReplayFast.packedGroup 6 0x4a1c11242e1999a031406180b91e8a40ec17083ee854720147b28d491cb20d2c75f805f054638fa278c01f002e4a62151c24f1eca352472c834b09e2030403080211dae39cc86a80d502a23a9462d86510cae1aa434a816f02e20b34151829924450a8e09c80611dae052c1518dcb050e3c2c10191729def15640ca82471da7474c2674ebf86820d1c1a58ccd1e623b4c75f4ccda51e3332769c0e90682188c7bf8f289d7f0d2c1a6834706823e049498f6e9cb3093c7b28d491cb20d541a092909d17080c83f4e599a923d94769824f1d1603540308ef709e2008472c8c5b21aa3afa72cc05f1cb23a2c0a880d50186195c34a8171059a40ec7974ed3849e3d946a483411da64a4493e4f7f818a02e49464f35837e4112769cd4906a220147b28f3101d20d0406280c301720fbc7698ccb1e4e40ec170c2e11f2e088a769c0b9068203141f7839d100a093c7b28d491e62008494790d5076a0edc7694f09803e005c0844ed381d2188c00f8017250e01849288ed31ce2372475080d518b6194c32f877303b23c22798c0c30c6a3cd47bf84a520763cc27bfd2511e593cd631a80c306963ce425292511e693ce679c8f7e9a933d941278d4900ba1e241a092911afd4a763cc837ca5234a443dc4d49900a3d948ca806100ba12946a48d591a6a35741a491e10fc2174c1be844d0ef21f2c7c692890c5213643ec4d498682031405c8d4907dd4a5614c812e9a9320141278f65232a4a5494e8d48829702e400b814aa53b01745ee8bd306862f3a6a4c4a5058a030c05c805d1a924a7431185610446353a94ec05d01864a6c6a75299854204226a4c4a5058a030c02e8d4925323ec46a5929b85c240ea94cc05d018602e46b9c5610446352a6a4c341018602e402e8343069235cc94c86230ac2088c6a4529980ba030c05c852925320a8414f82251a914a6600f801724be043a94ad295100a3d948ca83b506824a3c94c926724be0a12162c05f05894a6602e8bd71f620b846a88d4b0692353a5ebc05d17ae199a94bd1a723a14a561a08f652527499c948d28924be147a947c023002e173c197528d876a0fba7b3c01f002e3d9a945c0c30172088a7b3c5cf02192f5e062806100ba008c855825384a62f5a7b2c24f1c3e2012795c4270f71387e22a87b89c3b3d9482a8f2a9c2f0d042934e15868214a2708c599048534263bd900b23a120261268f6686ab3ddc1aa8f78900b13c43e9424f849e386c02e824f1a06387c1a09277094638741a88e110916341a127c24f09e20d04404923f100a44ac6fa480580c237ec0df880490130d04127834706962022683c0c5018202e400f813702620a6c36f814c901344a440492671c2d2026894880924ce384a404c4a324ce3852127c05d1a1213c412745a187e63412127c05d049e0d0c68087d305f70d0417cd12924cd093e02e8d07049e128c682424f80ba4a2a125c4d9041641f483d833f00220bec17c908d049e092c2f685a10ef113c602e849709e22024945d2771a09202624b84f10682031405c805d10120fcc6bb5287853e0422940c3451add337e9408622911b12d42a584c890831f842f985110fad20262788341018a02e41f98808906b16ec2d7844090131cd406280c300c2017469d88091afa113c945888d09b216046c0480980ba0d0439a8cdf1ade0d142948d7e8ba311ec24a44f186821cd403084f10ba2337c4048841068e48fc41a8eeea5030424930c29f0509210606280b900c20fcc77a8835837e1eba404c4f106820084404834721aa031405c83f31d79202627885d106821cd466f80c501722024278802121a920261f98eba8ba34a0427a85d1069649fc40440038412000a404c5d1069613c41a08735018a02e4030802107e63bfc86a8ec5037e20222e8c735251a4a1c2278449111a21d492688350ba217a442091d124c21afa943c341250d4a361a08735250e4a2e227844910ea4a262f2924ca50f031405c928aa50313c41a080c501724a04943835506a64a24945c3f31eed4a2639a80c50172337c1f98f6aa50f0d0406280b907e63de2940c341018a02e41a3834d25020fcc7b8528186960d3427883410e6a031405c8cdf07e63e02278c341018a02e494084f1069a4a161f98e26a507402c12344f18682031405c928289db13c42d784eca5070fcc70d528186821cd4294527f87ea17ca93ed27d06aa0d2c7a7527d9e9a0d347af527b9e9649e61a38f42a4ef0d0491f5245a48649120a5c14b0135004e09d8012a4eb174c31441ed83da087a939c24d041241a2938c56101320f021c0c2f7070149be060801f026248bc09b47a980a6093410487a920d149b63bd90dda016090265ec1950ab2133a009c087197a040a002c013000a437218bc3170de2194a8f2c55923c949ae2a38622a4d3194437a8336a4cf008c00b832ea3db178c13c91eca4cb105c2a89136991b08b464650c585e64312931c0611da51e4e8e982408ed71e4c3b5525f8bc2493602f83fd08813ce681d8f388e6b1cd48ca80c50182017c24a85e1080a1102920c63323551f0602e8d1e8d3b1a740d647b9803e005c08647358f72111c3e985d90e691ee63dc85f90bfe111c3ec851d17be49023dcd24d24c61ee42f091ec8f731ee43e984470f820aac92f9002a4c7030c060806100be09b42f1827323da08d416347358936) (ReplayFast.packedGroup 6 0xb060cb815100be055472d8c25029601745ea80fd068249dc7d885a11a0205343d541978682031405c83f303da052c06a80fd0172005c43786930caa1a4416087a923421eac06180b9002e00848ae8223032e2fca3d4c65500c2017c3d48e3b01ce304a3d4c2c101aa01745ea80fd0682031405c8c5b0f5213c43d583ef018602e48ae83b704463c9a3d4c0170042066c62f4691829603f4348814d0b421eaa348c1ed0296035401786910cbe0d0406280b90f821ea4865808697e7498c62d8ea09793005c6274875818602e410fcf31043d1ea630f862100ba2f540618dd10f5237223e0c0c3018202e400f8139027604bc14b87c090df125c0f6814b01aa030c06080b9003e05bc0b8813902760b34160812f0b421f0614c821f1b9116860a581ed058204ec6e883410b423dfc6ea835106a637640f98dda8b432fcc02e8bd51f62188c2539194858304e406080b9003e005c04e83b120e204c20f6c05d17aa052c1a080c30172017c5e98d591a2a039c2d08d791a460544847906b0d261f046bb82c101a633cc6a584f11a023cc40f642c1892e017402f8d1502a22f4c5ea816f058204ec2788cf28f8301741a0923f1aed19c609d86708f7301f40bc863a8ce3034c04345a18b42103c02e84151ad60d0493345a1888e03f488c87ca884721bc22788748583017402f8d1502a2039c0308d3901860304029842302de1a4c83583c920e609246b282d705220b02211c05d027633cc06080b9003e005c09c841ba52a026a1abc13b19a908961cf8086802700d4069801282970d0406280b902960fcc112424f87fa10ba112c35700ba356c1128357049e01746bb83fba50235fa127c24f0902017c1ab8cdf1b96052c1a085ff1f82108c2d0414b86ae08946e5824f00ba052c1fd8d2300ba348402e8cf9068a106c69443fb82960d5c3e0414b87f60d5c1128dcb049e0d0402e81550f7216b45e48cff1ab2355c1e582f31ab630143388cef029613c2338c05d00a601ec069867104063502602c05d1ab20f2c06280c30dfe0cfc26884d90b02358a3dcc3571b96017465987b9180a340a278c4a71a02188a0a5c4f10295301602e8d77094e2f541a08d0b180a188a685c0c5018602e402e8d7307dd1ee66e584550f71340606280b907720fba3dccdcb044a0d5c1a0805d0f7234041a28d0b08ba14a268ec0611a0f17942774cdf80ba3412659c05d003e005c2e7810d1771327e1a0805f00ba344c1a281f31a3930167848cdf0f711ea6798903a87f70d5c6e5806100ba387c67e43579b96093c240834100c20fec1ab83530f523b7c6fc8d071df11ea61ab803306a60fec0748dcb049e12041a087a91bba385c24b84a71bca05546028e091966188c78480d5002e008409c82a1193e065c7574c05894e03a400f8017180a334c71086230f72042466fc46324c1301625380c319be386460280e91e62380270cd03b1c01337e2ff80e9003e005c7b38cde9bcb379473c8d071d19385e93b8ddd86ae0d4c1fd8dcb049e12041a08f4b1c36341c7bc4c9f993e019a683c5ff00be007c00b810d0846149c3ddc5e508891ea63d483fb044a0d0406280c3017249ec1f7856104463c6a3d4c35706a60fec78580c301721ebc0df8f3323623b021abc22507f60184776835703861eba1abc22507f6372c7a084471eda0d5c2ff87010fc21e042f943fb8f520d341a3824f044a372c1a080c501721eec683927b07e60f2c1fd4d07849e0d046e58225068e0d343d487bb0796031405c83fb07e6384c1128347069a031405c8341049e372c1e587a90f760fec1f98f71083712046838e1687f70564223849708ba11543f087cb0be61dec388841b07f60fe484784890dc21a02683c05f0bca111421187b88f7703a422380c50172018402f801f002e390c6118e4f1bba38e472a85ff0fc20fcc2f98497094e1dec717900b01aa055408487b7027242b40b787bb0d260a6c32a862318b6495c71a47a9868e08941a087a9018a02e41f78e128f53093c2408e19068e08946e5834100be341c7a185ff1e5e11a421184450bca385a125c05301aa1e9c3f087a90495385e2ff8e169e5f387c6e54d07818a02e46834e19869a0d1c1128dcb0682031405c8e191ee2341e70f83ec8b4311142f48280844b372c00f80172046089217dc05f00ba05540ac8d0c844b0bec1128d070682372c2d0834d1e563cba7b2d2511e630b8c80a4f2f818a02e494245a180ba031405c85a09e173cac6e54225844a3c2c70d4f2b8bfe3852794c2db24a13c2e7958dca9d7f017c3d8c5bb0b5e1112112cd071b96093c1a092771e5601745ea928f1efe129c31180c10172008c00f80171bca08948d0832b1b32118c3e392610f5604bc04182990f61377e14d8130844b0174681805f1bbe03540ac8497090203041ce83ad076e3664016822520da04e466a4225818602e414b8299044a3802752c6c9048d341e6838ebf0f71341e75283410046005c75f832b075a031405c83f320e2341a75fcea50682372c21380c5017244a41f94ea59b963cac7054e738b7e16cc2224e5986960d0c6ab464b8c96105a6e5c24f1a9312048ca4ccd8bde201680682428497092c80e42e18c6a12aa151c34b069a3e02127c24f100a3d946a48f311cb20a8c2578341068e0d2c6668f3101d2030c05c801f002e0b847bf862309e2)) (q (ReplayFast.packedGroup 6 0x35430f802f092e017c02e8bbf02760d5c668839d03ae21d41a3805f0046005c8b28e3c8237014c02f805d000e2efc0328197177a046c1e4829119da017c02e800700a6065c032811b0946346c17d8d0d092e052c01a80d30276087c0eb8cd0843f0174003805f177a2efc03280c30172087c687411b86823dfc64f405380be001c02e8d17032e001c02f8065069a397c2ff8007032e0d3402f8e151cbd001e0038065032e0d641a3834d0496014c7958f7080a70d0406280b907e6052c1ac8197069a0d1c125800701ce01941a080c300c2125c25384a30a0a054406a80531de20cd408d4053892e052c1ac8197069a0d1c003844701ce03f41e5863d22521a0422e87cb0dc21f8402984888a0b07cc74343fb818a030c2bf43598496001c032819702960d041ac850507f611a2282c0fd049d0fee1a0805d0bfe48fc1fd4359800e0d6422e87e086b3001c22385150be61e04380814b01fa44a43e5835906221f5a125c00700ca3cac12542ed87f2105a125c00705da1164032800705da17dc1258309088e017c3e5845d0fa61cd4240844507ee105c388873709410bb61a08023002e0cbc1258007088e1a443e988410f061cec250424b8612001c223814b01ce0d0406280b9002e00840a882ed092e1ac423487e110821e0484787011fa6195c12587d70a220d6401780d500ce066c8eb924884970bb400384470d6221043c1873b0f021c043f085c5092e0d04234842102a20c240cb80c50172018402f83ed093612041e58ebf088a34742f487d90a0a0d641258f028d630d040038023002e494a176c2ed0fa51a46325814a8cef18a47c78ffc8c9703f489445a19e620a12252c47b0261108e2d485a308890f26253862282370544073811b20d61a4c0b7817102760b3481d8dc6866b125c0a880d501d2030c05c8017034a046c8358fd30d26195c0b7817118b604e4166809b044e32640f88e9e823718f48398e1c80a717cc1fc864a800f014c0a58007032e0d1c1a580fd1a92046c894848b0f961f3c185c3f9082e1c3c162c72308e1046e17081970696030c79c40538682031405c83f30296001c0cb8347069603f41a08f6f24ce017c22180c501820b12003c14b01fa014c003811a858b44c424a4007832e014c1a1805d000e0bb46b740078296014c00381968237017c221911909021cd42118449089a221a003c34301ce0d0402f805d08861204162830b094a122c19a8d2102a2423c33c868120d6197c37f86930236001a19ad28f1efe49ba185c7d30e6a113c3f0400786860d0406280c300c2017469b80070fb213642c08d74800f031405c805d09a20cfc1f7800705ee0e743388d6d076233c208dc05f0886030405583350fb24a242f287cb088211240b78139212d014e0a580e7032e03f41a0805d1a4e05440298335078a35f43ec908f1af64a2433c830b0f96197c6b8830d00761f1c33883b119ed014e02e814b1a4e018469e8065032e014c12685a080a71e9c0a8805d00c234f4073834100a60f2433c86770236034c6be8cf7034a35c4179803b0f72351233bc06100ba34f410485a19a9e3ca46b442f985aa128439d86e885db052c1a080fd05f10196032805d1ab6017403280611a6a065c1768e591aae357417985a10d0249dc2518c051abd168602e80650296017c68880e71a3e054484742ed85da0e740a5805d00ca0d040d28cef006a017c68880e71a3e054460b867085db052c07e8341018a02e4011801705d9069606280b90dbd01960d280650f5d069603081a50b423b8c62d912b1d6116860d28197068e01742d68341018a030c05c80610b4232c476e8c5b1d5a3c64111903b03d63f5c1f945a1829600bc0d2806700ba16b41a0841b2256491220dcf7f251e031406180b920760fcc7eb8222834b16843288c950ca6052c0178197069603f41a0806100be014c3d38677083639f47248ee506160f240a880e71eaa0f1417b81a48cef052c02f8651192a39ec723866582a218ee073908e834b069431d441b86824a3c06280b91efe0fcc32b869500ba16b40a5805f092e129c2518623083638b4725815502de04ec1488da88837052c3288c9501ce106c73f863d82b2423a20dc41b029506960d286ec8b43194464a8197068e052c02f8e4301ce1ddc73b430b8046005c1d68fad22620caa176c3ed22520caa158cf6b06a63de20f6c3531995065e0f6814b032e39e473882b1251607bc621805d17aa3d92158c05f1c62039c0308e69005e0d040298023002e36c403d80d105620bb43308085010e075c1ce8bc91cca316c0ba86530c7619cc18581031d0a103c19542ed80be38c407380611cd241ac8398e8320aa3a22158cdb100be38c407380611cd200bc06180c10172007c09c812f050e18f4741815704120934839867f05da0ac416685a08c7b007c060812f050e030c05c82db0b4339b433b80611cd205e410180d100f60d040298023002e074c35686b10c7a19943b9839d06160cb474242c18aa2183a0cbc1971e5a0b040cb81ed0296018402f8f4b1dea395c0739251059a0b6c4048c1a8837039c61b42c1832e07b40a580d5018202e4030801f002e04e409d8ef51bae026c09781d7050e3cb48418ebd1e2a316c0ba820320550a4606080b9003e005c0a4841a832f030c060805f032e05440a98e451c9a0b0416b8291058d) (ReplayFast.packedGroup 6 0x29b42ad8b849cab112c07f8d7a9ca705ac5ff4e5185562ffa727d1d3048939362258d7ba37a35ea6b9c2ab1ae50b4e375816b05320a5415282d29c97175428392969c930f3c1ca44f989f217ba011c5570045391e2e590ea883f44dc20f4e4586de01141bb4e43846a0afc14a4e3f852a057c0984e3d896a152c71dcfcb099138e625a854b243d38d62f285c09c67183487d4e31879e0fca717c16b12b535166a28ffc9c5b100c214842b05fa04140154e2187360f3c1e04e1f92b6387622789349c33032416448ad82d622b270bd12d0c81384619390fc8daf1b5c2e990e89c030a746904861800e21826fcc0c9024137960af82c69ae315446b84ddd804e00740864ddb81fa090a6ecc5190b050f961f280cc9baf173431886229bab16ec27547258e4a3ff26e8c5db055618aa6e5c5e5087537262f284f29b8f172c8d74db18e2e1d2a40fd0ad201a0df22c8c81f0b1e164429b921d08e9207e3c5911b0e46207a6d6c4ff1abe2106420879e9b5716ec2d7843a9b53057407981309af73ff4665c77b20161c446654d798b3e10626bad26d0be535ce32391d09ae3142c6274d6d8e7a19043bd8ff31c2217ba6b5c305073535a67fb841c9acb44dc20e4d638a92446a6afc5d924b9353e2f0845f0875352e7f982469a930c0c01385cd0c1a17842228305046a04826a2d2830ef50d5620485c085470a8c1aa4d4187f243947fb84169a7b03cc2224d398812047488f4d3781fe2272694c483253919f6289867c9a4f00740cd4d23843a07fa690c5cd22a93476878900117cd1e663cc8ffc8837159c285841a9a37152489e4d19818600aa68bc0510781345619183c09a1334247c44805845a03fc4028f889a2714d42b387530f4218aa688d0f91f11343e7f982429a1b17142e48ab69a1715ac8ce4d038a16340639e877b06f933de02b906899e703fc4534b738892112c5b94cf18aa2174c8e24cef8a6a15248794ceda1da14d242fc00710bd337e2e38cb297e714345f94cd582d604f2668c0ed021d32ce2a58cb2999710642cf8242996712d488d4cb18b9203fc8a14c9f8ba643aa62fc5511769313e86085f2988f112c47d4c378aa215245644c2381a6334260ac1551829008e27c8022983703540b7478f82b21e3a359c5510d651e0e2a587828f7301643dc4c17841e48ea609c34d250130162b3920297e7152c9044bc98b9e484a5dfc54922cd2dde01a90d28cb3044c32c4b758b8a3e4a1abc16106ad12960b084a48ce300d43384a058a96464a501c4f72335261e155900292f7059c3cd497581e641da4b7c0db188d1dce068877292db182c3068135004e182409980c90736057c037447982c211e208dc4df0235221e22c925e90df18c48f0483382c2425a414c397072a0ffc17e842e903f166c23a481588ae41223ffc07d21e11d5e0f087570a8e43bc38585cb0a8e1dba0f2c19503c91fde0be81b68eaf1d5c2e5854710d2157444490f300fe01f429a47578a8e20543fb855f0ac221ac87384b50eae1d1c35987fe902b151c03e807b032a0794404c6bd0b96183a3fbc547102a157440f90e7096a1d5c3a386b30fed1db611a826e8d67064c8e041e18c32151c3fc81e1106e1acc419855f0aba1db4406883110561adc0c8850f0e8e455c26788290fb51ace3fc856710121acc4064829861e0c4c4148be3105907860f087f88edb151c03d807d110d078643785170a8e01fc03d807d0a6a20cc2af880d106206440f086bd0eda162a443c55f101a20c443ac19103c121be28b8757108342bc1be46b38a8e01fc03d807d03c61acc39985349013151c2af88311066439c28787d3a06e1d8c2c247cf89fa06442ac91568df3083c0de400d8df2000400690bc8f970094306829520260a6c20281308f8f05f40dd47c18b7a13ba390c7210a7d1eae2df827286770bcc19d463981b60282002c0050c711ea61ec87a782ce12523c4c17924551e0e18991928e9f15242a98551170917de28685f68e031434280851517651b862b5856716e91b7e36f84ff0a2e281236fca070a062dda151c2a30f111ac606e822686ab35fc151c2a306a91a462fb8b730a2e280a2fbc5190a2a287a2e8c551099e15ee8f9858488f303ec23c4579807e0dac912450586d248d2278c0d7217512f60b08110894f170417f847d897a00aa20dc5d3203618a21acc0fb08fa04da1abc3d50ba10cd6079903485f7157425f838b0a790a4614882fb12f6064c4be42fb831e06444c3429192da25d40ca896e8497007417e9236843f03ac12c8120834b179427541978af2032c2bd414b8ad618ac3cf86cf0e9e09442ce84da823716bc2d385b50b76404c10781b880cb037491e40538aae131a011c5d50966485c2f7400780be008c003819700a60d2c1a0805d177e39741a38e51083638fa029c05f00ba2efc1a08d190686345c689841b1a1d008e011805f000e01940cb834100a60d3491f81f31cbd014e02e800700be008c93b8d168047001c032819702960d04029811b068e06943108022834b069401784a3094e125c02f805d177e031405c862309e23dfc7178e531b5603540aa90cb06ad069602f928f1845008e1a684a30682017c01181a502aa07cc73041a580be0692011c34d00be0d0401181a583e638ca011c34d068e0d0402f8023034a07cc72a41a580be06940f98dac8047)))) (q (q (q (ReplayFast.packedGroup 6 0x221e07e8ffe8c0f1334303915f0c661734551812b110e279448348878c66173444392152322158a4f2c5cb0e7a1e744a984831696466c57749079572120c4f244cd8c0e457c31985cd025613344838aa30b8e457c3208ff32405241e2a585c70c822bd456491e9045a241a266c12b0b8e181c2f086330b9a133455d8a3515461dbc3a48a9d156a11648068601061213d48f289e8899b152c09585c70c0e18cc50a876f0e922bd43198a2f155e13340c889e0899b12d42a585c71c7a133427a83110c862a82564c1931f252a8e2a38eae93cb2b2454086330ace466c3d0864913ca37642c28aa309ea190a8c8c5cd0bc233741fe8459201a38443009119063e148c0829076a21b11248864b5f83262d7a746c56b1d91259e4f085db0322259a6bcc45922312e8628e864296bf176c4b3c5670a1e18a484291c68c0f0a6c09586070ab6259c5af8ba109063a348778ac90b961cf43c5879d0e46261c6bc8b009d1b120c55585cb0e7a1e2c3ce8723130e2b9c6bcc2350b2d2e862ad8ba11572172c8c84b5f96be2cec5a790c10b962a6250ac5e10b8e11648068601061213d475e478386fe1e0a4b3c6070ab60a6c4b38af511c2171c307878b0d921c8c47c819521da165e2418295054a165c84449678256181c2ad85c711a6285489e48d38b8e4642303c8d30256254c3038ac90b96259a303c12b11a6237c14d902312a6159c24187350bc22d2c4a483fd08b2403488c8105020e0c7c8808123233a3e1c220829509ea048412e86069697172454e4af58b8e1cf43c5879d0e462bd2469c8d30b8e408c39e878b0f3a1c8c57a89678906408c39e879d1abe1e2c391873512ce459c4a649678bc217341fe8459201a44640828107063e41dc4b34af58906159c4e7c5970c51234e2e390230256234c5178a61096a1dbc3a486b3139d29163208fff0e2635e2469c8d30b8e0a6c811812b148a2aec0ca8ef115ea2ce611a8295054a3ea2522c5c70e7a1d8c2b38e390b0a4894287819513c1234e469812b2046249c2418735148a171c54e4b3788be181a54ec78b0e46459a522d023148a2a745a5819519ba403459c83090a1a3f32522c5c70bc2173414d8567148a33741fe8459201a44640828107063e440483b919d24562a4459b84f71d192916522850f13e948ae2868582a44b171c30786bd1f0a14bc2c350238a92408a911c745243f0c2426645d18a1a1742299c4b50a6548762e590890b323ffa90bc1911165484e8e991c68f2706543c991c6940314342878a0087cb458412143dd87ba0f926d8c41d1b62481a905c19523d54826184900ca407238472d890c94a72b945268a53154947e61888ea4948b2d1c54a8a450b8e3a328f0c5c71c79476e023810c9f233e447fe51d781920fb28e2c55509fe15ac8654307880e0c1a8e0c5c5193d46c61ea8396a35f101c2e051ad879e0e5a8d4c01b004a043251dd12b147546862b38dd0a33b1d847c691690c5d466e2b385db0c51464e2ed85670f2d46462b38586a31f08b47ff5173a32229f21fac3f51ff93e8e7d19196887310e42e050eb8c1e1b24120859921d5459e1fc91aca2cb112c2268932a2af159c3b3515589063faa0a5c5db02951f164af89390892253a003c0070f89450e8808294a27301c41de51378b8a1cf2895c5670bb63faa88dc5c5189d440611d823d00553ffe2e58ffe9bf30e5c6fc84449c4338841df50fd81b60fca87dc307005540f6081903d02dd3e563c587231f2943ce17e8394a1e3174c8ea50c186fe4302877c37f180917ce8c785f28b2f165c238455b8a92156a6edc3f70b3e376a876c22b048143a692c862aa1cf063c12050d386fe1dbc3c587531f1a0a5415290bca197463c1be500d87fa4032860c78b0e46442a6edcddb085d42f62b385310b2a18aa85dc4051a9d425e07f8cd4942b143c50a508f831e32ca723c5d71c8d420e39e907f8dca0b5283bc60d005608ec2535073832a3f3249bc44f126d41a68118a67175241160ca850b206f174c7cf502b85fa0e625b8c50b0a2a2dc2811c5550aa229b2646c19519193e7e1be8f9f0ef6167486e501d89064222529c19514a512760b5849ca03706547955015832a064c4e8500d88b210a2803cff32415400657b82ab16a53fde0ca8ef09f8306540c989d89a1f17146874f978b8a43aa7c9c195139d3e3e2de82949e5719047f98747048a3cac2664f818cfa27227bfc0fd02813db617e8f67809e0cb2687ce470c8216646874f65861203f47994f39831e2862799ce7114093cbe2f284a69e5b06444f14f2b861203f42174f298d16401a793c2351e2b0af414a4f0b8bce129a784c16b23f13be61ff8ef580a201342174ef18b96294a776c2ab1f5137566ea843a9d83065451f4ebfa40e476c3a549cb832a064c4e54ebd9f96481a757c60d245d15be2b785d90c513ab611591689d4b0fe473247718ee24402750c1911f3d3a7e2258e6c9ae705ac6b94e8d832a38f2743c5a30b4e13aa742c18f141d305e06e8c169d07178c13c826e9cff0a941674e71a3a6091a736c5d31c8d39a692c8dd09ccb17248d44e61848e090c2cf8599083a13142f74e5d82d623ca27cc5d509f1396e0ca8cb3845a09023c1c3130a9a17243c8864119661c343a383a903b21e0a72ccea50c1d395e14b8d2094a744e4307455b8ab615642ab8a528ab7) (ReplayFast.packedGroup 6 0xfe4238848109510dbe25a8e690b8e0dbc51b876f0e922d621b7c7dd1cd20dbc33ec3f90ba3159c33e436f8fba04ac734823d157a06542b38ef115ee17a42e88b6d07c60dba2e8c3110ba10dbe55e81951cd208f422d89070102079c35b8747238e0dbc5024907847a183446ec4a9095e123430c86171ad60ef21b7c4f506120dba3eeca5d1736159c3ee8a1291b708f431885e108ba180427a90230b8e44f2162c8db07f20b1246dca2f14962b2489f471587f21c5246ac5c71cca0c445294881a31208f2162cebf08320c4438782c514951c5675f841906221c5438787490e46471c238819515411f760c889e48ee30fe488384708cfb27a473284c51575153e2ef854e8b2f0c442868ebe8a9f18c4233851d0c011336318846723bd0f9e3278dd087bf0f9c1ef80cc847b08f44ad823d12c6133411e85970256153c2e291c11c3a254c66e90c11279153e2a788de8b2f133411e812b0b2e153c52c8a5f08960fe42e9848315e9165e8e0850188962522266c23d099a29bc56585cb0a9e140411a8b0302562e8c24191928a0308f42668a6f1596172c2a7829b0256165c5d1441ba2d20b3a11ec23d08362b0c2668bae883708f446d822b0b7e106c2808447085610a407e83090cfa273446e467d847a23ca20dc67d083608f446d82350ee208f446e47718a96241c7fb8aec8cfb29a411e88db046a28c453f85d715d5106e5ce8a68847b236c2df84cd047a106c33e8447085610a4083896b126e0c743ee91008cfb236c11e867d0ee208d411590230b8e183c3648241032a28fa3b8c67d083608f446d85bf099a39a48758a708cfb08f42e384cd159e28d42ac8c9e883708f446d823514d2106c2258ab511022bc47fb8a5a883729a411e85d302563a7c5308a5b1ffa1dec3229166847b236c11a823d047616cc11585bf13a2106c33e8771088e113c926842b085203f40838309139a3a8446a49cd832a393c502477194ae277a33ec41b13a212d42a58771089627842e9867d139927862a590448ee3106c4e888db046a08ac3b889df9c8e3cb23b8c54b1c79106e4e888db047a08ec2d985bf08363cac280cb9d13a1106e4e8841b08962d2c516441b8256274446d822b0a02106c5174501896a171c2e9850113c2277c1fc87709bf346c46fc4f2d896a152c2e98f809697174c5a54e478a96391a5cec54b17393cae223844f249a10ac21488eb020e3a8618e802a9c7b171c9054a57896a152c2e3901a93a329a446d822b0b7e13344e88fc1096a152c2e38f2a93a3133447d48db899a236c52b89d1175f41a45d749d191b623744e883fd0a9643ac52b4a678bca170423ec4bb08f9274652b88db13a2299c0ca855914d2174c7cf85131435274671e84b50a9629a452b88db0ba619f475089d1120f152c2e381950c823fcc3a389069d4319f45064e3d94ae29a42a58e6c94af236c56188db1462295c2e98aeb95d6278a557c31f085d295e46d84cd1589236e46d8aaf14ae120c47085c70ab2065432087911fe61cac1208d458b3e11c25c5c0fd1e5928fe7238a3e95eb2bd47fe4b4b95d6277a57ac77b0c8a11c2280c54b0322140220dc48308352bae25a854b16952abe47c8a578a962bd446d4a0b8b8e35c23ccc5d30f31236e7508aeb141604ac8b988db07fa065452b84471c7a10a47b2895694af174c2ac860d179212c40ca83fd1a8a3ff407e877b244610ba505cea102562abc52b85d30ab23a7c2258a0b17153a7e2ac8b9d8b8e327a505c4b50cfa282a557c5c7145e2abc2ac844b193d2bae750917302562bac46d83fd0ab243aa575caeb14af298452b854b1d3d2bae2ac8b9d1fee112c5755173825623c2875c5c7032a3e4c3204ea19d421334734829b0b8e165e3c8872b0b2d3e4e3a38ff3048e090407e859d243e10ba796c30908613a86266812b12b138f62239118973f115c88c4b4b8a263a82534ca69099a2eac5cc8bb514de153c0958b4b174529a62668f9314d22b140ca8baf1cd238f42e3812b173e1e2c3918f2c9f3b08b42ed87589f27133471e8e690256171c3c5872322ce2562796d22521c93c2e2b3850f157539a62ac854b14e138f62668b9b11022e4c0958af5171937662de81a4973b15642e39173032a43aa5acc6b313b12ce65678b63191a2c1257dc723232d2aee2ac85c70ecd14062898500920f281420a8246910315642a58a5a8a0317b47ce91c6899b13344838ba914ca153c280915f15f22afc2e5822d0c823fcc8738a188a0313344838ba914ca153c14d850116fe220411a812b173a2afc2e590d29103241c2668a651752153c57c8881171e2afc1168fff157303f46bc4881920e13345328ab917511406266890716aa2ea4532854f1102173414d860d15762be411a81270ace2bec5c783fd19ba40347088b6f1e162e9c2ec8501052a16141528761a3ba1d8257dc4cd120e2ea4532854f0536172459c4abb920e13345aa8aa317512ae62a785c90c823fcc55f8f3919652a8e15585671cd1241e266890715862a8c8af8afb14ce06542ac822d0b8e47aa551c4cd120e2d645338ac3053606542ac85c71de22ce457d4a9d8ace38e2483c4cd153a28c425a854b0b8e241a54ec4cd142a06547964a158ace27a62a585c7244a38e2483c76f0e92241a4f2c54b0a1e15ec8e349078d662742303c09502991336266860712c5)) (q (ReplayFast.packedGroup 6 0x14bc0ea4a4d80520094305813720960324525d0ab00dd292618183928c8f191c1204a3f8b96343251dc215037128e615482d0946b0b3c8b08be693a3179c50085c091a7234c4e84a2f82a2413a516c18f038d28ae0b38442942b02f405d82c6942709642204a118bd20d52500c2371401030603080c3018128160258c32886b10d42e04a01847200aa4f4c3d107d9279610b81b8926724c4225893293c3174c7c846778ba619da4efc2850b59274658a82ad15c527362f48409047217024b3c4030056041421542758f5212540b2827492af08bc6ba494d81320ef2146c5cb051924de2258ad2920f3b449218d4691c308fc17f400d80b6003246dc04f0219235658582ad15b9234e15582a915b1223e08f911e8f3f2d4c2418b5a8d9f1b3c3cf488181de03c42e048619da2070c6a3485f845e08b456a4841a3920df23c9c5ff1e8509b61548d0a8183017c06082c704d91d662a9860e8e2b033404692208da34a0c3b1466b8aa644f2288c84124e90ade15a82b688db157c3048fd687cf0a84046821d03f50b161f3915f047a0b1422383e70c6a12bc81183e310c211b428885d316e219ac2268ab50da2296a335ca4d15ca3fdc5524511847a111c31a84ab0246120425783e310c20a6c3358511089a236c42f83df056a0a541158793147519ae11e84470c6a12ac0958481095e0f8c430829b0cd60a5411585ab1d5e0ee40a680fd0a161c543c987588cd7142c33547dd8ace3faa335c2a5253911b611e82c5088e0f9c31a84af20460f8c430846d0cd62e6c5388acf16f2143446a466b847a111c31a84ab0256120425783e310c2171c14d860d1bae17841dc8601029a13d407e87dd11f223840ca866b0d8a1d243528cbd06220d440e58a108fbb2d9c7d18b6a88db08f4162844707ce18d4255812b095e408c24083e310c20a6c44087dd045616ac2368eaf120e0ee41fc814d126e03f41888d6908e11f7611e812b0fba241c1fc893708e21c9c3a38bf2910308f42238635095604ac0918481095e0f8c430829b0c1a375c2f083b90c02053427a812701fa043400b83df056a0a5411587150f26233c5af88b08eb344ac51c4715896a171c4b388db07f211c46d8872706221d642ed8a7687cf234c47090230ee208f4162844707ce04ac81185e911a60a6c11a85c70c1a22044478acf032a1dbc35781e70102390c38a4881a0460b1422385c7110208f2469d02311a52206318860109ea44f21f3c3e720461dc62e38d0287cf408c2e388810ee2253452483e7148125363b885c7129a065450a494d953e2a0c1f3c56707cd23560ca91988b2f0c4475e42c5847a0a6c30682c50b9e165c31a862311aa158a46eced30481235611e82c50b2e1154430c60d047a173c14d86350c4612bc1da90488f0711047f2843a8b2f165c2e390230f06313a38acf150e291e0e28585968da306547cf466b8486091c1168ec08b2f1e0c16285cf047a0a6c306902311aa1b4411a812722520ff409585e9020e10a492682ff20ee048c0a28bc7032e0a5415e87150732165c5388acf176e065474645978b8e19ac4308597032a434c531471587be2372368c8d50f060b1411e829b0ee21b4489483fd025603f40838105085209fc4a685b3047637e40ce8f551d66165c1bf87151579253618487712046171c43087151e66165c1bf8a9c90c32af48698aac8da31dc42e7823d0c1a1b44093912907fa3374083842904fe218479781970ace3d82368c5bf08521b44708831f10c2440246ac23d053618346eb85630c621e0c162900d076a12ba3c1c2c508aa08f23b8cb0516c60aac59c8a708cfb0a14139466b9d363b0c2978ec88b2f278452a42c594160b121b7c2ab059d0b161b782c51cd208d42d5822b0b8e08f414d860d0b2e158c3118635025611b433e871507f23a941898b8915d212d4335467d955a2b3c51b87831579165e7348235045608f409585970c6a11b42e8867d13a22e9233ece69047a04ac31a85d1139a241a2e8c45b23bd11b673485c717362bcc5c684b50cd6159c2e3873d1c721e74236919a8b2f08f40958e69046a16ac2e3829b0c1a165c33e871507f23a943c8830906221c5c395841901fa053423890e509020dec3b8861907760f8c52785d111a91dc631183b909591c565a98a6315ee4004646467d9cd22b3c51b867d1579165e7348a5d156e3fdc57942c5847a0a6c3068dd7058a158a2adc27b0c050b1611e829b0c1a375c318812b08ba0b1425784ab077212040a680fd129a1dc44ab42c5847a08d431885b308ba180427a812b053618346eb85470456133425784ab077212040a680fd0ab6165c3c982c48b2f165c51d455b91b6259c1fc87150ab5259e517896714f9236e8958a7a8b2f06541208a012425156e2cb8a2a86df171c1b788db0256277c4f28b89174a0c4c17687130ab619024f2c36f0ab6234a4f0c1911411277e1b788db0ab62e6c5be812b171a171c14d90d291b708f414d860d0ac6375a1b7c8db06dd27468fc8b78939b0fe42cb8937949e3c2c50347dd847a39a43ee490795ee159c48383e316da2fcc286857a920f18d425684af0902116c8cd8b6d0f3a1d145f947dd94ba159c3ee83e316d2143455d47dd8ace18d414d84ad095e120422d919d24562da21b7ce690b8e08f409587dd06de2e943c58ea50e460c445bc845b07c6) (ReplayFast.packedGroup 6 0x35f6167916121cd24ce7b783471af91f163e2893322ca2b7e227894695ab2d1c1548b24926f24dc57082ad162124de15582a915ad235646988d505522b54155893691ab23542258adf055a2c3a8e3c0d502d9470e14c8e90a35f112c54b844b01fe26825a6cb4d134e03fc54f51a7940244728cec11f233717a421f519991b2225407f88cca2d70bcc8b551938c2e17342e784ad08d146268c48cb8a323054408c46d381a21b4a087c047021d463645988bf01fe224a8c4c41318013ade142911c8023004419b4d2d9a5a3adc77481bf1ac134b68c481c3038234b28c4ce93038a34d2748c15f05292aee55d88fe9a6307040e18d3095ab0aa41558ad49aa3230c45c816b112534ce07c812e9a5735446998e911a5527ee06f8af093bb27744e589faa2e7178422c86009a6735440e281c11a6501e606e8078a2d3037403b5145803600a41974f958a9a3e5271ac3fd1c6944fe07f8ffe9f4b15847d251078aaa3ea21f2c22f07c90ac627a834d05613a460e181c51d2143e60b59082a1e741ec64647c18b661f02878c3fd08aa1102875c02708163b26764847ea1bf024414c856103f94366108815f01992e262898b88a1a7483419084011c41432e14c9142a1870a6458281fd01b2027280ac11b0a7d2e761548b9d147131561eb8c54920b239448280ff11312afe86e859d099506ae0ba81bf035528c62eb91a71965278e4f18abf032228c2648c05119220cba79cd0151e7229924bcc19312f143062ce8240a17b17342904f339e6601a27e7c5cd0a5133c637a871a8827412c20985cd11f6173c4a7841512ca232c0c98fce8b8722cc67888f48827412c20985c32179104e82584470b9e2524209844b12b60df43bd8645217e1204245847112a542fe2d185a9087542f62e985512185427e86c8c8ca10b0ec406d83cf07dd41a632f867080db43640364bab876e437a5ccc48f09552ba62eb8ae896e72e645b98baa96df11348344b6596de2dcc5b25069889e2e3a831c8fb032a2592825d04b20c6142c4625063a0961734465504b8a1e173428b8964a08b173427f503d8bce09da81bc4b90a7d406e0c98840945b42fc5164fa38b9e3e927b8c4bd08fd1e4e2868f710f263dba636c01b18d9028e02380a29db33e8c88c4b89832640da508ca110055193615685d70a0e2e24326837c949310145244b8983462e226a8cd511db206fc75342dd8bfa0b72010c0290042006c14d9142a003173c7fbc60b0c453fd624192749fcb039c0a8903c81af00fc06b4fe394960bf40374fc587fa4464214804f1fc53f0689484551f47013c2144f7d8bae470a673c3d919cd3dd62e485cb11dd193e27b856b0bb23faa18bc03305ea0e7c18b80d100d514c62a48f750ea614c485e858f0c9d3dd63d0876f0b1a18aa7b9cf231d3a070476849cf89063e3439189ce9dfb0c3c0294efb8b921cf2779c63108c61802654cca91df63dcc26c8f7c995332a477984d31df932a626b84d51ee915fe2bf8ca90b0113fe27f8fa3143e13dc5114b7796ee162a27fc5170a1613fc50e4a27944e2a040c78a3c944f064c0c88a269f47143c2818bb29f3f00c40344f91837a06e413090129f033f1c86a4f6582a22df27b0c46b02613d56196802702113cce79986568ddb08243764f338e3e1142797c02d00d13cb605d80c907dd3cae1e790f29e2b111c7cb4f0b825e3b0e00c8ec2846308c41444ed3a2be0a02764c161025d3b0e013832c91c300a401388e09d83037c8314ebf8086066a75ec0df06d60fcc91a83eb079e0efa759c0bd1f753a9668181bd01ee031c0904ea18082043267ec1c519f93a7e92c8d0a9d37084c8168fb29d1b085c0de419d80a20672734c63115e52cde2f08b369c9f0f541c94e478b7e16cc21f4e438ad613fc8e64e3d8c1215746904e3996520ab457c4e1d880610a23a8c7510f4137e61c8847e9ba310242204a039a1642145014d018b8a34023e9c7d30a6136c67e2843a9aeb01445294d6b87624512233c63108ce1802430c8611e4535a626c84d51e9d348e2ed8ff5200534362b082209a07404c0dd4cbd82b218ea64fc3cb247132361e282f7066d306e24c81551835129607984a4989f056408a4c3381b60f3c1d8809d003a0e4a5cecb9d0dc92fce25c8b4a975f08bc8784ba58d1633525d1c37b0a792e7628d8b8c973703fc8e84b8d845e0a225c4c23104a12df606a816d212201a25bcc3471ee12dde8c685ee96e316f42d7827296d7117c8ca4b6985320a525b3c5511fd12d7e7c78b4a96b3145c2aa90ca9697157c29f4af38bc22bca59cc099213d14ce2a58532962b152c9034b05853207e2581c55d240129360698b7686071834526424b8606092a3e5c23b0f952bd602c9272883f172420f421d843a086c0664af388ba1802578c04100e52bae07f90ac8d0f1a1c8564ae9a1f217ba1f2c3e514712b96241900295c702346914add808a01d2567c11d08812b2e08e8272942328045084ac98b7e447206bc0d7013d13a627485c095870a7c0a64abb855223f255bc14d156b03b48c34aa5824e00aa550c5e9235d2a761178a6294f716643164a778c4e3aaa1aac5e506a928d61548a3494d3186c0a64a6385520a22530c28504dd297e202921094bb084c29f4a5b8176475a52bc15f026d29565eb814d149a03b484a804f00de294e17e802a949f))) (q (q (ReplayFast.packedGroup 6 0x5f413083c304ae28ac8ba8d97218a3662002c62709ea0014276805d19d6053c85083c31b3236741e783d12426366c6d0863f0d82362c515869c8c7f0174675807f069a0564515863e800b00146c681a9234a362c33f869d1b311bf680981b88d3b0174675834d00620f0c86d40058c4e369402e8ceb041647346cc83cd069a001233fc05d239905de02e8ceb038607146c691a51b1501766c881771b4a0174313c14f003e3672126c0451f7505de1268da302ee134c6cc41779b3a36641e6824d1b4601c46cb834505e60ce437e904102ee36346c88d8f22ca3a2a0bbc6271b2246940bb4627849a159402e800b09da189c021817d005612ec0d246278aca09342768177849a368c6ce80711b1636641e68d97068a0bcc19c86f72102037c0a78d8f1b2205dc850820f079e366c11181d7069d0cee0be8ebe849b3674102c36b067507460228c9c82b305640ad920c8353053c90390a0822b364c6c8820500fa0354124825f1b0e367467b80e1029e0f0c85040fb9b1e054c8fc40f39b22368c1e98beb17d2038410980f301f60fbc6c980e120763cc42b0822281f7138c6c6909b19d60d041ae8d970066364c6c480d50f721a82079c3d31f65033e13486271b29029e37a8c8c803f0384527400b829e007c0138d9900160f0c1e683cb078a36946d08d9b1b3a11ec1c9835723ca0f7a005cd89014e477c0058da1019e03cc6c381a901ca28ba053c0fb1b1a36640798d870352029c1268da509b21a746ca82111b21029e06580fb1b1a002c6d08d9901e6361c07280a71b3a36448f48213022a36946c7867f09b20742126c0fb1b1a03cc6c381a901ca08646ca8d8f02ae093467140fb81f6083c6c840fb8016368406780f31b0e007c0a78d9d07a23624066815101be33ac0058da11b3203cc6c381a901ca413c006807f068e366c6cb847b1f59033e00f814f019e03341e88d9c801700940058d8d01f6085490f800b1b1a03ec10a80f31b0e05640d480e50f1e477c846478f804a1e3a07dc00b1b1a009407d87bb1b22083c3c7c78f09a206e23ddcd9501ca03cc6c380fb189e41ac0ac8057242103ee0058d8d049203cc24080fb004a1eec0dd400b81e6361c005824d23d63652005cd911b32367c6d284d9208e03cc6c38159035203943c7800b211947ae6c88d991b3e369426c9047029e09248f58d92a08f03cc6c380e50422363c6ca824d208e313a6cfd1df1b22084c6cf80f31b0e06a40ac80e5209d1e3e6cc80f31b0e039400f814f019e03346ce83d1079e36843c78d9aa3d70b6c16451e981e6361c00f814f1f7a03846ca90a1049a3632823d0470f1147961098d90a39b28ac6755055a0aa364a6cfc01f029e033c8f280cc835306a41008025036e06a48e68da5041a367a8e6d1cd23cb0f4c6ce51cd8402007c0a7920b019913a627384e8a323148427f8da2a2c347a46ca505b891604da3dcc6510dea194c1a0905506ba36546cc8d9704120bcc6c781790f72039482d82131b4a0f3426c8338a0b7363c82a8d950cae1a5432886a9029e40ec82d82cd03ae36240e98153050e48040b6509b86d6038403b4a4f8426426a3fbcd890d43035403445739b1e05cc1a7c207149d0cee06f807683a341043c4414f829e36720d4d1eb1b19053e0e88d8d029e33ac3fb8da31b2247346c4833b0d0206a46c381d11b1a46440af834e835336440a78ceb0ae61fdc6d181d11b1a058c3368d951b1608240ba8f9f035115ce350833b8dfe15cc3fb8da3029e33ac0e88d8d06820d7c6cc8d9709ae0cea7cfc4d71b3115ce0a7857319d51fde0a78ceb06d615ce05d8076829f1fdc0a7815d1b0d053e0e88d8d049a053c08c81d11b1a09340a780c90cfe3f4c8208d911b12363c06a807d02f21e242b984d11f663692515c0d51b111fde0af8d9488430eb41f7434f849a36520e8c15d08421fdc51581d1069d367e8f28d9483a302ec0e844218842361a515c0bb018e48ea3fbc0bb22c10d3e1a78d90884302ec0638d91044e364c6c882db084236222bec1631455139634086ff067910869118da319d603546ca814f0176031c02a8beb17d215f412487f7036e06f46c98d8b003600a40c281831b1e134427284e30b8236646d28d91079a47e486286551b2e3e7c1a0834b1b3e3674210903b25360cac1718f99044515f69118da319d603546ca92251b2215f46d2922b1b3115f606480bb018e138c7e182270afa0a7466b522b841a0f348ef8cf6a44b488c6d18ceb01aa031c0be91a31b3213442718da5079a43148bb8d96a44733ac0b08da11b2a366406a814f069a0f2c00682051b1d487e12481b680db134c1a6806d0679484e6c782071b22369407083d321410d3e06e820f03723eec6c3834f1b3948468fc8d8e869f01146cb84d11b12368c1248ec11b3e0d3c6cc91911faa0cea34ec15700ae0934005907d211a1a6c00781ac80170024005869ca41b361c1348d94a417481c6c8503fa07e01aa903c0e11b39480e02e80dd0199480609c812ea3f301f4102907ca3d7080c6c7517585fe45d2724c17d053207f42af856103ea06c4014802500c205340988d9d01c2392485480cca3d3054c6c451e584b6364a8efc07d1b1d3cae1d68f2aa3bb0a6c0a651d7850e074a8b2d1651b4647360e0866d1b15459606e916180ee0dac6ce44e1a22a2e3226ec4e109b9) (ReplayFast.packedGroup 6 0x3f421642f982d60be26c6c45902ca2f7a6c5cd8904790996132873e9b1315847574d878ad61d9a3b0c56b0ec1361628e91ee9a8b11948a748339066110269fc5530b0534c60da909c99ef15ac5b38d5e99e3118c2154ceb8c6a0a7c8ac843499cf17946ea4ce38bca0ff421d4cc18ac238ca64bc5550c8113ee2e384fb0966155c7e58efc989f433451c4bb781fe04f2264c4c923a609123bac5670ad62eda0b1c16304d21dd25b6c551134529262e685e11492170258ac5510ace15ec58a47618ec2160a1e1c56b07852bce213894a8d5701f43554941809e325a3d4c455091641c479584a88ea31104075878289b715ac685875109b5091611782448eab064c73886b28c5f09c413982150df918b622c9008860312cc029421f8b9244120b2c3fd223210a4027832d004e0c0417e843b0882059481a8121043e01bc5e445d18aba3aba2c3c5d716ed15fe0c983e887f7101488942d18b961cf48438e6d0dca126416843e98b961dbc30787490d92430426442658dd628e2131c51b14c5086611685cb0c1e1b745314167a392440a071c7a50c590186227910280bf159c3aa401780c2173c30e805f0432059c00b829f029a03b4071826306ae236c1df42638c2e173c30e83df0ba2252c1e040e380c2187410c8017053e05341ec80e306ae3e82071c5cf0c3a08641ec848b189e3e82030c05f198208640b38017053e053484a82a50aca120403082cb02560a4c3d48635198a1c742f28547212617041fb8433095e0fa4071862f0f4219242c184f515e61a42071c635128218bc3ce87a10c8a19242c184f50a1a2bcc2388b6c81733fa43174061802e0a7c0a680ed0566295c02f8cc1212a0184662909314be098c3e040618bd2005c14f814d01da0acc52b848b08f611e402f8cc1212a15942408cc519ce424c26e8265046e110403084f51d42236c58183fb01c60a943178fe701710fee1b383ea81730b7c935858480c3041c21390fa80bf005c14f814d00be425403084f5054a1594671406181720a7c1ec84811a421cd43188cc507f6153c2ae855f1f860fbc7fd82ee80bf331410c83d900c217942bf40178432059c4bd82c7053604ac093814d0f5217a42c3801700be43c40864ce396ea1f822c3ccc5198225ec0b38219058e17a4306823519c6187484985c119c6151c2b283fd1eea161a671c21902ce0b1c09587a912f60f6414d814d024e183411a8ce709722f242a18c4f07be236c1e04c9d82a205ba627cddd072530c633784c31fe248b246ec22f11b9165e2a585969843138c7464beba01e2fa63ce82898a3619146a2828887370f541cd4abb825e04d40b0847e9297013c6ee832e915722ac4a580ff11ed1c7631a92148e37114438d871d0dea1a4c19b80b3015605ba552c3cb09320cdc6788450949f3eac1b84a2f86a2306c84886a094571234221494d8abe3802380c0ed02611b7e38086de9283142c5ba47f7808601d23e7c50f0aaa15ac2bd87ce8f77157c14c81fc8f73172c7d4478f8f1e3c1476581bf1b091e3e6988d3f038a3a5a3b4d2472496493a029c31300a51c86193842e8d7312e400e801b09e606dc06587208d3b15445c4439b85fa0e6a33fcddf052919be013801d021118fe1e7904281e703cc6e6462787c60f022c0c161026d15ce4f2853e886b18d414f82e885cf0a7c14b812e823717342f1863323da4024741827105ce046c21a44218ac20fba1e1c55109ee12cc2c191f3098d0ebe0708fb683bb077435c824087073f24847426197e615942c242278abe150a0f5cb03063e06ae01584c103530e347f041778aba158411e41598ac225320a7c5bd0b5e09ba08acabb05560ab448740fb853e0baa079cf0d03b23a9a062c04b14a5030e0cb858107ae150a050c3b1014101ae04a8aa480bb15748674003a416000a005c3cf0229000e6c8806b0006368c6cc800b1b3a03cc6d280c501f60fbc0a7839d079a01746758d8f01860ebc1da8d9b1b2e14bc1a38383216e0ce20a7c2f705e6366c08a8d9681f70d746cb82f300ba33ac1ae8d9700660d041e683390dfe196c3fb40cf87de0fcc2b08fd6818b03140018da31b3a002c6cc805d19d6033c6cd81151b2e0d1c6cc80031b46002c6ce80cf1b3604546cb82f301e636941e6806b00ba33ac02a833920f641546ca8d8901aa03ea08ac35d0841033e02e8ceb145601fc0018d9d01e636941058d99079a0174675805520aa08840eb91611b1e19bc2978179186103168688d8c814f1b040fe400b8196029c11180cb00ba33ac005814f018a188411381eb1b1e362c0df8d8d1b260b6c6c4814d1b2a045437c8bf71c9204ba062c0cb044e030e5f58be90185029e6cc80a71b39030e7988d92814f000c03583c3019603140a780f30ad20f3c6d282231b42366c0eb80a71b1a363c2978768814f0bdc02e8ceb067e1bdc37d90811fa6029c1248159019e30846c340a78ae62fda035c00300d636346ce80f31b4a13646cc406b89a2000c6d1820f0df2367481d852323220d9c804400380ba33ac00184d102ee030c6c681a9234a19fc6c580311b32134c1a68da500d60f5c32880a71b35030e7cf8002800b06ac018903e8007364c002800301862502001c05d19d601846c681c300be28ac6c38d9502ae000a002c05d19d6002c0a78beb17d200140e181c51b1a362c6c990a10d82)) (q (ReplayFast.packedGroup 6 0x2a4c54b8a950b921dbc3a4841f15222e843218a99153613d4180441f9df61cdc2e4830d0892107c250813b0755165e2cb88ad880a03022cbc22f0b96165c89f88ac8b2f257445140b98bc2004c1508299053a186c05c91730c0239a4223859711fe248c4aec22f227e17248e5860f1ffe1bac44e921b1472064c6a849239df61b9444b88f30fa623a247fc8ef0b9622b630786eb114624944a387d382d628e22cbc91511ce17244a18a4481cb172c8c240b9853a0a64150801301ca23fc4bb845d08b217fc85280e50bc2101453c80b90902111205cc0e509ea3dd42cb85230bc2101430f86150172261c3e9837b08fe3b242498d33003242c42e08cc909be43841d789068173246415480b912b91f4e4918f750b2e1f4c87c88ac924723ac47a88ef221a23ca2cbc929124624942cb892a930f22fc45d88c90b2e23124bbc45d08b20e142f0840505420a6430f86152226124c699812f003233245818fed01220fca47fc5e111fb10144c840b98ace02e2456c9971382159c15480b88fa723f445684b50ace1f4a456c977133226f40c9822f055222b432348fd8b9623f447f816b0afe2ffc15489f291ff15fc50d48fd896a23f42bf89f10552159c81c48fd8b9605ac361477796262d2457589a481cb1784202861b08be190c3bb88fd01ca12041d940e58c8613d45d08cdd01ca261c47f4991a14a11024c3c5cb0ece15ac2b38bad21f2271247fc8f90ace02e42c282a90ec63bec54440e58c8613d45d080e5153633dc54c40e599ba190c27a8ba10b961e2c3078f8d0d9203942bf921b215a2c42072c9fd0ade27fa009c2a10532186c2a980e50bd2261c00986431322260447ec405214a2aac1b384408027187c14e82990542004c07288ff0916124c47e84050c2a17a455448fd94be23f2555c4051fda42941b084409553429469982850c5d261e53988ff0922122c0098405130e260253cc621246a2b7476083c094bf12e46998a5e94e7154c4c846038a46180a4c3c2a10532377c1c68ec900320cbc7f690fd16051b5e36b8a9c91ff039415082990026154c14e840508fe42948cd88ff08ba26041c68551163e2cec90d8aab1ce22dfa47fc44711fe0e342a8921b170e2dec6bd8aaa91ff111c61b85512436152462f8d7b172d23f62a8854917690396072801305420a6414e88fd11fe0aa44c349ad935a2e324c3c987053a0a64150801301ca23f45c688ff135b146c6444987930e23924d5cc4f2205261e14e82990542004c07288fd088e261c07289ab08ba23ea4d5c8f30542225c07288ff02d60a7414c82a1002623f415382c304f639d247fc29d11fe23a24c3c5db21723ff247fc29d130e23fa343c687176d261e150801302160a7414c80e511fa0b0c13d82ad1c0a34dc49248fd921e261c473894311fa24646b9889a930f0b0c223845d04fe261c5398ad315b2250c6bd498791ce042c4a182ab1c09250e44d80ff1229044e24081131a451dde2458e8c81cb004c2a982a105320a7430d80e48767429421f40e58aa215240728ae713562cec5558b7b01fe35cc8998b7e81cb03941d9838d186e2c044e08b9701fe35cc8998ba88767101423f907109020ecc5408aef131a2b5c5d28af88767261c3ce900b0a36428c5468b251736265a072cb4716da2c445708a9901fe44548514013880a0a8400980c188b22a1a009c29d00260a6407280c10542250c6ef85e9080a0ecc3bb8721214a28048d38273036a37923bbc299054210147b88943071a26021d9c0130532039430a861f054217a420290a5240a18bc0c1c4931a65039614e828480270a7413e89430aa60a7414c82a1135a0b0c08a80130f0e3aac73a80e5214a3902072ccdd241e3554150861503ae03540c186510ca6325432f87770ee603946e780970211060e62d8f171db61be45fb8183030a38d2009c40f080a10bc85283b3002526b6161840f080a3dc421790a5022a004c1db8f3e80270b0c08a8e051cea39046e780e7002526062a8854912c5250e14c85530c3626048b989429323154449e494391da24f44a189131baa22f24c0c61b053a0a6415085531302115c22c8528930313d42029131226603f453c8a87135a26044c84a878bc23f142204a79a26210142f4844101d636524c8ca93103e2c224c0c991130229e45438aa9055205ac5744991903e2c745688d73132126b655689ad16422d047368b809d1b1014852843c9d170aa43cc4e83934603fc5a34e71915239b60b583e4976b270447c8ba9176a39545cb4ba5953a03fc5d286da9c930a840768d9496672a345928b29132e39545994d8b8ba2362a517c033145d38d62e78e349bbf0e24875464f8aa2193a6eac513203537360a891c695c70a7c5714a558c1a29521c0c3c507012536304894c9b4b03847ec419d830206726d1c0d11e5d35ae1e78d6a9b430da44fd4d9f87fa3f026cec15d20612f5e80b80ed0c2a25b45eb80271496053410890b49757036c5d5427587b209d26cdc5c91f91295630a8a549b33172c7ce41e58ab2079252fc60b14bd365e02690049b2b0424085804f2295364e02582fd07660cb216cc2d905be188a3d5c34522d516c62d887aa9267364c499834b068635ba6c9cf771ed60d446bb4d91820e041423e4d8f842a06f2456c8ad125510b62e2876f0e7a1d243bd85ef0b2a16642638fff0612) (q (ReplayFast.packedGroup 6 0x1666856844f8d7e422c54e442d8aa21ed401181691b8d008e22783fd0f6a0a6401b80230b322c6428a842d16511c962e28d6c885b17146b88551088e10b22ccc3fd08ae337413f8b290a1610b2227c7b5053200dc01181691646113c2a88b28889f171439e86410ef63fcc3898e611651008e14c802302d21ed415080370b32113c22585eb13de1a74599444f85420a646bd899302d6113a2ccc02305321ed40b4829d1c9a2c2a011c29d0532243c14c82a111361ed40b4816b0046113e16a87250dca166492a4023888e0a64150844f07fa10a41849119009e24440848cdd01d6244c48d8023239e24723dac419006e0a740b4829911ce23cc4748cd50d161ba43e946d7889646fa20cc2a1112d0abe22b810a854f01c475e4169854e05a400982a10dae0abc20c89848daf05a415388ee855f00dc0b488f3055e17ac14e8c470f6a23a2153c037002605a415782a701fa0a7488c84470dae29fc53e87b514e91b5e14c82a100260ff40998161111d144e500802b09822f220b4c169055e00dc150829d0dae103c8d780ff1d0625c4289819312ad1b5e0b4829d0dae24a407e9119088e282a36bc29d02d22d1c2a88b8913e905a607e85c5006e1b5c5cf816901fe217c87c816901fa1b5c5cf85512431217e5c7869d141908ce2ea85070bdd05a611980fd088e446415780130542217c2258169090626ba42fc2af006e0a844b98dd5137108ce11982ae8f6b120c74546d781fa17ac01b86d7088e44643e246d78dae0abe14c82af0b8a35c448d42af85320a8407e8447223200dc157894315110abe225899501fe2a2a153c29905420a9c44d829d05320a84153890f049203f401b82af123244640b58447022a3442153c5d70b8a00dc150829d054e1ed48d78d711f2e217c07f8a9890bf0a8414e8b6c8f6b0a7415380fd05321ed414e85c5088e446442f877b1efa27d242fc73d0f7f15445a347b58bae3ff43bd851b0492045411842a7854e1ed428d82308f6b0a9c64447a587ae0e4a3bbd00b01c91c6624684aa8e1f1bac1b746878dd60b3a326c48f233916c60dc820f03e905a6154900f02d21e920c5c2a91d3e062c45588f723b21b922cbc50b0d2109fe2a88553163d00de01b84470c362e6413f44778bd211da296c9cd021112f65a389f5093b15442bf448781fe1a1a23bc441159208542d8443d940217a483091a6883f0ff48e74419928a03fc4784037806e123c13f42af9286239a13fc29900260a8409940378c3600dc255426387fa10f2122c3fd150d0396372818a806f004c150829908ba115401b80e5048a098c2e98ffd0f0a05a444d4263936e0b444da8053133509164c4897f0467174c7fe878502d31bac0c540e5806e117422a801305420a640eb80e511e2239c47d82a917d6121c24285d305521ed44d591c11ffa27840b4877b0a36298c1458233040e14b435540e581ca0b4436b894281cb03944a78baf122903966bd8959124246fc117870f2116298a044c5152235014e8dd91be806f115422e8013053a0a8414c81d711d224b444e8a3f0ba6249c3df8925121e0fe407f8419220a1c3c38c8f8d0e46422c34686c908ea11c423b8b8d027a43d41228487055e0e8401b80d30111004e0298263088e004c8e040538542014c30d829901ca0864852848b053a101488f810b058609fc4698e0505a3253c45780ff11f5098e30d913301c9086622a913281cb0a7414c82a10026014c07285e904c608648e084471c9244c210cc95f11a60b0c168841f125a394c10c441f9312394c54f42d184fe32aa131c0e50bd2014c14e82990542004c0eb849d147e107c13184bd0b2e0b4225ec9a70433266c10c898e85a30b4422591c085a30b444ce42638e7a1e2c372908b0c9a165c1318b8d2382112c585441f947e12f420f864d9ca6165e46988d52381107e4c4841f0896260a25eca9f2382112c54a449d8532014c07285e50bd212745628ac11516390c53f449d81ca17a414c82a10026217c24e8995227e2c8a24ec0e50bd20a6442f80530542004c2f2849d227e26fc4dd898b0c9a25ca24ec0e50bd2014c2f28b9317222bb43268a0c87673fcc3bb40e581ca004c2e98f1505320a8447e40e585320a841d984bd0902014c14e801303ae0392132c2a90f164224845859914c5039647f9131088e03941328597153d099605c8ac5131212740b5826481730aa42e580b881cb2cb47dc899b151e05ac07248ff947e1cf4320878b0f221e747f9908b0d1623fc5968fb913362a3c84b8b2691ff1ddc456c2a914f6298a3bbcb4d215a2a7a2cbc5cb0f16422c4968a9d1241107e8e08988876710141508299214a1112180cc772145098e1318ad911a62e32131d0a31f723c244cd40b998ee2e32029c2a10532014c2f08405091611741d9405385320a8405c88ad00260a741318053150a25fc5448a8b1df605ac83f4053853a0a6415080130172098c44d80530b960a8414c88ad0026183c375829d16160c0459140538c3622b4131889b0b96014c5848b0f0c1e1dbc20f86c90c922c1c5d086430eee13d42b58d3e80a7186c131889b01fe172c2f0876f0f2244fc3a487170b3a167c20c84470c0213d42cb8b1d00a62ca22cbc5cb21f10c060b582d484c7186c4568597112e0c041318efb0dca397451c426395620aa40b58a3917fe1b942c982628603) (ReplayFast.packedGroup 6 0x4282003c6270d3a11748ca84811cd213d4003854f0fb233dc3eb469d8c4e1cd42408b6b000d1a4617983148c4f189c3d7467f8a5234b20a5c1a30a06052a323c0311ec9189e3eb87e10d3a1eda0b4c22d02d117de15080990ac207fa2dbc42711b5165e6bf8b791ef114c66cd82430b3e3592297c14d0c420f02284cf3913c513f62cb85f70d22143c50344f9802607fa227c44f0231139633f81368993145c79144bd8ace14c2243c39d072910362f48441106a16dc2df8aa114210c6620a803b0631102e206840b005511c62b08626889f0f34272443fa076032c0a1442d844e0f5c5a5441f8092066a0eac1790406075220cc55f098214fa1fbc4a307d50f9614c8c2a822f172c07f8e58819f03847e183d3019e045a1d9c0bb01920fca1d1c5cf0c450be614b8294848b011419842059ec635a4774418b84423c720a1c0e107e504f68888cd4818305841ea9017004e42aa02ec0990ac23882029c1930a1e237201bc38d00b9008e287857e80270a8414c8023027a09140098037133608bc02989b5018215444e140c19386172c3208747138e221c25983fd173e10bc4d4830923cd014e00980230542103c16880230542004c01b82450532266c2cc82f8806f00dc011801312be008c0098299124209141fb82f880270be412282a10532186c31081d70182014c009818b0286245412282f900a60fdc0c5414382d6121c07f83f902d617842e583b30d8e1b2434587170c1e050c8df841d0102111c224830907461804369810b122633e410283c0876703fc12388b70326246a0c5c2f905320a8409e80c10316226a009c0130542229415080c10026251402982f900260a8414c813d048a03fc0b580c10216378c1f283b3089237a42ff8deb12aa142446043e58c36190c27a88c1093a254a1d9c0ff02d60f9458b4053802600dc1508299027a0be412289510182014c5958995164603fc4f88b2909661d52029c5e10c360ecc4d88cf300a613d44dc849d12e50ece4a3844f15d50be6122813d004600dc1508299053a0be458789a116b62d5c0608b4501fe0ecc5aa40538c02111c02943b389660ecc4fc42f980260a741508245027a008c14c82f916a6267c5a88b0d01822d0c07f8b4f13ee12cc1d9c19309fa154426442f9853a008c496829d05420be4060892485f30a7415082450532186c17c84470766178430084f5121e10b42438aeb09322bec35f43b3881e008c01b801305420a740eb8fb90f3e465c1d9872685f30a7414c82a1048a243c69b8052848b0a744748299027a00dc122841885db23ac479844911dd0a262e38c40848b239c47988f702d60b543718f8d04d904f60118037002604f41228ac5157a120c011813d0532091454782ed00262af414e8a9f006e2b140b582f9051245e217cca8f05522a7a122c29d004604f4122801316a600dc5ad82f90aa22d82185cff922150be614e81d71f72172c14687910f161cac4e7910b0aca14bc5f98b62848b0bb4011813d0532248401b83f712bd04f617685e5006e004c150829d0c36188427c824506160be4223860109ea04f42cc80fd01fe35e420f8b8f093a283220fc29d054200dc17684f9048a0c2c30d82f90c42004c09e83f782d62e7209ec5e5088e180427a822f1742107c85686bf0d8e1c8c345813d028202041fb89f9093a2d521fbc44709323ffc8cb847108e60fdc1bd87bf1f8a363421f8faf0779107e07e80ff1af212f217cc30b048a0bb427c82a1053a0be420f80fd01fe35e4492441f80a6107c49242f9861609142cc82ed048a00dc07e80ff1af2251c17c82ec86170914176803705320a7430d830b0c8e0be448c464797422c1c2e58b110a1a191a185c2450bca0a6414e861b088e180427a830b162212744f6430b8c361794223860109ea091401b8299061627c424e8b288617186c2f284470c0213d412282ed17420a8414c861502d6111c2e582d5227a1ba42a885490e762c6c598844909722c9424f8e351f8a1204723424585da179401b8299053a186c1228a8b0616111c30084f5151a1cde2e386478aa244f2185c2f91509091630d8ba111d60a74150803705da13e447a830b048a171c2a8852d85523ea2122c447152e11241228a94861714b454b80c1152a0c44241830a8a5b14b420fc4591f8a107a296c5c705f22ac41fc831124c913e6009829d124e00dc00982ed11e22544460816b12a60a6448b822f03260aa432342ed80260a8445280370542229c30d82990542008c44b82ed1742266c4e1855112f2472a176c2a1004622bc15082ed11460a84060c3fd01810bb6207852d09f21cdc38882ed237e227c188921a89f313e4296c449113d13e6241849a885b25c45b6857f134505a62eb8ccc80471ed40118169103e14543da8023045e05a4150842d09f214b4736889f19ba3ffc4508557115114b63da8169004613e485686c70d1610b466a81690f6a10b41508e4d004608bc7ff8551136513e621687b5004608bc0b4829d1ffe393429684f90f7d14b62a88b3489f31ed40b48023215a1b243c28013053a0a841178fff0c3e185440a8325173e337442f87d31252155c2a584f9167e2cf425c852c90bf42b4363868b0d7e1c8c1178fff05420a742eb91d50aa2268c5a78b3b027a050424c83a108e51f4e570855715b510b63da802302d200dc14e842d16aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8623083e0969b041c0a64b4980de0b6c2d641118222449a56dcadb06a906be0d78aac887317a421c911c8bdb03fc8de8ccb0bd9037606e81fe822319bc0884b459422012c3dd4951835e25425a1c5e90b82110412e806e968318d47fb46d38c121b4a59fc1c31dad2cf61ee83c09623419c58849b78ae219b40fd488d936e40ea34cc69903a914ce299888c966b470c0984a6f8a1e29ba114cfc720ad012602482289667154c2a88b3a93a715542a889d2965b44e41df4b2b87c63eaa547c50d151d2c9e2aa876694fb3d3c7a38a7d1eb529c65388b1514dd2c8e63682ff09852c8629f8541097e0e4a58fca11008e1eea58ec4b121fd2bee3638afb00552c6e1b28428963315442aa8a42962f15542a88a46834b12e40d2496b8d8e2672164c2951d220b22496c56712d522be49688ae90bf24c442f8934962715542a888de962318841e083bf0766037c4934b0f8782280e71883be9347280c5544829a056268c4144b079a3e2c1c73b4b0d81963862585c4bf15f5280e363819692d32d945b78b7292bf25a45018964925b257c0b5892c9613182461d4b07868e39e2580c5c71c751d862ec876095f70e2c7f04aed871e42a2575c7b106a92ba62aa85530aa2294256dc5bf08892b162948ac495a741d40a14ad18eea3d8a567c1970dc23d8a562c4fd17992b0625784ab01c20f441f74a258f06009c6d8437f86fe289255ec5e50ea124be30484b906ab0d54497802a955f182425c8e34942f009c19744d589aa232226bca171ead135646188bd21de2302269c4d309aa135c7a844d39dbe134c7754aad818614fa555caa91f66030c25f8fd095531b1c29f4aa1809e0cba54fc3291525165e78d8f19068e351a016c02f005a000a0b8c0d502e10ac61588596953703848324a97843a07d24e6c9cd1eb52a4e7a592791ab5285e6ad834b1e950dfe504837f142d1dae3b5858a947728ec1394a919eb6356c1a98f42951f17243b787490622131c2cd8e648f531ea44bb4a89a2e211f44884a07931617141be90af140e190252fc5ef215e297a543c5530b1525ce91a8d34925725cc4bb490d950a2434542898b0bae24ac2f7870f0f092a164c585491a0129fe2a4873c9453486c6f149cba46a483c0a64587a046161a0acd27111fa05620c8c9cb13ba06445144a7d93f60d1c6b048979cba225a53dc8a91c5e24a24cbcd4521a516ce2d9899694f3117489a426388aa098a4dfc635095d109621289be8f3f0a643cf4a7588022aba533c61303f9046e13c811a94bf171c320424b804e092a529c5e11b1901b61e6806c948b143c5b34a398a1e33da50dc4051ee100160df80049423157c8614a078aa2152458049a1803a025c0278e20822326841ca80c902212806027833092770c44187893a934703244d149ff8bca0ff422b8782873701bc1cd844493fb023c0a64475861211d24fcc6190c3607da114c1e9045127ce20289f293ef18d410c49f38bca25d422249c1972e2ea472a89c08f37057c3cd49ef86420f022eac5d70baa2bfa4f6c5e508ae0ff44f1c751173d274601384070f0525fe14b897e874715841d149cf8c963422158c2b1182635da4e6cd5b069a3d2a0c1c3fd08fe060c4ce49c7889a25224e2c049009a05324d7c409135d270e31a8fee937f03c446d49bd81d609da4ddc1b9041e07da4dbc0bd01960fc216bc2d7190526c608e8276935f17a456749ab841e3e42280c50112b5235618e88d49353155c39e49a79466296472a8a64934b0ff422249a39e16449a4d0c3ff1ee1124e2028493111d267e22b8ce2933b173c30583ff0b81199e129866693373b6401542bfa4520dca15ec2bd057e03324ccc3990646025c71049978b7e099c22249958ae2264e00981fc932316ec4a2842a883f07dc20f81fa87eb174c24183f4931f367c22a832d2091262e285898a87c30f8425745138c12144a003c11d000d0eee18d83ba85770aec066498b8a2e23124c4c5171431261e14c8b5e925f101c497498585023d7a4c1c5671a7d25fe15b88fe92f30ab4572848317d125de22a904884630ab4845823092e7445c3d449718c6a03ea4b3c939126a142c49a895d8aa234024a1c94305c115d62ba857701991d0e2e391b48a671d0c39985328807100c2154959824608724abcdd3005a0344614495591c20cb23dbc2a10f6d25465e181f6881b3f1c8bb4007800e1032289c0070a25253e0038d96887b001c21e4945800e36424a1c00719d511f6003847c925f001c533406b800e01aa493c00720dd031600380c49247001c6ba401f800e007a48cc00721b1245e00390ca9223001c4e8490f800e387247fc00722850876003821c91fb001c52942b7800e0ada46ac00712cd0f7e00383de914f001c5004715800e1c521eec00707b922960039100913f001c83b489b800e38b2253c007094d221e0038fbc8ad3001c2b440cd800e03321f0c00707c100ae003802a8807001c201485f862624ba3f0c6411fe647443ecc0fd22b91f5e66085d105891276287849c8fa71584700447596720dec23a47bf853e38f23dbc561013207f23dac29d05dd1ebe2a8828c8f3f3e3c1134735808e1c820f5c00703d60c9c58147318aba0e340d4854109723312205c007081637e401541ab800e0cb409681aa8da71704363c0070e611afe2af86228d3b0c7c214462781c2) (ReplayFast.packedGroup 6 0x3b8c05983cd1dd6399c61181d71b4a3b42008cc0d08a60d0477186f11dba08943e281390d220e741d88db90072311c69a875f1dbe38dc68a80870cba00441ab8ee69a2b3b8c3488225076236e4688c0d31ccd311e6d180d120211a467718d1704490c5e10080cc844b3b843788edd1dc6114c1a0822506d63b7c69a8033191a1bfc32d86a11ccd089677086f11dba114c1a08ee9044a011c020804d1b7234d47498d2d098a0c5a112cee10de23b7422983411dbe323437b865f0d2204e40a28e671b7200e406982248d231a4466846f19dc6114c1a0835b06be34d476f8c471dc21bc46dc81451755311e69a8edf1dca344468b4a5b8902110a229ce6708a61f16348810a88a73b8c2298da11a6a035468a8edd08a6368469a8033027205146dc8a5b010e198432a87c51b45296e606839d073e296c62389271dc1348e61b8cd88f8b34548fb44538d22114c3e28ee488a7114c6068fb71dc5114e2f58c0d08a62bc469a44539dce3b9468a8edd00660d44733849908a61a8268acd231a2934461db83ad1b7234447704d238d22285a68ac8db0d233b8c34883eb1a2a205268bcc0d1a2d34563488c0d1a2a345e1e783f09a2b34541a08691181a3b7c2138ee5081e3b8468b8ee707a20fc268bc2f7154a399a68ac3eb0d233b7c34890490d223b941db83ad1b723b840388d111a691a461ce840f084e3b746d08d350d22399a688c34b0de30bdc1e292691b451a468fb80d5006601a476f86530de21a42680c455021516de07585b723e933e602d8ede981b30347714cf782763f7c3324c0f95ba3b72606c0e11da12ece1a58ede96e7427c76f4947928e05ac4514acd8b8e45424f7cc0f181a188a238c0990ac227bc5b984708dab15248d9466780de199c36a85ac938b2ecc4e28acc935b0aa44d645318b9214c25c3c56107ba2e1c0ac4a4d8abe2da42de8aac8fbb15242ed84830fb9288e2ed82ad2039271624e8a228cc7035463443a1921244ac4b141f1938a07c4181819a83e307c40cc41dfa4362d8c16841cd91a62d8c49b418d88f6393a05bc66307420f1c03f80d3149a02dc0c681cd03bd33ce1e188f499d7006c8124c679d1e3a241a68d2498bf336419e8f4909b23b7261dc19911c6319a560ccdb05d50dfe58f837e92e3117462f46cf958225c2128c5db04a21b3c8014a2d8a06068c516908e8e8f0f9c5aa46b783263e1435b8ff30e8e439c2ce86b2953b1b7454e4a9984f6178c1424939939a24e2523c05b00fe0f1483e49dd987605320c8c19113ba2a640c78a4699c7110422184051fb5335652c8e851565332e2e78e1116c133264c58d00998b2de48f04b6b96d62c9a655c5bd044d3226161806e9907172c72c49ef87c627ba0a1c013028607fa636c44718be2d8c2804c5f89160b822b9c77b0ef219147c68460835f06bc2b94c5b852645ea008cc950dea0f2c008863c989f032c8164a178032285a625c3050725311e05e8fbe9883006411c8cc8987703b47504b1b86da2c6a471d06311c50f661ec84f2986f3b7c1e58ee6915715ac455426f9f760cec80f826e9853478c3014c13880e0c1c22283d587aa12525a7c5e9114e2d3c0154bff8c161f4a5fbc4811fd52b2e2f48aca89b7176426d4beb96e649c25f4c555146d2f0e1c68ec8976f120c93f4ac987fe182c2e78ef9178d2aae52e8aaa9353171c4d4474395921102299c5670a65166e732859b0e85046e306811a93af23e40c989d691ab16fc11b82391db210ac46a81089407280c1f549d791f206544eb4bb5917a0c4c45f4b9b973622c40c988cc975b0fac7b74271a22642940b08d3304e12b2e11c8aca823708d4159829702352ea61828398974b186431082ee9747115c46a8b03820e0c942174323864602545814a8f8aa22a3a5cec23516d12e6e0ca9216960306542e38b00973315648394b618c122d822f3c5e7173e115c083894509de06cc46a4b9381be0f025c8c5510b151afe30486be969b024c5a64aa1812e0c8c238490fa3c223e246ac8d5121d0cbe1978aa10c0d2e2604a8d1696e72dcc8ae4b87812a34525c0c38b0055102e094840a86370e2c18d84bf060d2c06320900716012dfe82882e896f306243db4b7381da236a4a7c3e7129d0f5e1eb83e4961b15d48c143e78052349a15bc3e7056d07c60f88ab689970c2426541ab94ea0ffc89387210355246614c8b050f762c2c04b88ff161a24625b2c22b16c92dbe3dd8b65012e22925b6c4b903511e7e30485611fae16ac2d38b6c88df15945f944619fea11842374731871a1cc43cf4b6d96d210b48b682b696d715948c142c997e615dc16441878476061a5b3c77b0a362a7258ec977163a2f2220ec31308392d9673f8b6896c7262c4ae4b618972244252fc5c514be16548da4b5f8abe0e925adc195010636d249dc93d12920c3449a485f9276217a5abc42b1db23d5421441878982061a34ec4010d392cb63098b2c933300744cc47318e620fea067d0d7019d014e2a880529233036448c4a57829a03b452b45ed889a17b258fc98b163d2d162af8b050f762b8c04983d7056e2cd621681270d8d2c7e5398d00942328445a28b1f003200748938b550b7a2cd25aac227085a0e4a5a9c5cf08d9256605e8c4b05d50f5e3cf898707ae25625a8c29f1fed2d3e08e862e92a325444dd43a59a7e0e94230c5651745)) (q (ReplayFast.packedGroup 6 0x48d40088df701ce002c77083c70682015c76f40359fa6195c05480111bee00bc76e803b00c60892017c00f02aa00446fb803500aa38dc332906b0d2600bc10080a9007100be00780551c6e00446fb80e7005e0d040058ee1078e055403f904f01aa3b4403c8d3480ab00bc1a0803500163b8400783c702aa01fc63880711a6a015406a815d00ce3ba405b8ee501663b7c23582f71b5236740368663148e125c83d833f09a2149c2fc8d8b07d502de06a805500163b8400783c702aa01fc606849902020c5c33140b39dbe021c0058ee1005e01c469a80d500aa0d0401a800f078e055403f86630e82125c3818381073a0faa043c15d00db303410080cd07a63bac1038ecc80cf0d3476f403982da0b3481d8ed0805f021c0058ee1002237dc01780d516e601a201ac0111bee04e409d8bab1b71003e0058ee1001e0f1476f403386863b7a007c00f1dd63b9c7718ed102c2007a007c06d1db6054c0058ee100fe00446fb820d001e3b740198db9006a034c7718039010e0154033403980723b940598bb31a6902ce1a0800f181d00ce01c8ee500662ecc05b403380da3b6c106815300163b8403f80111bee00cc69a8055005e0354033d02f0d4100ce0078edd1dce30346388c731dc60f445028bab076e0d7c15084211f620fb2007ccf900163b8403f80391dca01b476d8153041a00cc69a80111bee003c0338db901a60e7c8348740801f002c770807f00723b940368edb02a608340198d35001e034c7718db91da215e477480b30dde1bd43d58ede8167002c77082f5002237dc20a803b06320c54262839d00923a4a007c00b1dc201fc0a9820d006634d417a80111bee105401d907d0e8219d43799081062a0e741cf8db909e2035c09c81d718ba003c1a78ecc806701541a880d5205e00ca036cee701663b8a01ccee31dce00e460683d118c100fe06980d512e636e201ccedf00163b840088df7068210dc646806d1c6d002e01c8db91cce00446fb813b1dc600fc76e803b001611441ce8ec11a6a47dc62340b79a6a019e1a09234807300e40338ee280db3f5433240679cce114400540578c7a1a0437f8cd8807f02dc005403987623b8a005cee3007236e41bd8c0d18e231cc1d880571dce00fc09c84f11a6a002c06a8e66807f019c6398c71181a00e46dc80571dce0ec4772803f024a13c45d58e671a6a28bc76e403f80ce00448988c73181a00e46dc83b1079e3b946fb8927007e027431c8bab0032007476e8b1f025e0e5420a89b51da20a642af8dd7233d00fe0338c7318e2303401c8db900ae3b9c1d883cf1dca0dec0948e6700da0e5401f8d3501aa002a01fc03f01ae00ac1e4841880db12640088df705e20bf476e8edf082a0d0c38d406798e631c460680391b72015c77383b1079e3b940088df724660e4c76e8edf05e2399c20a83431549015e1d8847b02c2063431f8c33003a12fc0a4809f0abe2d2c7d8909880733b940088df7010200d473380d3027600e47718ee708f63eb476e841500ae38dc7f2849706ad015e23d8057094900e61bd8039002237dc77280d302aa04ec24c8ee302de09143498edd20f6327c76f40399a6a0344005cee11dc63b9469a8c0d079e002c1f880111bee00bc1ce83b1075a36e476e8351188e04ec733400b9dca00446fb8d3500160f8c1d684311dba0d4420a89308017125c77280111bee34d4017803900ce194432b8c950e5e1c7c65e8e37001645fc76e400b892e34d47d6846b090200446fb802f181a002c7748edf186e01b42448eeb02b62f2c76d40399a6a3034081800b10c234b40248edf007236e2081c4971dca00446fb802f1dba0d4420a8f32820300446fb802f079e3b848c58ede816f3b8c1d684511ccd015e8ee8d9c802b05440088df701ce015c09d80d3006a01fc6068c6f0cca33dc33c8fd3092e197c3398671020604041ce839f081e3b74022835f065627a41788ee7016e0052228c3cf181a114469a836907dd114676f80111bee018c06a84510ca2195c37a869508a604e409d8db918662eac23d8edd23ee348a229c3cf181a0fc424b84a302de0554773445181aa00446fb802f079e3034034834107dd0f261098ed08073125c01c8e66848b0bf47d683ad2262091201cc07b0796016c0088df7181a0554069813b18d205bc1008693124e41ac0ae863b1c6d00461e48039002225dc085403380661a821e4cee31dbe0f2477280711a6a0d2c77180711a6a00e45d58db9009e368c32b871f08a2103c668445187923b94008849708a10f2600880391a0108968fb8068807300e40a28db8810f01c469a40399dc6051c73380871a6a00e476e801118e231cc1128ee5084e0d6c1e483b5065108960688139092e3b7c1a58da30cae1a540b78c1b02a63b9c76d80b3910e3b42043cee3007201c476e40399a22004401c8ee5010e38dc0598da11dc502ce1848139092e34d47338c9d0d2619548fb8da2810f00e477280110272125c60684371dce1d7c69a8e6702aa05bc34986550b6e368a01cc0871c6e0c2409c8011092e30346388c73028e399c76f834300720e741cf8ee31dc21d7c69a8a2f1b463b9c32886571f6211ec37a8695235a05bc29c80b318bd00e601c8c0d188e1d7c69a40878022111c4a18139044a1bec0438ede844b04e400884970d2a3274733408785e60d0c01c8497066e) (ReplayFast.packedGroup 6 0xa745ff88c109b623242a584b50c1e19043648301116a046c80488b7215a11648c64301800e23142e383011b3222dc1fc860d074622fa26dc47111960a7471e447196c62312162c2c5118a1efc5b188ca858b001c46288c90a9611c402b82c509a7472c45b4471918a232426988c308e222ec2868cc489a723144648cc50ac22314464854b0b8e13d44c588cb23da2ffc22988b51182288c45b44cd89ea143423388ba894b13dc2ab85c71b0d1266003848980ae472a059c2a1016512161508b4c88eb173c7eb40a181b60282229c60d1cad11460af8c5a83b70c0c0ed819a882b179456d440f868229f2203c40708810fb62aa81e2879312e44d140898aaa02221e3c7d712690e96319845d0d9d0e7e8b480fa872b172c64b818f1a950e0e4c5837c870342c4098437b8bda02a219fc5530c921c2c3a48efd061e12c41d2432b8bce09ea191c565164d09961fe8ba282f7183c36e826514c64494242859f02f63e5435543198b961f820f3c5cb0aaa1e4209dc3190ab206540f385cb1f92091c09d90828633156440442059ec608145104317857a0a5218acf2720750bd691a807715ba2e4a176ce0b0bfe389210ccb29151612744f841a5962a246a0a4c5670b0904565f08cd3068e333a080c2851475039e5b1921a806f172c003c149006e001c47a4037806e0bd447640b797ee0b8201bcf750292178408a8447043202dc47a85511166143c26688f3006e23a4073810111e2120c51c88f70a3a06945ed84b909de159413d825b164e2e7446640b7916623d428780b6843323d40a4811505da39a427a8736822b23bc47a8115151e23aa08ac8f50aa20524459850f016e1334479803711d2040447884830ed500de287845f0c6640245d088e511ee068c2b58a390966291426d8483006e23c205bc8f90ace0c52003c00711e625dc05b83090a9e33cc47b4007800e23c41fe84590906193c47b82190856041408a89ff0a3a179a10cc00711e2120c2a885c708b2178410c88e90c66402430088e509ea25e4473829705ea23b43ee8e3d11f1086624b88970d85045605b88f311d6143422c85e1201a0c2458a88f9022a0fac52981650c36272c26b411587fa116476c842b020a403400388f10906193c47b85e10b9a1a7418c87bf1996227c08a40b791d614341fe84590bc217343188cf110de25dc6cf8a5306121a746798b1511ee23e430484b916c2220413d87bf0211001e00380b7043223ca003c459226217342f0860b22960c2467988f7000e23ac2868b1511f212e44408d950256239c18b82a914a618cc47440b788b244c42e685e10c16452c1848cf311ee001c475850d162a23e425c88811b2a04ac18c85510b8e11642f085cd11ce0c8c305914b2262001c7b380b711c10c8e2a885c70645001e1fe860b22963b641848cf311ee27b400388d515110c8e47888e708b202dc51188e4816f402405b43198aa2171c1fe84590b9a1a7466e84291db223ac184850d19e62c5447b88f9155e2d8445288e511ce0c6451188f0863315445b188fb0ec223dc22c8317a2960c2458a8b6d11f108665b188fb0c62086218ac8f90b8e15243b342f5916623d428782f18aae162c4d4876285ab409c0fb42cb81fe14c2138ca771d690816269820484d7289c4ed89c9032a27aa122c8e318b1015e5cd8056844b1a744cd420784d61bf2100c57517e507ae22c878c8073036c01c416f81ae27720b6d23513b9059e1fc857282b715242b385f282ab011c07681450211039e47480e711cd00de01b815b11ca0aac0aa88e882b7457c11a88e9080a17a4080812d03d61cd44b54037854a239c15482ad11d2239420285e92226056c24088fb24ea159401b8d5f11ed056e3df827904e105562ae86091cae05262e188fa8203445c20291130902040436d87a30dd222b4473812b112e0b52080d117080a444c24088f3071a157439d81010252126c176832302071b1c2a141018e7623cc44b849e81cf3dd429640b78a5a23a203cc0790aa223d203ccb130aa229cc05b891b00f22ebc90d8b7902cd01e62a880b7123626043048b130a8e140403c89291fae104c4c5881e80f3154405b891b055201e205bc9811626154453980b7138e14043cf892901ce2a8449a40e796160a6447f82a500f102de4c08b130aa229cc4a48d7b24361cc488189530ef60fe4388864508ea105a03cc98b00f102ce04981fa81532ac4043cb8f093a283203cc37d00db1a1c3c240678b960e0a02dc2ab21d1015602d803b00aa257202dc19904420a1474e805791be23d40c788c480ab262c01d403f94de276201dc2210332238c1428e9c806b0fa44874033859608f47c5402f922248c200acf3d1aa6071475440118c4218645d2907905d1001e0128006801f22c488388b88017399c771800f02aa002c77080111bee00bc76e803b002a00cc01a834106d234d476f80d500d219545234035805e3b740058ee1002237dc01f8db9073e19c432f80351dbd00fe019802f1dbe00fc28291f6807f0054007815500163b8401f90f3148d00e61dc8421227500d600a800b1dc2003c1e3815500fe016c01f8740806700bc76e80111bee3b9420a8035086200cc498403580163b840178edd001e00446fb841505ea0d045528ede802b00540438e36802b002c770802f1dba00446fb800f0cca00d469a80151b72))) (q (q (ReplayFast.packedGroup 6 0x1e742c9873c83e303f400b81f1148228dc15ac5db060107c65b188de831b005c140410d8c6a0f8207dc5030a1e258204ec1c119f9026e37c81f6811f02dc0854017802e003a045c007032624f202cc0590dd9005e00b90090bc225d44198442806b026c04e80130d1d005e0038035002e022c2e69241053e17843198ba113960cd46e8900913a2057c3c1844307fa11e419783c71b160ad41ef8932811718cc2f080170f7e12cc8119009053e27442e680fb20ea022c0c6801b06aa4034086814d011e25fc0f843558bc227445d085cd065e0ff444f81f1891207aa0c6d0750bc2274466d85cd0c02022c09084f50056181c0c68abd080a13920c6d0231c8e08fc24087d70741022e0128019004e03e4525835512ea20d200bc4a5002e17846e840178c662e8400b808b03e20fac14f818c83e3490416d863314a60a7c2e682e1137e12344b881f10b020fbc22980db03ea158a045c6331742294c1cf83a507d60ca404544a5a01225d201cc1990071005e3198ba114a612e400b83eb053e18cc5d0818d94a60ca44e5808b926604ea01cc3eb0276015c6978ebb06a23b1200bc60905c226fc24683a500720fbc6ee80db031a005c2a240358116001c01a89612012242c11681930c66178430084f5127e437424bc763150d00d601a8006816f15c44ee40358f7e18cc2f0860109ea25840c985510069022e05b84d10c6617848a04039891a0a7c4df8dd715860fbc0458038816f001c8f880b72012129427a88cf092e237a252d009145a1f3c48440b7a48247c42fa84f5000e129424b85dd0ad6052c15282ad096629cc0f580b70256256c8aa8952896718cc80485cd1f4a1efc7d38bff144a01ba252c4a520122422252c4b30d661d143b18551093715ac2c14497834612cc0c986b30e9a1a9c0e343b5876a0faa1e1c3c3138911c623e83d888c73a8c76a81c11e6d1006695800e867f0cfc45d43ab87fa1d4219fcd5118cd0cae4a3892486332f9c10c430f8afe001a186c97707d63e0a180c22d0d964742130c49d001d07ae003800f093a246a01bc2f1006e153c48e891b0966001c13085510ad6003c2bd86b2806f246c01b80070276098417881eb032a15645808fcd01fa0c24188891508c610c20f5c1eb05e100de489813b12360c3c2ab8301000e00dc130876f173223442af833e8603244c01b8261123e15348ab426184c2246a178c91b0aa21dc449042c5861a04ea130c50f001d07ae13081ea84f309e42d642618b9a18c42b085e108ba004c35f8dd71f323fdc2b0800f05ea064c5e083e71b62199a0f5c63102762c4c2868b9b04c20b14184831103d50b162e684cf11ba1d3446886c90fae225408b824715722362130c13b1736143458988d7061e3f320f5c97711b1028e051800680cf1554033413b801e24d408dc49d000d02e60c980068147064c00740838e8a064c55f4081920e003e46280b9117a155c00787711195003e462800f01720bc445e400f817223140078bb5117e22f42ab80070a62003c8c680fd118a02e445e85570b8e020c22384f5176a178430083ab010229a2007c083088e02e445e8007118a003c4498301094a231c2ef80a309ea13343008633058a04ec45c40a3918a02e445e85570b8e003c180860f0146015c0c4800702362c54464894d142222e454e88b682374824180400f8106111c46280b9117a155c003800f1196142c3928b8b14bd003e0078057118a02e445e85570b8e1294463811b11723bb439e88b50ec607ac27a850d0bce22ea0f5c8c50aae260c13088c88237231405c88bd094a231c3198be314a5003e0418447118a02e445e8557000e171c05184f50a16143427b88cb1176231c2ef8be30a9e2f6c4c8861b0c66472c13d8641116e23547f98f93133a003c2008b5509a9028e46280b9117a155c1f4800681070c0446280b9117a155c2e387910e761784041850d099a22ec461849b0902120c85d88c081070c0404180fd1af2231405c88bd0aae22fc5da859a8107028c04188c5017222f42ab80071a1e35e44654083918a02e445e8557000e046c465808301461294463894503d622ec187850d1dee2c5489688b111921c243b28b5e83d7231405c88bd094a231c5f1851d0c660cac0f540a3918a02e445e8557000e22fc5da85308107042c08d88cb017222f4462808308c6115c21388bb07d60c3c3c940838236232c462810b017222f425288c7010619bc00380a3058a2f8c45d830f06310b1646188930c66354416243199ece2eb2051c5df0aae171c2a784cd11760c3c70b408382161e1c44988bd000e231445880570146020c6db8457084e22ec1878b5a817302e4180c4711195046e50588c48173046c45c8007118a171c2e680b9118618c41808cc1116e2a7416043018172230c31885cd000e23142e388b100ae156477891cb07d2190445a88b709ea3fcc2f187d71de6463412340b9823622e400388c50172224c180813b827622c2180c11b092e02e46a88893058b22e446285c70aa2394c72882a5055222d45ce88b6817323142a8811b1172001c46285c70c823fcc05c88b70536003c18c87b9116a0a945ce400f800e23142e38057001e3ab412040b98172001a08dc4711196001c46285c7058a22c402b85590c1e1b2408d8e5b1169046e003811b09a50b1623888cb0c660b1400388c50b8e) (ReplayFast.packedGroup 6 0x5c3db8f671bae188c0fb85fb214e22341bb411180ea17a42e7900d05fe2f246bc845907fa3b6406b810517be00ac30c818102aa264a06bc0d7021101d603a8133102a0442099c07504720ff422c8143246e10c2088c13302220ff403a842f0472173c2dc85e9129e004c4e58429027225dc01a81b104b20a1473982cd07ee14a427e82b11d1e3b1c6bf86471cbd044611a8239006a01d40888134826701d411c82370b7a0ff40f8802b060e0e240994075847208dc01a81f911fa01d4015831f063a48d411782650c5a0fac29481b109fa096412b82551afe3dec7b48f791d1e397c78180d500fe0f1457a426580ea09940aa8d7884cb07e411b823900ea00ac117831d246a0c7c01a828503630fac29489cd03620312117c1f9046e08e403a802b063a48d418f80350bd20ff422a843b16ae0594246808d10de0fbc25784d7018a3f740d8407583f208e411a803507fa01d422a864d22521ea4910810880eb17a411783fd03f208dc11c802b088209641338265063a0fac15783e700ea241c26b88ba855f17a411783fd03f208dc11c802b088209641338265063a0fac00983e722d207f426b861911762f7c33f426587fa0892117c237047207e447e823500260ff4213814d157507e611c8235006a004c1fe81f1009e0c94025814d10522aea0f8c01307fa158404b8721009a07f20d8c7c11bb234c42d941638a522a420a1c3fd1db1031636f851f159d010627e8f5a806b00d40628041046e08e41f3802a818b010401a8239018a08dc0d888fd02124034304855f1f4609944bb85bd0286173c2af860900260fac0b181f8836332ac01a418389161c520a1c55f1702150a020c0c50abe013c02680471b3e010466e83bf07820e1c0a14041818a013c80680c5006a013c026855f0b7a011c0d8801303fe010400e83fd0306115c527853d0bd211041b8811f003d060e062804d008e367c009855f03fe18242e7862307d6060a0d8c55f002607fc6cf85cf20022bb440a900d0286060e2af860902c718dc27e8f310a523d6a062c55f006a16f40b1801d07fa1c84062816f8a7e1e942a140c5806a35e411a8163090a44a411c82370b7a157c2f480130306124c893900115da3be406281ff043a18da0b1c035047208dc2de855f049e23f42a14133847208d42c0888f026d037691a80dd00e503ce549813a806b04cc22c803501e644a400985cf0c6e1afa099c0f3223100d607991190c5a18245e484bf09822abc2af85e900260ff42e78457006a006408e90b11376149403a81b1169d00d622b80f30c122f2426083fd026606240cd872122be00d2099c62d01e644a45578609179217a400983fd0b9e1b4c39084c10abe26ec29286df163e271408681ff246a34ac45d8a0909f6287a086d16907d63b1c6bf8f03037e003a079c5e90c1203cc2af83fd0b9e253c3698101808e264a079c6091792047441a8aaf08b2173c1fe86091792040408e84c10abe17a400980f304ee417c4dd40f38c120b5c317403583d6001c53991ca805f00bc01a8814805f04742f4802f08b23742017c019004e043403a8977216204741fe85cf0bd20404142843d159616b401784df01e62c7c4578e77160e3a0473184c5126903ce00986370745014e06b816101221254096811d0bd208e413b8d79006a04cc313810d15922eac18484fd01e60bc4003800f00a6237a099c0350bd2035c6bc8133043a2b2427e816e826700d406b812d1af2043427e8f8309fa0bc4003892d00ae2102086c013004a3b0c2b0841e81230584248813322be0f4405f89af006a25b42f480910b9a11646204091803200d403982851272262c7ad4035935e115c06b85e908120474222845f08b60d6c1b08447006a120411c8285223a3d6c152898b021a0b446f140358bd2102408e844502c626bc1b0835b06c642c4184867b03e211ec248845f088e05840128035019a08bc04881b9159500d608e8239003200942f480bd057209dc0da820f006a0ef42d884ff0a8e15748e080f314e108be23d849108be058408e8239004a17a40668091037206c60d88276812304b4048822f09723f82117ca3f000e0bc402b8be70d92408c30740918026158404881fc83e317a4204811d088a05848af813283630b6c200416f80ae3b1a0b1c457135d035e08e85e901ae3742080c11d047200942f481011d6d035e15780d6821b1e6445740d7823a009c2f489411ba100ce028804306e1006e00d81f101ae305c0c680170ae200cc0a682b4806710c41908adc8037035c0b7816301ae44c460b833b0ae207d4117818d003600a40c281b11f7601d405d80bf021a0e4c1728ba50a8600cc215416f982e0cec2b881f5002e06340f880d702de0ad60ef8dfe84a330046018622845f06ec0de801b1d6507c60f8801b004a3eec05d82e683e3305c0c6918105c9058e21880450805035e60b818d05ca035c14f822e81af305c0c682e5174a0b5460b818d05de18d40d082e5054a07c40b18b6301ae140478f40d78676094466e83fd01ae2c6c4c580f284a3387c78f4163831a305c1728163045f33ac8c041638342063460b82e5054a0bbc31a80fd002e058c00382b515f9058e60b818d03420b9415281f102c603f400b8251150615541808af71ffe08bc0958ad88603120c90e425181fa068400b85db06022fa452d900304a2)) (q (ReplayFast.packedGroup 6 0x1361fe842f00de29d400e8027008a44a400a89750b9e01342f289a502c2405c4aa812b092a032c9188470809b0114894806f14ea35e400a86df07d60132037d15d07fa10bc02284850659014e4578b6314f5013629482811eb5011600a89ed009a2d8c0268045102a0c241e1404d808a337400a8965127a17542a984ff16ed011622b801507fa17844f14043805200be2af84c102dd00561fe803500ea00540178cdd08ae205418e80430c160e6403785e9088201442f4811d028609741374043802a173c01788150bd20ff4206402f8b9e0ff42f4803500ea0054017811100861b7c29287f71799010e1f38228805f005408883fd005e367c028804d00861c841f58529008100be1fe85cf005e17a4643801480830ac409d402f802a044401a85e907fa16d4017804500a6417c217402f802a0ff43fb85ad005e417c12d8fe3085d00be00a83fd006a01d4088802f004e1fdc014860b0b6a184c2f4801309e61df486a81fb225210bc6c9827503022692017c3fd1dea16d42e7804100a6292c855802f08aa2d0c03940538c1616d42f480bf0cd216b4022825b04be0e6a022c52909dd01062da85e907fa25dc2178429005e02fc57885ad20be07cc277402f8c1617a452590ab0f4e34e44d287f70301005600a8045102a0c741fe8b03173e041402081110bd2173c015802f20260a1430989950b5900be1fe801508ae47fc020811100ea17a433e8035002a33740228815063a2e7c0178041022201d408f85e900260a1453080531e4e05140fa85210d6215a49144053942a17c412689070a4213fc0844045802a2e7c22b83fd08523b6406b4041802a2e7c01a802f00ea01045e4801508ae30c48af8045024a36ac9138491152d01161fe85e9002a115c220915f1b39010600a8457006a17a41fe8613085610a476c80d7020a2b8c220875f028500be00a845719ba01d401a83fd0b9e473c4cf811d005e16d4305842b23622d0c0378181203e1d7a017c01508ae0ff48e7811d00ea173c76c8a88802b0ff400a842f026a011400a9129022201d401a85e907fa173c56e8041005e2c7c5628bc909d213f402983eb04be3d6a029c7b108820fdc4968f82805f011402081b3026a00bc56e801300ea00548948111006a0ff42e785610e4229d4015811d018a024412d8d93013201bc274805315d503162b080750026173c2d6911d07460b644fc4041808a04d40178add022201d400a91290bd20ff42e780410e4203142d68acb094d03162b085e9158a0b5c4d884a6812307fc5628f3080830fac27e810d1e6d00be09a8111002a44a41fe802f085e0ed41428040805f00541278013008a01d408885e907fa173c04881ff246a012c062861122e2129c19685f7005d03164ef86228123004c2e78993246a364c04886230b5a094c12d806e812301146c9804b01b248d409a8075002a44a408885e907fa173c3088bc922e2129c196811d076e0264062809101ba058485084ec81bb01d430887b11791024604883da818b139c08040458222149400a9129022201d401a801307fa173c0628561049e1c8453a80dd008a2f241d184c3030a264c0fb87b7076e040479882df029d04061428d2d067d011600a81110dbe0112062c01502221b7c062804580260ff43098bcd085e011406e40c580ea00d42f485cf17922c8c1278015822201d401a85e907fa173c08086130ac22f2406290130266147c261801d05fe25dc1f58561241e16c44f282b122c61b8400a88ba8267031403a81010c262f242b0811107fa173c8b884df1ece263c90784fd07d60ac449a88bb163e2a9c0c98ec6818b04042b0861300ea00d41fe85cf018a45c47b3898f07d604d4276916f15e20ac43b488ba8213065c10240c5806a01d408086130bd204442b0851f02121ea41f5920f018a065c36f851f02ca2bcc58f8775061904262e78ba90a3e483c58f8108818b27340624109832e27143ba8ca90f1e0dfa080c1010212004c0888075006a17a41fe85cf029206945e481330362404c26184df09fa07c488e85a103ed07c612d840f027506c608485e900ea09dc0d28bc916e2004c1fe85cf08820b74311413380ea06945e48109002617a42e780290976101c31181b116e217a403a8013026506c600981a500ea2f2425d80291375069600980dd02222b120a4c5e907fa109c2204109802601d401a85e907fa173c08e8109084e013c06e814305fe0cb43db80d68287182c0c082fd1b6104260a190a5028604d408e8149021225dc08881a507d601020d2c01300ea00d44d0838521be0c5a0a4c075023a40d45b44143826a25dc08e8013022201d401a83fd0b9e041c06e81430292060454480131672037436f83eb0562065c3708f82830316b481a806e8293004c06e8075006a17a42e78993013218fc0e78ba88287047c0959227132504d60888528826726ec16e827680e716b480f8072822335e422c83fd1db2403403a803501ae044430885b50c162f7c099809914a904ce1fe85cf20562d0a088c07507fa173c2f4900d08b23b646bc80d702223e043db81330c3218042208bf516d22f246d5848109ea00d40828a89096203f41848135034a247a09ac74f1b8e23e409a87a10286131c3a287630291050e2b78ac6826b19240a441338026173c08883fd0bd235e47c0900d08b23b6403a80d705fe) (ReplayFast.packedGroup 6 0x2b60498102800300bc0a2809903ae04e403f807b00fa05bc6ce8001015a1c141d38853108e21941859124815b01f484580ad10ae449442540ad8e4601fc8854001814a000405680af016201fc42c886710f208642a9817b0b9231146138fe5180d05be01781490c32024c093816f0792089a0b7c07f00fa05bc44288790a6a1d6c39590e500de02a20b7c09902de05fc0a7887c82ff01fc88587290e164482017c1490c2202641ab802f0301010e0958182805f00bc0a483570c2218640498099008604a4205838f079205fc524404382920d5c04c80430c220d5c0cfcd9d0b9a17847398445189603241ac40438132010c0498123024e3524015402f829218640cf802f011a024c04c812b0246049c582820100860f24555402f8292067c0178027072204dc60589f8805f05240cf8357012602644fc802f0816313c1c9402f811a02640178419024a0e3c2ba8fb2833f05241ab8611013206060cf816f0302048c0958d490731067e2e6807f00fa216444285350eba1d4c36e87a1224a468410c883d0256178c11a8ba8830705bc0c0c07f00f601f41d387052116053c427912510b905be03f807d10a621ac29a8c050eba219436e812b224a211a0a4c2a10b9a03043ab8622826b04d415081310183067c03f807d1832322c32c80c1191d04d6318807f00f601f409a8bef19161a5c06084ac826b04d40f0880d1bae05240b7882c826b04c414d813482df051c6bc41498b92050e03d807d07da15547cd413580f601f43d987bd0ffe1b6435783ec82631d5c6eb410f8262043c096c45d002d043e4458757021e2244098912f0eba1d6c36e812d1042050c0c0885110ee183423a412da25e1d7435e854b101601ec03e8874821f20dc087882100f601f43ab812d052e21443ff86d90d5e04d2096c10f104204b430481310c6a188a096c07b00fa173c41b88771116060435d81e4821f05243fa81310c6a01ec03e829d16a6157c43b81810db6050c428816f1fee2fb441b812d021e03fc5fe416f8fea01fc03d887f21ca1cb4346816e830305243fa807b0d1605be87a8836829304c403e814902de20dc0c0889108da222c2d3855103060a344284183885a157c15b4181906e0524152807f00fa222c897875d0dba1ffc42882b31086176c689416f90162084445807d0d6e20da0a4c837026201f40a4885102de202c445850f032606042998890830311b42d58b6882df0524428807b00fa2084405818f03ba08ac17c414980fa05220a1c7ff106d04c609887d5028620dc43f807f2216120c393872d0e563fcc36e87a30ffe21440b7889122be210c2ed8ae50c520a942b289871042423c405416f80fe2efa0a1c0170fa2050c22c87cc82cb117c00b4143800e01fc872872d0dba005c2238d41221218cc2e680ff0ffe1ef43d68d8b02c904c60a181310eae114a0b2c45f058a1f22098c0170c661734098816502de1164424416f904a01ec658875716a21f9a0b2c5550aa620445ff8846826318cc2e681650eae2d44003807b00fa1ffc36c86db0e161a2c87a9121051a15540984165802e05943ff86d90e16448422c87ff211601f4431828d159a2ffc2aa881c82cb005c22c882c82c7453436c414f80fe01ec03e83a7221e14d20a1c8370b96053c41081630c1e1af40a141638aaa20820a7c5cb029e1c14385908b0ede1ffc428816310da155c44541638e621524448414f8b9601fc03d807d074e21b40a78cef1121053e03e873110a2052614685511115050e03d807d026b0794445413389c62792098c7eb17fe1f92088c5eb00a504362f58054821340a4172410785720aea080c5551465031600390ad03d502fe4bb8053017e0eb422a804d125644a408084a8817f0134029892b225202fc0628101891e1c02062c05312ee0edc22a84a8817f005406280530ac2004c2e783bd1f6202fa062c60d191102fe029804d125636a41314053802a09f405f804d008a031408084271d863db40299071020e3cb409841078952123c0984053809a014a080c0c5009a25dc02940dd8086066a062ce7b1cf201141f580bf008a115473e89fb1a3e0d2c4b340bf802a011402691290506014c1f58e7a80eb135c09d40738132280c938406f802a0ff422c85e10ea235e2026c01507fa25d402684590bc21102026c04d020a041c02280150b9e01cc03a85e508fa01bc7da85ad1c6a040411f817f0f6e259c4aa80c502c501be0098015009a05140398107020a01d423e806f017e243406e81090c1a234c6574109809a041c082847d028a005471a8101047e05fc0fa4101820e041423e85e512ea04ac09188a513a211542138c1281bb425416182931c6902fe5d281fa80eb0134022920f00ea031402280bf027503164bb804d028a01141f5809123f902fe02280750a4e01cc548409181c20fac2b08a0280eb01340a28107002a25d402285cf084e295403a851f02763ed4009844305460ebc07083d108423ec203ac04d00e601bc0a28015008a004c0cb851f0dbe01d4172890d15a101d615281f503f606245d2890d12bd01ce00a828080df01bc00a897508aa01345158b53020a041c36380130abe051461585431552297444d84430f360084247818280df013408281070d8e173c00986bf0abe18240a2801512ea0ff431b8c2b0a86264c554821b06ae030c2f28fc70829)))) (q (q (q (ReplayFast.packedGroup 6 0x2440f291fb0ff10246406807f0c8a439440c851b0d0a01ec3ff90f5102204ac3f240738d6a01ec03e83ed103901be1ce8b1f0001010e021806f00fe01f466f406f800200bc03f807d07061dec342851b0c8a4494427806f110a442c09f887d02561fca037c0430aa2000401782cd121a0e0c3bd8efb10e61d1403e851b224a213c11a898b01822c72017c001005e0e0a02fc51b0d0a01ec3ff807280bb20c43ff884c807301fc02f402f805e01743bd806f012200045b187791f1a1c1c28d807f00f620fc44485d7012e213404a8039054a0f5c04c83a710d100e601c862a812f01f414740958fe21dec3228685000201fc03d883121ea21c45a98b1f11061cc4885887a8123152489b800080e743d43f3406f80022d8c40e85550ef61ad403d807d03c5017e41690e5105d0176017877b05121dec28d88310ffe457c42640439112000403f807d19da0e0a01ccd0b007100de1c18000805f216c013cb630003009c00087b2804f001c2e58142800300043ea802700261f8c31885cd0d7d009e3f18631004e01fc03e802f0eb61cac01b80430a921642021c02700fe01f466f887a805f1f8c318802700fe01f40178535006f01fc43e90e508e621cc24090f6805f01fc03e87230a6a2b34444400180021eb403f802f027e1a0c391910b0d1a009c021887a805f043c3e140278fc61734000810f004e00bc01b8731071a101450d91131786452407c8481004a006442a892f0b921f6c42d856b0bb215443cb4037805e043c42991210aa61c2c02e402f80fa00bc01b813f0d06422c89286890e161a34013807f00f60e9c02188690e622132021c5c7058100de00087ac805f009c2af87e30b9a0004087807b005e1fa442c86311c66211441387ff0db61a2c87a88551efe451a017c0270abe1f8c000896d005e0a643988dd710ce220c2ab87ef0b8e01fc03d876f0c1e1c2c34683a902820c2418980fd224e02a2017c7e3005e29e410c402f80fa449428d80e4804f009c000807f00fa00dc01787f302c6017a017c07f00fa00bc09f86890d061d4c8458535224a213a017c10f00fa211442e8549005d00de01380370085017e000810f00fa1f9c89287e8806f01fc03e85350eba1b7401b810f015d00de03f807d0a6a1d7436e9125006e0862021c7e314f22212013c7e3000225b414c804300be009c0378131110901be03f807d0a6a1d6c38691210f91009e0378549029e009c3f5406f8fe621ac09f90e32241009e03f807d027e1a243468753004d017e021810f10ba053c4294043821e01fc03e804310ba152429a875300bb0ccc4134043880a0a6402185950b1a1f8c000896d0ac2375c03f807d1ac60172021c04309021f8c000896d053215846eb800100fe01f4048805f0a69010e3f1800112da0a642b08dd708fe01bc039804301231fcc442816b027e1a3439f849e80e700044b682990fc615846eb807d0b1a165402e85670da9017600087f3110a04fc346805c80df00044b682990fc615846eb807f00de189425e87f3110a05ac794813e80df11fc02187de80bb183c2a8888880870e243f1800112da0a642b08dd700fe01f42a485351a261ccc152891700863dd43c54043812e15844cb8ef9064e437c587403988de1f6a000c7e3021e04d401c806f0002010c40d883d000e0aac1168d7d100d010e000806f00e600e402e8819107620bc021822d1afa200a02ec09100fe203c02e882281230aac03f910b0d9a2b92021c2ab107500e6000819900860a6c11a8295000201cc048825b024e178c11e860d0b9a061c01c86c700560c143ab85428073010c14d8235052a0004039809104b6183403d807d0072015c6d9403984920294058807f00fa15c404a804b00723b3c6a18f351d3100e600e85cd1f561d5c31185fd0bf6391401c4091846a178c30685cd00fe01ec03e8f0f1b760c1404880951f563c42048c07d00fe3c3c03d8dbb00123c42039c12b008501be021806f0256215a037c8590002204c413807f00bb079c395910a8087000402e80430f6501760008813108a01f402e404380861ef202ec8271a3a063c3fe4043855201f414586d90d5e01ec1f640278a6e163c3074009876244ea000c00100de040c02e80090086000403991fd1816009a039c07d00f62fbc0cf4027826e009c076915d072501760b0804300020f54037400980860004037812307aa02b42e68d8b000204e4052800900f601f402e8dc31b760cd42fe8daf1b4e30546e0405d8042049c0008043015a01bc0bb805d017a1edc8fe89230336084c0398987133101760938001008602b42e68d8b00ba49c40ac804f14d101760938b8700de0eb404883e51a920172056c0ad0c1a010c00085cd0192057c2288103072e312c1f285e322f9040e000807b00fa0f3c6df40c98002010c056835702060e641cb80c91a91040e3dd89870a761d1a056c00100df01ec03f8128808704ac037804300023dd4056807f00f601f41c68dbc815b02b403e8889109e1ebc47c40ad80fe01f4677404380de02b40218102825301f46de410380fa219c10c80a90aa644942e48c768087010c000855f025201bc15081fd230e0532057c8450ffe209a056c07d10a621142a9802f851a209a000c07f00fa052430c802f000204ac09480ad015e216444282190a6a46dc89240af825202b409580990305) (ReplayFast.packedGroup 6 0x33400e8125165500fe018898b0b9a00fc018405f800a017c5f84091806213d4028c5a70b46173427584fe803f00c427a85a70b46007a01dcb1f005d00c6002803b00a200c201dc5cd0a5200ea028c367194900c60068031000a315a018c005178a001464d809100620d7401d403180a202440028375193200c41a084d1000a0bcc04a81bf18d6138c65383cd06721bfc32d80b4812b00c41a084d1000a035432886f520ba0ce404a83cd18d6138c65340d58682001405ac6a1187102ae0028ca2812b05d405a40918b9a02442948ce4812300145e2813b000a0d2c64d4065882627ba028d0bd00770014652400d8076412c006401f89de4112006c005194a173400f8521216200341b380050c3e185c1428051206a0baa028c5a9239d003609d8fcf001900ee02880050c3e173c30e819907ce0cc41db81fa803f0014649400d822a00340f68bd2801b0d141a68bce800b00ec26885cd024209240068091003e019405584370a520d041b083671892035404a800518f6320463c83cb218902560558065012a048400685cd0b4e00ec0488dc90a520d9c109861f0b9e318c863915f156e4292055c065003e0254090800d0b46038c048811d023e0924166803b09a2169c2e685cf0c3a16a46e48dcb04260f642948341023204a420980ab17f2476c46d802f167a2c7a055c4130b9e00c40558c3517f631d4085815302722df2055c175037e001405580d5197e310a094cc4d18fe330c63280d5041204d208cc21d0331019600685a30076169c277401f801a168c01d85a709de0194090800d0b46024408f803b0b4e17342d48dc91b96084c1ec85292406003401d81210122047408f85cf17ba104c5dc88db003e0dc2032c5cd00ca14a41b38bd881c7048404a82b305b6024408e800d0076169c2d180e3023213ba071c5cd0b9e32e48c4810b23b600bc63680e282330484048811f001a00ec21b8119003e464a08cc09505b60d9c65a4091801a048404a803b0b4616ac13982db2079003604884f5007604840d9820f03421734006825f023e04740178007001e05040c9805702522c7c5c38528801b00ec04884e30242092426885cd0b52473c006813f02862ef45f28bd302a204620a1c5cd06da14a2006c09109ea06842e6800d028300bc00784b707050036006813f8076024427181210492025426885cd187a310c6298c1105b630fc0ab81198a520d04227400d8076024427180950b9a035408c8c1d184a30bc16d83cd183e054c10685290682003208cc0d50062024409082490b9a054408c8fd30cae38540344091824206841248095059a17342e7809105b6097c8258cc718a230b40a9802f000e003c08c838320d61e0434986a5038e07240c981711b9a39544a440918b9a024465d41238b9a06641224121824604845b1813f163e17343db8281025104fe04a8b630076169c2d581890d8237242b2814116ea04fc1528a8105f20ab454641418b4e13d4683413f96c616ac5ba8841054a0be45188ad6824317340174095828a05040a1861d0c3e302c2e6827d0076169c2d185a50b52084481d8901014e372409f897b088a025409041458b9a050413e8cad028616ac5b481cc8287302c2e6827d033231640c8826b22fa0aac65641418b4616ac2e681410422083c5304141a07617341428cb4827f173429484fd050a32ea00fc5a70b46007c279403b8b9a148401d41298c3e185c2e7861d2436042c128403b8b9a13fc01d81290282086c2d3861d155a04fa0a0c5cd187500ee2e684ff025200ec2d38e9b169604fe2e681970eea33a2094c5a70252187452e8aac826b05d40df81a720b104c62b38bb08253262c0cb8ce90ad6159c4ae8bb0824f238c5fc41238b9a0664140805718b1044652e8c2a80df1834037823c812709c475c408d811a024c5ce8b350579043e2e58eec804f120c0134103938223e2080ce5501fe2be450c8e4b174d03e6003837b137103de1c1877b201601645f38b1881eb0a242aa8a5881db113456f40e580f2446a02ec05d1b89038e14f8a568193408c39e40c18a120c6400340b1938e44a470f40af8bd62612056c6990f11029614d88fe80e70654039409b968e27d424e8a94812f3ffc2cf821e80b3154408040018002016204ac0951eb603dc07a8cb509b9025627a8b370123262c017407f802a11a203ecd19037101ee3e3809a80e715641f4406f8536375a02fcc5703b2321202ecf0703b23a72021cb3f1e7500e64c582d0806f0264561402f92ca001c24e88ca804f2da415282d301c5000600080270ef60e0a013c037000e00bc28d87ff004e402c02180391022017465980351071017628d87ff005e01740c987fa8073146c35a807b00fa079402e402f807200bc00082cd021900e601787850dd6402c021803916162dbc02182990e620624123824101fa08ac748915d070100e6013802f00020b3408840278072009c438403980de01cc322900b0d0a01fc03d90e5012a062404b805f007243d412387d90fd9017e0c4809100861cc41c6851b20161d14000824100be01742ce8b391316132a04bc07f0c8a439428d868500f6219441587ff21ea211c09587ea812b000458f807f0c8a439404a802710f5025602187310122017c04c82a119ad0246144883080e71ad403d80730122205c8fd8800812301cc35a807b00fa)) (q (ReplayFast.packedGroup 6 0x340a0855d003a40dc2b291030ef23e345b1867713c2120471c83fb1fea006a006c0590bd601540a08149001a2db40a0400d8282003400e8b63004e15740558cdd0a022d8c00e802702820c6c2f28059001e440c3bc8f8d0a2e01fc57c800700ce299203fc01b1a523fd415285650d720292006cb63003a009c66e81410aba02ac14b80590972171400681b70242341c6e484f50645016658f814109720164113829916c600740138609071601fc550806d114a0b2203fc14100b218242f5807f011e02648fe863705be0f5a03fc14100b21cc400d84b916c600745f985650532003407a8d0709ea1444241895a80b3050400e8b6300fe2fcc2b2800f0a2e182458f806d06fa1de47c680591c7214447fa848113e6006a07ac4b9036e15dc5a5407f803a2d8c49b8059801e01642b2851716e901665f981408087171413f8640803b2c7c0a0801d0086016407a807f027503d62ae8aa1024e229a03fc383003a08d403f80430282182402c806d01ea2d8c04d813f156503d64c5844d01c901665b18141003a08d4021807f0aba08ac1c1877b201618242f58055017e332402c80f70486335407f829080ff010c00e8239046e16fc22a82248087007411c8237046a0e0c3bc8f8d0ef6191480590af028212e42e28b1f0aba010c0608fe115f60e3400d864108c2059c02c80f5064e376a021cb1f003a053c00a813b047208d42df898b02822d8c2f5896900862f0c07c8bb70035010e2f58529028218240478637028215744c58609001e17ac03f82f51ebe360c12b80790085053e4c58b6319ba14040724149897202f40638b0c803b050425c86091c6a00720a2c3f9028704ac00d4141950a2d8c4b1413f96ce2c92081c37d0ef6402c0818b1e826b1204094c3fb0035049e1f1838b0775049623f801a82472bfc3878b5c8243269c4be403b83b6184c14f81f703b60a7c53380990ae2182401d869e823b43540a6403b8c1646c45a44037825a00dc01d406d8ac201b205bc13b1d8202dc2cb41198b961d9a08ac93306e204ea081cb7917cd0016002820681db001437e40e3800a1afa06ac0050871033e0028b08819b001416b40bf800a270a05bc005019d02d600285d0816300146c540af800a3622055c0050e39028600289aa812b00147c04091800a3a92047c0051f4902260028d02810f00143e54079800a3cc2036c0051fad0196002901280c3001417f405f800a3f1a02dc0050c45014e00285c080a300142f48a130b8100fe5b18027807e009c0048ae0809b001477a8bc6804f009c01f810c804f00fc2f58051027601340048a81004e2b5c5b38061017e2be2013c0090ba6263448685eb00a60ff405f89190e622c2c77a8af900362294013404d809a014601f813b138e440c3c289090e1e24a201fc13b007e01445b189c70ba62c4c7cb4051800e2d8c2f5813b00a202c448480fd09fa05a2028c051000e273c5b1890880a304ec5b1803f00a2006c70f83f501122992028cb63000e27dc70f80511a122422028cb1f01fa2d8c01f8051035624244c5858680a32d8c4fb8e1f00a21de488140518bd60bc41188908807f2c7c02d8b6300a2001c09d8e1f12b60fd400d8b630ba600fc1ff85150e72056c240911312c500fe5b1921b00ca440c3bd900b0e2200fc36b801b1316017a032cb6315f226e4402808680bf174c07684050e72056c24091130205016e0288b630bd6387c27e8529015e01342344037800a11b431a829d0ac200dc7d280991682268418191b880a3262c31a8b1f003e01441be877b0a36428c0f54051940e0014236403f956647445774039811a1eea018c5ff1799006e003801b001d0096188813a803f0014660401d80f2332200dc49d12a500362608025047606a471f400996c624a400485d706de496c02d85650dce42bc7c48481088e13d42f58ce709fd002615585d700da17ba002c005001a111c2d185a90881001600485a7003e00c401c85a30b9a001430e836b0a4213cc19d801d001a111c30f8571078207fc02a801b163e097c0914039801a007c004861f0c2e17342e7861d011e3a1c27f8064803b00c400f80090b9a0d941af8e87003900c62e68fcf09fa002401889fb001a187c30b861d00c900c600f85cd1f9e3a1c36f8ce0801b173401c8529007200c400f80090b4e168c2e6836d0a4213cc0068cb88073001401c8ca300120da4670801f00a100e600f80090c3e185c2e685cf0c3a00e491a8e870dbe33a46708da113de053445540398b9a13f467240318156108c00f80090b9a00c4743801d01be128c82640318286002200fc0090c3a187c00f89b70331007e018801f0012001430f85cd0c3a00e41b4857103fe238c63140398072104c00f8009000a187c2e6861d18ca238c2b881fe8073002430f85cf011e1874002861f007207fc00f85cd024d00c600f8009000a187c2e685cf0c3a1fdc91a816d03fe0b440188126803f007c24085651316144200fc01f0b9e002430f80b6807315c4004401f8012168c2d4801f00720da421d40398062007c00490bf06da30242e685cf00723382018c5cf0215007e00f85a30b5210ec2e685cf08d1007e0048617095a3b04255401d89fe3382006c25f050100260028ca10062173427e800d000a187c30e81f7003e024410b83d3001a18747d0803f00be036c0508d6b0012) (ReplayFast.packedGroup 6 0x151c00b801d0bfe0064319805b007d00c60048017088e025c003401d801200743198034804b009490d401d801e037c00480310012361407080b701b600248f7801d002e111c00a810b05d9036e0038193003a036a081c86f0011038600491ef09ea002400385cb227a151c22940319b0a007400a810b1be632443fb803081bf0074003849d01b7005490d40cd80ae37ca05bc00910de02dc1d9801d002a285c09740b780120ecc1f5801d0c6602dc06f83f30196036c1778b7f019a47b206dc29d1621033600480df07e60f3c1f58579165a1f4c56940b780120ecc1f58633016e2b4c14e856116fe09e469040b78012033431987b5174a00248f784f5003a001c00a8017021602dc018903700ae486c8f090c8819b002406683b30c66036c2f18b7f0c42280c070810881b700243198602819b0ecc00e8d6b01b63edc836403780aa102469e401d8226033400a8329003a00dc08980cd020500760048633053e0ba417782112032002408980cd053e18cc1778a9b002a0072081c3eb002a027c7a140cd801218cc06680b1053e00ec17482ef04220a940038223020603f427081ea819b04b4004403b801218cc01d808e813b00548d44021813a008203cc16500d500fe004801923da0054066807908a6044c007811d120a01ac01f411d8012006403c801502163804088411382ca0022088c19900ae37c200cc00902ca002430a860d23da04445e680190076073c5ea80a517a2281452a4019802a042c00c4111801218cc8b4895900ed006600c8bba80a301447a5410d919e06544844107821637a2072cd5d1e8a03947a641059b96044c8e7405b853e016a081c29f13f9035e20f817d13f101467ad80d71ab500c60188e06809b098400340439a0a389c06b8e1a802b00246bc85e108b20eac0838103001240340218105009e116400b801507fa013408e8945033a1b1c1108197001a015c754404d800e002422c8017002a0134110805703323a9a026c009201a0054026819903a2015c5e0404d824217a41fe8015009a040c004900d0086043422c80170442015c74e85fb00a2016c4a2811082430ff400a810300124034021845901fa186c5ef8051128a148c66e8ae900ae320a088c52319ba158a083c3fd0012403422c8103020e12c408e80430222001a08ec5e909ea1e34300861100a10446083859d020603f412186c50e92041c25a8009201a0c240818015021a408c4eb84ce820f041c003410d820a013c22c85130d8e2c2c125831d0a8618645294107820603f43aa800e820735e400441018866045207cc06b0b1503de11a80d98dd6106a05fc4b916d5027e42f893a806333fc0728e088023192c0088030807f3c9415681ea806304b40ef401983be463400b85ad00d600c2008c0fd01ee00dc31a829f007e2b0c25680db05c2116c22e90850022457c07c80bf0772027c00c80d881f32b0c91a8ac480230a7c31a8281086a414c00840f781fa002422e829f0c6a03dc1758ac3137e058431a871917ae02fc4b780191286005c769905a81ef2b0c4df80db0c6a1c64083818d1285036602a80f680230bbc02d80d903de004207bc045024901a61a0806881eb0d0419b40e786820cf2072c347027503761a5813a81af0d3409d40b386a204ea055c349027502961a2813a811b0d4c09d407f868604ea036c449027501ae28c813a80b311ac24a405588d604da00dc38d00350116202801a8087013c06b4005800a363a01fc15f158100d62f08c28800b0854002402f89020152013d23509f1008667d81c31bdd007654f813a80130024017400d8ad604c2004c009003a05040068035004e0034007851706fa1de47c690af00422d8c2e2804322462e0c1368b3a804f0a8404c87b7004e047201ac00d001e145c1be87791f1a0074010800902822d8c01b8b1f000e040c59782190ad636b47fa8134804f157c26084190222030a010c035001200342f58027007e14840108045044241d47d9819900120a6c0a0800f163e061c05a8cdd05f60b8c03589dd1a5901160068009004e00842f58521007e003c0cc82811ee500860dd8d8f004100fe0a0855f001204e4006800f0bd613fc290812b06fa1e04352803f168a01148fe80b301b901160c481d70a56086c0f481c70396293416d89571e2500fe2f5800d09fe2d8c1be87850a42009c007827d024615ac7b18e9b0991009e0a080270aba2c7a013c141001a0024013829b22be011201ac009053600340a0803f22be00d42af8045825600e40468f2721620f945568e9b189e40ec1e48b89164100d601f8027a2be0432004c007003a00340078b63006a175402c802700122b8457f80450a0e207c3c28ccd15ae1bac5b24045801a003c5b1823315fd009e0a0801d16c600d401380450c120164003800d0bd613fc0b48725131a2bbc2a9810100da2b9a02ccb63003a00d4013804501cd00d658f8141003a00d44c5800d0bd6148402c844701c901665b1921b021600740a086090bd638ac706850100da0a1202ac483025100760068b63003a28cc8e28ac6803b043402b800f0a2e00345b18841146200748e28a3d22be290a00ecaff22be2cba006cb1f16c6007401380590bd600341f1845b137e0152006c00d0282157402c8b63003a009c81b856519ba003c03f80a50896262471c8b74814b2d8c5ac8a5880ff))) (q (q (ReplayFast.packedGroup 6 0x10e3d086490b110106007811b005e258201ec0b1004900e603f80dd004a3c640388d4680630dac012402f809e020a015c5410a8a18642d7804280533084099821700d206140618619008500860338ce31f6e110a006c00d1ab202cc7a0400d80fe03746ab40018002000c4a58001001a00940238003241e0102006c0030002483c4a581148003003c00a8003004a000475080e101d60192000c0211a9a0004015800300420094014804f01b601247d98d81156a01540858d2f007202e400640299a7600bc55a8d2e800300ac001802100de2ad46978031009e009455a8d2f1bba042c0e7803100f634ec6a68049011e28046b7803d03ae036c05b8175027201541248fb3015636046b38029041633d469280d302a60214330865d0d3600042b681ac80df00ac001802500aa1e540348ea101d603bc04e827680cb01f46e8402b800600ac3ca80bd002a3a848d480f1037203ac03e91ce8057000c01080151a9a01bc0278065041e417c015809b0c32186c02480df03f900ae037905f1a5e042c02b82a1004a095c02781cf00560dca037c20f235206e2004c06f00110046008831481c3004454c40df8022240206dc011189d03463c68008816f004460540b1802210fa056c01114f502ae00885f08153004435840a580223a6a050c467001102760088a1481370024008855a812b153c004408d9a9e0022045d1ab0011020e5ed800880fb117c004407b8bf6002203cc631001101a62f1800880cf178400440658bbe0022031c011058d017e008892880b7004444e404f8a3a0022024c0110441011e2ff80088087181400440218006018c07480430042003c02380110012009454c8ab5012a11942128378808f00c474a81c31d8d00a600480470bc637748ed88a713790086004804301d2018c00180250092083c01080a1037210948d4846506f1008600180210012186c5f18147021500860218003009200a401280e900c6002412b802100570024008820f120208840d985e3009e018401590b1057e34340fe40499e6e003c0e2905f1d45010e00480030a3a010c024905f00b63a8c02b815503e9016e107809d0371012600480250bfe012477f8063084a3bbc00a810102163c047358139145d01260048011004a003c76a822118fa17d427a80e9012a3a5400a810b0cd62fac0454043800e003c0df802501d2000c36884f51722002400884f50bf601242c58b1700862cca024c00909ea16242b2851d1f0e091c80586e5059e0a94006856b14d628d44c38b2e80873374047810a805b019403e402188be0de2001ce0300b6000c3368d048007016c02481e90006010c01680d100d2004400480430042016c1f3851d1d3638a48d28dfb009237f40bc81e90006313c0eb86510ca61aa432f81d5069e1dcc29584871c45016e6fa800f1c0600240088043004201240eb851d000e3a6c0c98e29001a14ac2af90151bf606fc68286b11c36084426c8dfd1c1e2d7415580ac809300441108e02804300240088e27008600940078e031532119c6f386431816313c110850f14f629a48ae877f2166012401040438012010c71382ed1c36037468281d10012010c71382ed1c2601fc70d404389ea386c02180ab014a38948198e1280ab004413d4051802626ca01fc013114500d6304808e8067459c0a14031805e3c0c0e28d3b214e118a017c1c1037e35fc8538f368053004413d8025801200940148eb100621474003800f032600d2014c009004a00bc0048025216206640eb845f007e3d647a580330886353c1e5819b02ba01140b9817d00aa3c4400582870052080c0e986ad20f603d407382f709b23d4c62a8f5c807f0024012845f10de17841ab8f530332075c0128cb71e9600cc1e282f7033603d40b9817d00be1bdc788800b08f2420410191d6807700444a8807a806b00444b08f1d0ad63a6c7ae403180623d6c07d800e80630024012802f8a3a2cda012c0251eae3d2c06e807f1ab62b747a14025801221bc0088e7b002a00c4705802f065600d40128f42806b0054008800f000e324453d81931d6100be01a9033006a01440048015196e17e4017808f065100d60048015006232dc7a1803b1ab602347ad85f9006900ee91a852f013d00d6017808f013d00c6579920f01e500be008818a805300a448b401d8aa603e200cc06b0cd5004e008804d003200745778013054a2b5411a8b691566296490d8394802700440048f751566026c16786e50dc61ba43758f8d0e7600c45cb86090f72441c2a38a590026375c054816b005e127a018ca7f0b1a454a017c02f16f63dd43ac401d8022026c155925b15460b3c5cb86e90e7600c4054816b003900c6008800901360aac16786e50a361bac3188ab31eea019c5c6875914b22c9400f8b7a803b0024008860901360aac0a58b9509721784241804500a612841158447020900660268a0e802f004c07140118022005402689488023005c00880070032003c00a80ff1142486c189850f0106125a00bc0090022001c539800f002e24f4199864900f22a1a00bc009002a004400b816510bd005e0048007001e064c8e581eb0a1e005c22384cf0e961c5c0a284168023006400e80350012003c00a8011000e18cc02b91cb03d602c401840358032001c0078015007600c624e921a803b00542a88b130076486a00cc0310012) (ReplayFast.packedGroup 5 0x7c003800901fe00840858f75001e127402f8003015a37ac6f0908300d603ec05b898102920f7400040098012003a010c01f000e29cc012802100b6043c44c4021802a29cc7ba800700420b2a012c01514e6007c7ba800700d2003c00480ff0596027c24e80a100be04f44ad40098012001a010c0ff012e1044320918f0e26242420e8902803f005401f401ba1da0362002c07b00090046023800480131274454400382160024002804900aa001c00d8a731b8e07ac14c8011000500260098009001e001c00d8a731df6045c16587630146027c04a915b12c1006e03c801f03d61ddc062400982160442002c103002a003c0038005093a006a002c005007a00941f591fd0092002200dc10b015a28a2006c0070017003c24e805e8013066402b8e9c800b01f404586190c36002c01880050012035c06d90b3014d00260248009001a00e478d400d80923c7a004c08b0c2200140058067005e02240228103006206ec6c78087002a3dd430c80d1184216ec29f90230c823fcc0608483037a032c02c80491e410016018800b0116186c308861901a2019c4d78009001a0084017802901da468c2dd85bf035e001400d4021801a009c0cc8020804f148c0684021801a002c045861101a2040c27184df004a008413482670037035402b8092801b0024005808b0c361864068801b009e0034054833b004d006e8d1803a801b00c4005800d01b6189c03a400d801a0054045861919220ca427c83b700490026005808b0c361864107804301ae11dc045861b00163c9c133821500621844033800900a6035401b8044801336ac2dd808b0c36002c23b8267042e083c0da80cb017a26bc308801500ce0664004811500c2236c016804b00ba05348cc80cc801300547ba80310206016400581a101a213d41f8800901921a8c0078057038d002600d802a800b0854002902100c6011401d80091ec100c6018804100ce15f43a140318176031c00580d10206005401881bc808302ec063800b01161844068810300ce005408f8091006306dc0279145076601dc079400b81a20104018800b008200bc06884f500ca2584003856b02310196007800b01a213d4187400b8016003c483808b0c360194081801514e601bc04c8ab680df15440568e6e80cb00540208f75005e002c06884f50332241c4e9873d0ec6126c4f38a1d00e62752020c0410086003600680e48087040c045861901a20a9c012404195ba002c00a8c910101002e081803d008200547ba80d109ea15ac3b3800f008203442a8805f0aa2002c0d1810300ce3a7c15282a900862be43b68218808715ac27a80431abe120424180450119)) (q (ReplayFast.packedGroup 3 0xc0064011802a001c006804d00a203fc008816b0007000c4ad4011802a001c02880ff000200440834013809a017c02680131152001c268801d001e15ac00280fb0232260401a8a728027005409c810b0026001c07f804d09a2000c0568de1014a15ac6f6401d8ad6000427a804d000e172c59388de800b0014000401b8a460002005c04f0003001c005801b002a0074000915d156a1eda00dc01500023dd40038b13093207ac14d810f0c82183c7f980f7021a006a00eca73000e003c00e802300bd007600a800f00ce29cc0008f75000e00543b7878b0a5a1274324872303d624f44a4801d006602844ad4001802a) (q (ReplayFast.packedGroup 2 0x13d400385cb11be02fc4b1400981fa457449e4005809a000400784f50006001c00685cb00320e5400885cb1a3600240028b8480130a8400489ad002a2cc2008c5cb14a2346c53680110b32290a002c005002d005600280ce8023001405a4009800a02ba001c009002a0134028801100da0054028800701fe) (ReplayFast.packedGroup 1 0x800b0026003c08d896080030014026801b001e000c00385cb00320024000800709ea172c68d893d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29452 : (runProg 6 (evenMask 217) (s29452,get4 s29452 0) p29452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h40 h46 h56 h63 h64 h76 h77 h80 h84 h85 h90 h99 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4151 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3118,(R (R Z7121 u24 24) u99 99),Z3118,Z3118⟩⟩,⟨⟨Z247,(R Z4650 u114 114),Z247,Z247⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5321 u90 90) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6438,Z2401,Z2401⟩,⟨Z3430,(R (R Z7451 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4801 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5495 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2672 56),Z6740,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3656,(R Z7624 u40 40),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z4941 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6877 u40 40),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3862,(R Z7844 u40 40),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5183 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2164,Z6200,Z2164,Z2164⟩,⟨(R u126 Z3208 126),(R Z7156 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4740 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u126 Z1546 126),(R Z5355 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6514 u24 24) u40 40),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7515 u24 24) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4824 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6785 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3732,(R (R Z7694 u24 24) u28 28),Z3732,Z3732⟩⟩,⟨⟨Z917,Z4984,Z917,Z917⟩,⟨Z1934,(R Z5824 u114 114),Z1934,Z1934⟩,⟨(R (R u57 Z2948 57) u61 61),Z6898,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5220,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6316 u80 80),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3323,(R Z7248 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1600,(R Z5398 u90 90),Z1600,Z1600⟩,⟨(R u121 Z2551 121),(R Z6584 u40 40),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7550 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R Z4855 u12 12) u76 76),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R Z2769 u85 85),(R (R Z6819 u28 28) u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3769,(R (R Z7741 u28 28) u99 99),Z3769,Z3769⟩⟩,⟨⟨Z974,(R Z5043 u114 114),Z974,Z974⟩,⟨(R Z1976 u110 110),Z5976,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2964 121),(R Z6978 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4506,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1376,Z5288,Z1376,Z1376⟩,⟨Z2279,(R Z6376 u99 99),Z2279,Z2279⟩,⟨Z3375,Z7290,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4780 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1643,(R Z5437 u114 114),Z1643,Z1643⟩,⟨Z2644,(R Z6682 u40 40),Z2644,Z2644⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1858,(R Z5641 u114 114),Z1858,Z1858⟩,⟨(R u126 Z2818 126),(R Z6846 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3826,(R Z7765 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R Z1099 u24 24),(R (R Z5080 u84 84) u90 90),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7071 u24 24) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4182 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),(R Z5146 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6150 u40 40),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7130 u28 28) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z270,(R Z4679 u114 114),Z270,Z270⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z5330 u90 90),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R Z6460 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3455,(R (R (R Z7469 u40 40) u80 80) u99 99),Z3455,Z3455⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4807 u12 12) u76 76) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨Z2676,Z6745,Z2676,Z2676⟩,⟨Z3674,(R (R (R Z7636 u24 24) u85 85) u99 99),Z3674,Z3674⟩⟩,⟨⟨Z864,(R Z4950 u90 90),Z864,Z864⟩,⟨Z1902,Z5748,Z1902,Z1902⟩,⟨(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R Z6886 u80 80),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4267 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2183 u110 110),Z6212,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7166 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u63 Z1557 63),(R Z5366 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6532 u24 24),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3517,(R Z7521 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R u77 Z632 77),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R Z1759 u114 114),(R Z5566 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6791 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3738,(R Z7708 u24 24),Z3738,Z3738⟩⟩,⟨⟨Z940,Z5000,Z940,Z940⟩,⟨(R Z1949 u46 46),(R Z5839 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2952 121),(R Z6907 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4383,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2253,(R (R Z6330 u40 40) u80 80),Z2253,Z2253⟩,⟨Z3335,(R Z7253 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1604 u127 127),(R (R Z5404 u90 90) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2582,Z6600,Z2582,Z2582⟩,⟨Z3570,Z7563,Z3570,Z3570⟩⟩,⟨⟨(R u77 Z686 77),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6831 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3780,(R Z7747 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z5058 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6985 u24 24) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4531 u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨(R Z2294 u76 76),(R Z6404 u85 85),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,(R (R Z7416 u80 80) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1655 u80 80),Z5462,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2657,Z6710,Z2657,Z2657⟩,⟨Z3618,(R Z7595 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z772,(R (R Z4896 u12 12) u76 76),Z772,Z772⟩,⟨Z1862,Z5670,Z1862,Z1862⟩,⟨(R u56 Z2828 56),Z6852,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3830,(R Z7789 u40 40),Z3830,Z3830⟩⟩,⟨⟨Z1114,(R (R Z5084 u84 84) u90 90),Z1114,Z1114⟩,⟨Z2074,Z6030,Z2074,Z2074⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7078 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1163 71),(R Z5153 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,(R Z6174 u80 80),Z2138,Z2138⟩,⟨(R u126 Z3195 126),(R Z7145 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z289,Z4715,Z289,Z289⟩,⟨(R u77 Z1476 77),(R Z5340 u90 90),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u107 Z2438 107),(R Z6492 u85 85),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3470,(R Z7490 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4814 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1726,(R Z5515 u114 114),Z1726,Z1726⟩,⟨Z2680,(R Z6754 u28 28),Z2680,Z2680⟩,⟨Z3708,(R (R (R Z7647 u28 28) u40 40) u85 85),Z3708,Z3708⟩⟩,⟨⟨Z877,Z4968,Z877,Z877⟩,⟨Z1914,Z5769,Z1914,Z1914⟩,⟨(R u57 Z2936 57),(R Z6890 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4291 u90 90) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),(R Z5201 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u110 110),Z6232,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3302 126),(R (R Z7195 u80 80) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1574,(R Z5375 u90 90),Z1574,Z1574⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩,⟨Z3524,(R (R Z7526 u28 28) u40 40),Z3524,Z3524⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z4839 u12 12) u76 76),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R Z1763 u114 114),(R Z5573 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2740 u61 61),Z6805,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3756,(R (R Z7715 u24 24) u99 99),Z3756,Z3756⟩⟩,⟨⟨Z956,Z5014,Z956,Z956⟩,⟨Z1954,(R Z5853 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R (R Z6939 u80 80) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),(R Z5262 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6342 u80 80),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3351,Z7268,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4770 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5420,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6632 u99 99),Z2613,Z2613⟩,⟨Z3579,(R (R Z7578 u24 24) u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4876 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,Z5627,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6837 u24 24),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3789,(R (R Z7753 u28 28) u99 99),Z3789,Z3789⟩⟩,⟨⟨Z1038,(R Z5066 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2012 71),Z6000,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R (R Z6994 u28 28) u99 99),Z3018,Z3018⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4567 u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1390,Z5308,Z1390,Z1390⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z6410 u28 28),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨Z3390,(R (R (R Z7437 u24 24) u80 80) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z5469,Z1659,Z1659⟩,⟨(R Z2664 u99 99),Z6723,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3633,Z7609,Z3633,Z3633⟩⟩,⟨⟨(R Z783 u12 12),(R Z4908 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1866 u99 99),(R Z5694 u114 114),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2837,Z6859,Z2837,Z2837⟩,⟨Z3835,(R Z7810 u40 40),Z3835,Z3835⟩⟩,⟨⟨Z1119,(R Z5108 u84 84),Z1119,Z1119⟩,⟨(R Z2080 u120 120),(R Z6058 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7084 u24 24),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4223,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u46 46),(R Z6188 u85 85),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3201 126),Z7150,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z293,(R (R Z4736 u12 12) u76 76),Z293,Z293⟩,⟨(R u126 Z1535 126),(R (R Z5346 u90 90) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,(R Z6502 u24 24),Z2461,Z2461⟩,⟨Z3500,(R Z7506 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4819 u12 12) u76 76),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1736,Z5525,Z1736,Z1736⟩,⟨(R u56 Z2685 56),Z6760,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3715,(R (R Z7689 u24 24) u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4975,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1922 u69 69),(R Z5777 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2941 57),(R Z6894 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4315,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),Z5210,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),(R (R Z6306 u24 24) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z7219,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1584,(R (R Z5391 u90 90) u114 114),Z1584,Z1584⟩,⟨(R u121 Z2544 121),(R Z6554 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,(R Z7530 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z652,(R (R Z4847 u12 12) u76 76),Z652,Z652⟩,⟨Z1788,Z5594,Z1788,Z1788⟩,⟨Z2748,(R Z6811 u99 99),Z2748,Z2748⟩,⟨Z3760,(R Z7727 u24 24),Z3760,Z3760⟩⟩,⟨⟨(R Z966 u84 84),(R Z5036 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R u121 Z2960 121),(R Z6961 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1370,(R Z5271 u114 114),Z1370,Z1370⟩,⟨(R u107 Z2271 107),(R Z6362 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3357,(R Z7274 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4774 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1634,Z5429,Z1634,Z1634⟩,⟨Z2632,Z6660,Z2632,Z2632⟩,⟨Z3594,(R Z7586 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4881 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u40 40),Z5634,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 Z2790 62),(R (R Z6841 u28 28) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R (R Z7760 u28 28) u40 40),Z3806,Z3806⟩⟩,⟨⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z6010 u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7018 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4623,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨(R u77 Z2334 77),Z6418,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3424,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u1 Z1674 1),(R Z5488 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2668,(R Z6733 u80 80),Z2668,Z2668⟩,⟨Z3645,(R Z7616 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z4919 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1870,Z5703,Z1870,Z1870⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6865 u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3858,(R (R Z7825 u40 40) u99 99),Z3858,Z3858⟩⟩,⟨⟨(R Z1125 u85 85),(R Z5120 u84 84),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,(R Z7100 u99 99),Z3114,Z3114⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6132 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3119,(R (R Z7123 u24 24) u40 40),Z3119,Z3119⟩⟩,⟨⟨Z267,(R Z4651 u114 114),Z267,Z267⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5325 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2404 63),Z6448,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3451,(R (R Z7454 u80 80) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4802 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5497 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2673 56),(R Z6741 u99 99),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3663,(R Z7625 u40 40),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R Z4942 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5738 u114 114),Z1894,Z1894⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6879,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3863,(R Z7848 u40 40),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4255 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5185 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2166,Z6202,Z2166,Z2166⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7158 u40 40),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4741 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1547 u90 90),(R (R Z5357 u90 90) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2485,(R Z6518 u24 24),Z2485,Z2485⟩,⟨Z3509,(R (R Z7517 u24 24) u40 40),Z3509,Z3509⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z4826 u12 12) u76 76),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1751,Z5544,Z1751,Z1751⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6786 u80 80) u99 99),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3733,(R (R Z7695 u24 24) u28 28),Z3733,Z3733⟩⟩,⟨⟨Z926,(R Z4985 u114 114),Z926,Z926⟩,⟨Z1943,(R Z5826 u114 114),Z1943,Z1943⟩,⟨(R u121 Z2949 121),Z6899,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4363,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5229 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z6322 u80 80) u99 99),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3326,(R Z7249 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1601 u127 127),(R Z5399 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2556 u114 114),Z6586,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3566,Z7553,Z3566,Z3566⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4857 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1820,Z5609,Z1820,Z1820⟩,⟨(R Z2770 u85 85),(R Z6823 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3775,(R (R Z7743 u28 28) u40 40),Z3775,Z3775⟩⟩,⟨⟨Z980,(R Z5045 u114 114),Z980,Z980⟩,⟨Z1977,(R Z5984 u85 85),Z1977,Z1977⟩,⟨Z2965,(R Z6979 u85 85),Z2965,Z2965⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4515,Z141,Z141⟩,⟨Z1378,Z5290,Z1378,Z1378⟩,⟨Z2280,(R Z6382 u40 40),Z2280,Z2280⟩,⟨Z3376,(R (R Z7401 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4782 u12 12) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1650,Z5441,Z1650,Z1650⟩,⟨Z2646,(R Z6688 u40 40),Z2646,Z2646⟩,⟨Z3614,(R (R Z7592 u28 28) u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6847 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3827,(R Z7768 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R (R Z5081 u84 84) u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2067,Z6024,Z2067,Z2067⟩,⟨(R u121 Z3048 121),(R (R Z7072 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4183 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1148 7),(R Z5149 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6160,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7132 u28 28) u40 40),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z284,(R Z4687 u114 114),Z284,Z284⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z5333 u90 90),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R Z6472 u85 85),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3456,(R (R Z7470 u80 80) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4808 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1713,Z5511,Z1713,Z1713⟩,⟨(R u56 Z2677 56),Z6746,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,(R (R Z7639 u24 24) u85 85),Z3675,Z3675⟩⟩,⟨⟨Z866,Z4959,Z866,Z866⟩,⟨Z1903,Z5764,Z1903,Z1903⟩,⟨(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),Z6887,(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4271 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1235,(R Z5196 u90 90),Z1235,Z1235⟩,⟨(R Z2185 u110 110),Z6224,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7168,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4746 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u63 Z1560 63),(R (R Z5367 u90 90) u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6533 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3519,(R Z7522 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z4834 u12 12) u76 76),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1760,Z5567,Z1760,Z1760⟩,⟨Z2719,(R Z6795 u24 24),Z2719,Z2719⟩,⟨Z3739,(R Z7709 u24 24),Z3739,Z3739⟩⟩,⟨⟨Z941,(R Z5006 u114 114),Z941,Z941⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5841 u114 114),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2953 121),Z6909,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,Z5250,Z1355,Z1355⟩,⟨Z2254,(R (R Z6332 u40 40) u80 80),Z2254,Z2254⟩,⟨Z3337,(R Z7254 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1605 u127 127),(R (R Z5406 u90 90) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2584,(R Z6602 u99 99),Z2584,Z2584⟩,⟨Z3572,Z7566,Z3572,Z3572⟩⟩,⟨⟨Z695,(R (R Z4863 u12 12) u76 76),Z695,Z695⟩,⟨Z1827,Z5613,Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R (R Z6832 u24 24) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,(R (R (R Z7749 u28 28) u40 40) u99 99),Z3782,Z3782⟩⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z5060 u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6988 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4539,Z164,Z164⟩,⟨Z1385,(R Z5298 u114 114),Z1385,Z1385⟩,⟨Z2295,(R Z6406 u24 24),Z2295,Z2295⟩,⟨Z3385,(R (R Z7418 u40 40) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1656 u80 80),Z5465,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2660 u99 99),Z6713,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z774,(R (R Z4899 u12 12) u76 76),Z774,Z774⟩,⟨Z1863,Z5683,Z1863,Z1863⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6856 u99 99),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3831,(R (R Z7798 u40 40) u99 99),Z3831,Z3831⟩⟩,⟨⟨Z1115,(R (R Z5096 u84 84) u114 114),Z1115,Z1115⟩,⟨(R Z2077 u120 120),Z6032,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,(R Z7080 u80 80),Z3071,Z3071⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4203,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,(R Z6176 u80 80),Z2140,Z2140⟩,⟨(R u126 Z3197 126),(R Z7147 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z290,(R (R (R Z4733 u12 12) u76 76) u84 84),Z290,Z290⟩,⟨(R u77 Z1485 77),(R Z5341 u90 90),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u107 Z2440 107),(R (R Z6494 u24 24) u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z493,(R (R Z4815 u12 12) u76 76),Z493,Z493⟩,⟨Z1729,Z5516,Z1729,Z1729⟩,⟨Z2681,Z6756,Z2681,Z2681⟩,⟨Z3710,(R (R Z7650 u28 28) u85 85),Z3710,Z3710⟩⟩,⟨⟨Z879,Z4969,Z879,Z879⟩,⟨(R Z1919 u69 69),Z5772,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2937 57),(R Z6891 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4299 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1253 57),(R (R Z5202 u90 90) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2216 107),(R Z6296 u80 80),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3303 126),(R Z7200 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1580,(R (R Z5376 u90 90) u114 114),Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z7527 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z4842 u12 12) u76 76),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R Z1764 u114 114),(R Z5575 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2741 u61 61),(R Z6807 u24 24),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3757,(R (R Z7716 u24 24) u99 99),Z3757,Z3757⟩⟩,⟨⟨Z958,(R Z5015 u114 114),Z958,Z958⟩,⟨Z1957,(R Z5855 u114 114),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z6947 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4427,Z88,Z88⟩,⟨(R Z1364 u28 28),Z5264,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6346 u80 80),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3352,Z7269,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4771 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5421,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2619,(R Z6646 u99 99),Z2619,Z2619⟩,⟨Z3589,(R (R Z7581 u24 24) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6838 u24 24),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3801,(R (R Z7754 u28 28) u40 40),Z3801,Z3801⟩⟩,⟨⟨Z1044,(R (R Z5067 u84 84) u114 114),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z6002 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6999 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1391,(R Z5313 u90 90),Z1391,Z1391⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R Z6412 u28 28),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨Z3413,(R (R Z7440 u24 24) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u1 Z1663 1),Z5471,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),(R Z6724 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3635,(R Z7612 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z811,(R Z4914 u84 84),Z811,Z811⟩,⟨(R Z1867 u99 99),(R Z5696 u114 114),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u63 Z2842 63),Z6861,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3837,(R Z7821 u99 99),Z3837,Z3837⟩⟩,⟨⟨Z1121,(R Z5111 u84 84),Z1121,Z1121⟩,⟨(R Z2081 u120 120),(R Z6074 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7085 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1210,(R Z5174 u84 84),Z1210,Z1210⟩,⟨Z2160,(R Z6192 u24 24),Z2160,Z2160⟩,⟨(R u126 Z3203 126),(R (R Z7153 u40 40) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4737 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1536 126),(R Z5347 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6506 u24 24) u99 99),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3501,(R Z7508 u85 85),Z3501,Z3501⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4820 u12 12) u76 76) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1739,(R Z5526 u114 114),Z1739,Z1739⟩,⟨Z2686,Z6761,Z2686,Z2686⟩,⟨Z3725,(R (R (R Z7690 u24 24) u28 28) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4977,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1923 u69 69),Z5784,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2945 57),Z6895,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1279 121),Z5212,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R (R Z6308 u24 24) u80 80),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3319,(R Z7220 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1585,(R Z5393 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R Z6562 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3533,(R Z7541 u40 40),Z3533,Z3533⟩⟩,⟨⟨Z663,(R (R Z4849 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1789 u43 43),(R Z5602 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2757,(R Z6813 u40 40),Z2757,Z2757⟩,⟨Z3762,(R Z7728 u24 24),Z3762,Z3762⟩⟩,⟨⟨(R Z967 u84 84),Z5037,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1971 u110 110),Z5960,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2961 121),(R (R Z6972 u28 28) u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4447 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1372,Z5273,Z1372,Z1372⟩,⟨(R u107 Z2273 107),(R Z6364 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3359,(R Z7275 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4776 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨Z2635,Z6664,Z2635,Z2635⟩,⟨Z3595,(R Z7588 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1855,Z5636,Z1855,Z1855⟩,⟨(R u62 Z2792 62),(R (R Z6843 u28 28) u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3808,(R (R Z7761 u28 28) u40 40),Z3808,Z3808⟩⟩,⟨⟨Z1083,(R (R Z5073 u84 84) u90 90),Z1083,Z1083⟩,⟨(R Z2024 u99 99),(R Z6012 u40 40),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7020 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4627 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5317 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u77 Z2336 77),(R Z6422 u99 99),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3425,(R (R (R Z7448 u28 28) u40 40) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u1 Z1675 1),Z5490,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2669,Z6734,Z2669,Z2669⟩,⟨Z3647,Z7621,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R Z4921 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5711 u114 114),Z1871,Z1871⟩,⟨(R (R Z2873 u120 120) u127 127),Z6870,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3859,(R Z7835 u40 40),Z3859,Z3859⟩⟩,⟨⟨(R Z1126 u85 85),(R (R Z5121 u84 84) u114 114),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u57 Z2093 57),Z6118,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3115,(R Z7102 u40 40),Z3115,Z3115⟩,(R Z4135 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4162 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R Z5133 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6142 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3120,(R Z7128 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z268,Z4659,Z268,Z268⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5327 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2415 63),(R (R Z6450 u24 24) u85 85),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3452,(R (R Z7461 u80 80) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z473,(R (R Z4803 u12 12) u76 76),Z473,Z473⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R Z6743 u40 40),Z2674,Z2674⟩,⟨Z3671,Z7632,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z853 65),(R Z4944 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z5739 u114 114),Z1899,Z1899⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z6883,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4259 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1232 u120 120),(R Z5188 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2171,(R Z6206 u99 99),Z2171,Z2171⟩,⟨(R u63 Z3230 63),(R Z7163 u40 40),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4743 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1553,(R Z5359 u90 90),Z1553,Z1553⟩,⟨Z2488,(R Z6526 u24 24),Z2488,Z2488⟩,⟨Z3512,(R Z7518 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u77 Z629 77),(R (R Z4828 u12 12) u76 76),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1753,(R Z5545 u114 114),Z1753,Z1753⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6788 u40 40) u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3735,(R Z7703 u24 24),Z3735,Z3735⟩⟩,⟨⟨Z928,Z4986,Z928,Z928⟩,⟨(R (R Z1945 u40 40) u46 46),Z5833,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2950 121),Z6900,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4371,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1312 u28 28),Z5237,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6325 u80 80),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3331,(R (R Z7250 u28 28) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1602 u127 127),(R Z5401 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2576,Z6592,Z2576,Z2576⟩,⟨Z3568,(R Z7557 u40 40),Z3568,Z3568⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z4860 u12 12) u76 76),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨(R Z2771 u85 85),(R Z6825 u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3776,(R Z7744 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z986,Z5047,Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5986 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6982 u24 24) u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4523,Z160,Z160⟩,⟨Z1379,(R Z5292 u114 114),Z1379,Z1379⟩,⟨Z2282,Z6386,Z2282,Z2282⟩,⟨Z3378,(R (R Z7404 u80 80) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z387,(R (R (R Z4784 u12 12) u76 76) u90 90),Z387,Z387⟩,⟨(R Z1653 u80 80),Z5450,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2648,Z6694,Z2648,Z2648⟩,⟨Z3615,(R Z7593 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,(R Z5666 u114 114),Z1860,Z1860⟩,⟨Z2825,(R Z6849 u99 99),Z2825,Z2825⟩,⟨Z3828,Z7773,Z3828,Z3828⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2069,Z6026,Z2069,Z2069⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7075 u80 80) u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4191 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),(R Z5150 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6162,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7135 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z287,Z4702,Z287,Z287⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R Z5334 u90 90) u114 114),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R u107 Z2432 107),(R (R Z6476 u40 40) u85 85),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R (R Z7472 u80 80) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4809 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1723,Z5513,Z1723,Z1723⟩,⟨(R u56 Z2678 56),(R Z6749 u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,(R (R Z7641 u24 24) u85 85),Z3677,Z3677⟩⟩,⟨⟨Z869,(R Z4960 u114 114),Z869,Z869⟩,⟨Z1905,Z5766,Z1905,Z1905⟩,⟨(R u57 Z2933 57),Z6888,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4275 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),(R Z5198 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z6226,Z2186,Z2186⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7192 u28 28) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4747 u12 12) u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u63 Z1566 63),(R Z5371 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6534 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3521,(R Z7523 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4836 u12 12) u76 76),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1761 u114 114),Z5570,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2723,(R Z6796 u28 28),Z2723,Z2723⟩,⟨Z3741,(R (R (R Z7713 u24 24) u40 40) u99 99),Z3741,Z3741⟩⟩,⟨⟨Z943,Z5010,Z943,Z943⟩,⟨Z1951,Z5843,Z1951,Z1951⟩,⟨(R u121 Z2954 121),Z6915,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4399 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z5254,Z1358,Z1358⟩,⟨Z2256,(R Z6334 u80 80),Z2256,Z2256⟩,⟨Z3339,(R Z7258 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1606,(R Z5410 u90 90),Z1606,Z1606⟩,⟨Z2585,Z6614,Z2585,Z2585⟩,⟨Z3574,(R (R Z7568 u28 28) u85 85),Z3574,Z3574⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4864 u12 12) u76 76),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨(R u62 Z2780 62),(R (R Z6834 u24 24) u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,(R (R Z7750 u28 28) u99 99),Z3783,Z3783⟩⟩,⟨⟨Z1024,(R Z5063 u84 84),Z1024,Z1024⟩,⟨(R u7 Z1996 7),Z5996,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6990 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4547,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1388,(R Z5299 u114 114),Z1388,Z1388⟩,⟨Z2306,(R Z6408 u24 24),Z2306,Z2306⟩,⟨Z3386,(R (R (R Z7427 u80 80) u85 85) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1657 u80 80),Z5466,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2662 u99 99),Z6714,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3620,(R Z7605 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R Z779 u12 12),(R Z4904 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1864,Z5685,Z1864,Z1864⟩,⟨(R u56 Z2831 56),Z6857,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3832,(R Z7801 u99 99),Z3832,Z3832⟩⟩,⟨⟨Z1116,(R Z5102 u84 84),Z1116,Z1116⟩,⟨Z2078,(R Z6054 u85 85),Z2078,Z2078⟩,⟨(R Z3092 u64 64),(R Z7081 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1172 71),(R Z5168 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨(R u126 Z3199 126),Z7148,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z291,(R (R Z4734 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1495 u85 85),(R Z5342 u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2451 u127 127),(R (R Z6496 u24 24) u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,(R Z7496 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4816 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨(R u56 Z2683 56),(R Z6757 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3712,(R (R (R Z7668 u40 40) u85 85) u99 99),Z3712,Z3712⟩⟩,⟨⟨Z882,Z4972,Z882,Z882⟩,⟨(R Z1920 u69 69),(R Z5774 u114 114),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4306 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1274 121),(R Z5204 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2219 107),(R Z6298 u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3306 126),Z7207,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1581,(R Z5378 u90 90),Z1581,Z1581⟩,⟨(R u57 Z2512 57),(R (R Z6550 u28 28) u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z7528 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R (R Z4843 u12 12) u76 76) u114 114),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1771,(R Z5592 u114 114),Z1771,Z1771⟩,⟨(R Z2743 u61 61),(R Z6808 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3758,(R (R Z7723 u24 24) u40 40),Z3758,Z3758⟩⟩,⟨⟨Z961,Z5019,Z961,Z961⟩,⟨Z1962,(R Z5858 u114 114),Z1962,Z1962⟩,⟨(R u121 Z2958 121),Z6951,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4431,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨(R u107 Z2269 107),(R Z6348 u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4772 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5424,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z6652 u99 99),Z2620,Z2620⟩,⟨Z3591,(R (R Z7583 u24 24) u40 40),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4878 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,(R Z5632 u114 114),Z1838,Z1838⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6839 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3803,(R Z7755 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6004 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7009 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4582,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1392,(R Z5314 u90 90),Z1392,Z1392⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6414,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3415,(R (R Z7444 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z5484,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R Z6726 u40 40),Z2666,Z2666⟩,⟨Z3642,(R (R Z7613 u40 40) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4915 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u99 99),Z5698,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2863,Z6862,Z2863,Z2863⟩,⟨Z3841,(R Z7822 u99 99),Z3841,Z3841⟩⟩,⟨⟨(R Z1123 u85 85),(R Z5117 u84 84),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z2082 u120 120),Z6092,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3106,(R Z7090 u40 40),Z3106,Z3106⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4231 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1222,(R (R Z5178 u84 84) u114 114),Z1222,Z1222⟩,⟨(R Z2161 u46 46),(R Z6194 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3204 126),(R Z7154 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4738 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u126 Z1541 126),(R Z5348 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6508 u24 24) u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,(R (R Z7512 u24 24) u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4821 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1740,Z5535,Z1740,Z1740⟩,⟨Z2700,Z6762,Z2700,Z2700⟩,⟨Z3727,(R (R (R Z7692 u24 24) u28 28) u40 40),Z3727,Z3727⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4981,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1924,(R Z5817 u114 114),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6896 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4343,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1280 121),(R Z5216 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R (R Z6310 u28 28) u80 80),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3321,(R Z7240 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1590,(R Z5395 u90 90),Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z6568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R (R Z7547 u40 40) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z4853 u12 12) u76 76) u114 114),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R Z1790 u43 43),Z5603,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2766,Z6814,Z2766,Z2766⟩,⟨Z3763,(R Z7732 u24 24),Z3763,Z3763⟩⟩,⟨⟨(R Z968 u84 84),Z5038,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1974 u110 110),Z5962,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),(R Z6976 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4455,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨(R u107 Z2274 107),Z6372,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3372,(R Z7283 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4777 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1639,Z5433,Z1639,Z1639⟩,⟨Z2640,Z6672,Z2640,Z2640⟩,⟨Z3596,(R Z7589 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z4885 u12 12) u76 76),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1856,(R Z5638 u114 114),Z1856,Z1856⟩,⟨(R u126 Z2806 126),(R Z6844 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3809,(R (R Z7762 u28 28) u40 40),Z3809,Z3809⟩⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R (R Z5075 u84 84) u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2057,Z6014,Z2057,Z2057⟩,⟨(R u57 Z3033 57),Z7045,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4034 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4635,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u77 Z2339 77),(R Z6429 u40 40),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3427,(R (R Z7449 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z440,(R (R Z4799 u12 12) u76 76),Z440,Z440⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6735,Z2670,Z2670⟩,⟨Z3649,Z7622,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R Z4931 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨(R Z2874 u120 120),(R Z6874 u40 40),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3860,Z7842,Z3860,Z3860⟩⟩,⟨⟨(R Z1127 u85 85),(R Z5122 u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6122 u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3116,(R (R Z7113 u40 40) u85 85),Z3116,Z3116⟩,(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4163 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z5136 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6145,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3121,(R Z7129 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z269,Z4666,Z269,Z269⟩,⟨Z1447,(R Z5329 u90 90),Z1447,Z1447⟩,⟨(R u63 Z2417 63),(R (R Z6452 u24 24) u85 85),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3454,(R Z7466 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z484,(R (R Z4805 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1706 u99 99),Z5509,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2675,Z6744,Z2675,Z2675⟩,⟨Z3672,(R (R (R Z7633 u24 24) u28 28) u85 85),Z3672,Z3672⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4946 u90 90) u114 114),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1900,(R Z5741 u114 114),Z1900,Z1900⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),Z6884,(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4263 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5193 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2177,Z6209,Z2177,Z2177⟩,⟨(R u63 Z3231 63),(R Z7165 u40 40),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4744 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1554,(R Z5361 u90 90),Z1554,Z1554⟩,⟨Z2497,(R Z6530 u24 24),Z2497,Z2497⟩,⟨Z3515,(R Z7520 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z4830 u12 12) u76 76),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1756,Z5549,Z1756,Z1756⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6789 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3737,(R (R Z7705 u24 24) u99 99),Z3737,Z3737⟩⟩,⟨⟨Z938,Z4989,Z938,Z938⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5838 u114 114),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),(R Z6905 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4379,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5241 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2242,(R Z6328 u80 80),Z2242,Z2242⟩,⟨Z3333,(R (R Z7252 u28 28) u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1603 u127 127),(R (R Z5403 u90 90) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2581,Z6594,Z2581,Z2581⟩,⟨Z3569,(R Z7559 u40 40),Z3569,Z3569⟩⟩,⟨⟨(R u77 Z684 77),(R (R Z4861 u12 12) u76 76),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨Z1822,(R Z5611 u114 114),Z1822,Z1822⟩,⟨Z2772,(R (R Z6829 u24 24) u28 28),Z2772,Z2772⟩,⟨Z3778,(R Z7746 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z5049,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u7 Z1992 7),(R Z5988 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6984 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4527,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1381,Z5294,Z1381,Z1381⟩,⟨Z2285,Z6394,Z2285,Z2285⟩,⟨Z3382,(R (R Z7413 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1654,(R Z5458 u114 114),Z1654,Z1654⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,⟨Z3616,(R Z7594 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4894 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1861,Z5668,Z1861,Z1861⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6851 u40 40),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3829,(R (R Z7777 u40 40) u99 99),Z3829,Z3829⟩⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R (R Z5083 u84 84) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2071,Z6028,Z2071,Z2071⟩,⟨(R u121 Z3059 121),(R (R Z7077 u40 40) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4195,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1161 71),(R (R Z5151 u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6164,Z2136,Z2136⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7140 u40 40),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z288,Z4714,Z288,Z288⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z5338 u90 90),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨(R u107 Z2434 107),(R Z6484 u85 85),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R (R Z7481 u40 40) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4813 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1724,Z5514,Z1724,Z1724⟩,⟨(R u56 Z2679 56),(R Z6753 u24 24),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3707,(R (R Z7646 u28 28) u85 85),Z3707,Z3707⟩⟩,⟨⟨Z875,Z4964,Z875,Z875⟩,⟨Z1911,(R Z5768 u114 114),Z1911,Z1911⟩,⟨(R u57 Z2935 57),(R Z6889 u85 85),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),(R Z5200 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u110 110),Z6230,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7194 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4749 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u63 Z1568 63),(R Z5374 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6536 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3522,(R (R Z7524 u28 28) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z4838 u12 12) u76 76),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R Z1762 u114 114),(R Z5572 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2735,(R Z6801 u40 40),Z2735,Z2735⟩,⟨Z3750,(R (R Z7714 u24 24) u99 99),Z3750,Z3750⟩⟩,⟨⟨Z954,Z5013,Z954,Z954⟩,⟨Z1953,Z5848,Z1953,Z1953⟩,⟨(R u121 Z2955 121),(R (R Z6934 u80 80) u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4407,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1361,Z5256,Z1361,Z1361⟩,⟨Z2259,(R Z6340 u80 80),Z2259,Z2259⟩,⟨Z3341,(R Z7267 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z334,(R (R Z4769 u12 12) u76 76),Z334,Z334⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5413 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2586,Z6622,Z2586,Z2586⟩,⟨Z3575,(R Z7572 u85 85),Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R Z4866 u12 12) u76 76),Z705,Z705⟩,⟨Z1832,(R Z5626 u114 114),Z1832,Z1832⟩,⟨(R u62 Z2781 62),(R Z6835 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3787,(R (R Z7752 u28 28) u99 99),Z3787,Z3787⟩⟩,⟨⟨Z1027,(R Z5065 u84 84),Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z5998,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4562,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1389,(R Z5301 u114 114),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6409 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R (R (R Z7434 u24 24) u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1658 u80 80),(R Z5467 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2663 u99 99),(R Z6721 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3632,(R Z7607 u40 40),Z3632,Z3632⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4905 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1865 u99 99),(R Z5687 u114 114),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u63 Z2836 63),(R Z6858 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3833,(R Z7808 u40 40),Z3833,Z3833⟩⟩,⟨⟨Z1118,(R Z5105 u84 84),Z1118,Z1118⟩,⟨(R Z2079 u120 120),(R Z6056 u85 85),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7082,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1174 71),(R Z5170 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u46 46),Z6184,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3200 126),Z7149,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z292,(R (R (R Z4735 u12 12) u76 76) u90 90),Z292,Z292⟩,⟨(R u126 Z1530 126),(R Z5345 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6500 u24 24),Z2454,Z2454⟩,⟨Z3498,Z7500,Z3498,Z3498⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4818 u12 12) u76 76),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1735,Z5524,Z1735,Z1735⟩,⟨(R u56 Z2684 56),(R Z6759 u40 40),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3713,(R (R Z7688 u24 24) u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4973 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u69 69),(R Z5775 u114 114),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4307 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R Z5206 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2222 107),(R (R Z6304 u80 80) u85 85),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7217 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1582,(R Z5380 u90 90),Z1582,Z1582⟩,⟨Z2530,(R (R Z6552 u28 28) u40 40),Z2530,Z2530⟩,⟨Z3530,(R Z7529 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z4845 u12 12) u76 76),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1787 u43 43),Z5593,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2744 u61 61),Z6810,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3759,(R (R Z7725 u24 24) u40 40),Z3759,Z3759⟩⟩,⟨⟨(R Z964 u84 84),Z5034,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6955,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1369,Z5269,Z1369,Z1369⟩,⟨(R u107 Z2270 107),(R Z6358 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3355,(R (R Z7273 u40 40) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4773 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1633,(R Z5425 u114 114),Z1633,Z1633⟩,⟨Z2623,(R Z6656 u40 40),Z2623,Z2623⟩,⟨Z3593,(R Z7584 u24 24),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4879 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u40 40),Z5633,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 Z2789 62),(R Z6840 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,(R (R Z7759 u28 28) u40 40),Z3805,Z3805⟩⟩,⟨⟨Z1076,(R Z5069 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6008,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z7017 u40 40) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4583,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1393,(R Z5315 u90 90),Z1393,Z1393⟩,⟨(R (R Z2321 u13 13) u61 61),Z6416,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨Z3422,(R (R Z7445 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2667 56),Z6727,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3644,(R Z7614 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z4917 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u99 99),Z5700,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2864,(R (R Z6864 u40 40) u99 99),Z2864,Z2864⟩,⟨Z3854,(R (R Z7823 u40 40) u99 99),Z3854,Z3854⟩⟩,⟨⟨(R Z1124 u85 85),(R Z5119 u84 84),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2083,(R Z6112 u80 80),Z2083,Z2083⟩,⟨Z3107,(R Z7097 u28 28),Z3107,Z3107⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4239,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1229 u84 84),(R (R Z5181 u84 84) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u46 46),Z6198,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3206 126),(R Z7155 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4739 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u126 Z1542 126),(R Z5350 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6512 u24 24),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3505,(R Z7514 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4822 u12 12) u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1743,(R Z5536 u114 114),Z1743,Z1743⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6783 u28 28) u80 80),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3729,(R (R Z7693 u24 24) u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4983,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6897,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4347 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1282 u90 90),Z5218,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2238 107),(R Z6314 u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,(R Z7244 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1591,(R (R Z5397 u90 90) u114 114),Z1591,Z1591⟩,⟨(R u121 Z2550 121),Z6580,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z7548 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R Z4854 u12 12) u76 76),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R Z1791 u43 43),Z5604,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2767 u85 85),Z6817,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3764,(R (R Z7736 u28 28) u40 40),Z3764,Z3764⟩⟩,⟨⟨Z973,Z5040,Z973,Z973⟩,⟨(R Z1975 u110 110),Z5964,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),(R (R Z6977 u40 40) u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4474,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1375,(R Z5286 u114 114),Z1375,Z1375⟩,⟨(R u107 Z2276 107),(R Z6374 u99 99),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3373,(R Z7285 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1641,Z5436,Z1641,Z1641⟩,⟨Z2643,(R Z6680 u40 40),Z2643,Z2643⟩,⟨Z3611,(R (R Z7590 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z4887 u12 12) u76 76),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1857,(R Z5639 u114 114),Z1857,Z1857⟩,⟨(R u126 Z2807 126),(R Z6845 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,(R Z7764 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z5078 u84 84) u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2058,Z6020,Z2058,Z2058⟩,⟨(R u121 Z3046 121),(R Z7046 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4643,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5320 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2342 u110 110),Z6434,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R (R Z7450 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z459,(R (R Z4800 u12 12) u76 76),Z459,Z459⟩,⟨(R u65 Z1694 65),(R Z5494 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),(R Z6738 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3651,(R Z7623 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R Z4938 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5732 u114 114),Z1879,Z1879⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6876 u40 40),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3861,(R Z7843 u40 40),Z3861,Z3861⟩⟩,⟨⟨Z1128,(R Z5123 u84 84),Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R Z6128 u24 24),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3117,(R (R Z7118 u24 24) u28 28),Z3117,Z3117⟩,(R Z4147 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29452 ok29452)
