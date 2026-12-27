import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30554 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 118759605059606) (lf 90117)) (node (lf 90067113590792198824411146) (lf 704564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 918844283602698312) (lf 16040714439) (lf 16040714439)) (node (lf 2056315) (lf 1103490771497566246) (lf 2056315) (lf 2056315))) (node (node (lf 614411) (lf 105562176651328) (lf 7453376411968333201450) (lf 614411)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418591) (lf 123152416637012) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 134706147934278) (lf 3227927) (lf 3227927))) (node (node (lf 46732801155093) (lf 1117015861950873696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 981879283881033772) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 1130493675550572552) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 972868788104249352) (lf 3342661) (lf 3342661))) (node (node (lf 120956816359564) (lf 1116976278525526040) (lf 120956816359564) (lf 120956816359564)) (node (lf 7047028805) (lf 123153758814260) (lf 7047028805) (lf 7047028805)) (node (lf 1007735) (lf 1130531059751780372) (lf 1007735) (lf 1007735)) (node (lf 3424633) (lf 7453340366678639755276) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597575) (lf 1106004) (lf 1044925280483049504) (lf 1597575)) (node (lf 11068532859376786292748) (lf 12483117114) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1130525563669954602) (lf 2007261) (lf 2007261))) (node (node (lf 647185) (lf 1008916276754251848) (lf 130854635896894) (lf 647185)) (node (lf 1396180759832051750) (lf 15436071014) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 140752589668572) (lf 1026943867054456918) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 5534653800828964536328) (lf 3178789) (lf 3178789))) (node (node (lf 84023517438318590189256710) (lf 94568200896536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 42336097181763) (lf 900825483422728244) (lf 42336097181763) (lf 42336097181763)) (node (lf 7047274569) (lf 1130512367248523272) (lf 7047274569) (lf 7047274569)) (node (lf 3473749) (lf 7305793433487435923464) (lf 3473749) (lf 3473749))) (node (node (lf 53328528777241) (lf 864776894657495068) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044945627757707400) (lf 981886979388637242) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056439) (lf 1130525562327777302) (lf 2056439) (lf 2056439)) (node (lf 3408255) (lf 972859992816402452) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9463472261) (lf 1008900880973791243) (lf 1044943972181000224) (lf 9463472261)) (node (lf 1062944631225090188) (lf 13422477384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709622395033) (lf 1117004865827684428) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 134703329247300) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 5772050443) (lf 7305793463174249873470) (lf 1187857)) (node (lf 105015911276715) (lf 7379562415175108132908) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 1026940570264436826) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 972858892499451912) (lf 3440941) (lf 3440941))) (node (node (lf 119307280507017) (lf 8486276976612030644248) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907571875973) (lf 109959619084340) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355992207901063921738) (lf 1130484879725854732) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3408225) (lf 6124985642184786214924) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 1116978477548601372) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 8043699256020504772672) (lf 119860459299010) (lf 119860459299010)) (node (lf 2040053) (lf 16443441184) (lf 2040053) (lf 2040053)) (node (lf 900803497418096664) (lf 882806691967041556) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1237127) (lf 126452897726516) (lf 882806693175001126) (lf 1237127)) (node (lf 12819226791) (lf 704596) (lf 12819226791) (lf 12819226791)) (node (lf 14967070931) (lf 1117004865827848268) (lf 14967070931) (lf 14967070931)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 7114244107) (lf 1071984267951407174) (lf 1543675923)) (node (lf 105565935485086) (lf 918828890439909420) (lf 105565935485086) (lf 105565935485086)) (node (lf 9003074085041039229092) (lf 136347898544234) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 882780298318970888) (lf 3359035) (lf 3359035))) (node (node (lf 14698373277) (lf 1026904284635758616) (lf 14698373277) (lf 14698373277)) (node (lf 98531217821735768226848774) (lf 8456405044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 134700106776596) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 1071939184081682444) (lf 3457387) (lf 3457387))) (node (node (lf 125355869642914) (lf 109962706092076) (lf 125355869642914) (lf 125355869642914)) (node (lf 990904631520952460) (lf 8265123235300205346880) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693419988264583272) (lf 1130514568150859812) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 85770967089180) (lf 891795194289324054) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 155659) (lf 11543085067) (lf 972881983183503382) (lf 155659)) (node (lf 102816082649251) (lf 15435874356) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510190665) (lf 1035937872303784008) (lf 6510190665) (lf 6510190665)) (node (lf 1007675) (lf 134704671277094) (lf 1007675) (lf 1007675))) (node (node (lf 81000833945388945089052676) (lf 981890277923356683) (lf 130854233178160) (lf 81000833945388945089052676)) (node (lf 417827) (lf 14630764634) (lf 417827) (lf 417827)) (node (lf 123160269373598) (lf 1117018059967332436) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490073) (lf 1130525565817438282) (lf 3490073) (lf 3490073))) (node (node (lf 83418980732527781374738436) (lf 125351439925259) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6644359235) (lf 9150593961442522431532) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 1103478674856214536) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 7231916385199915925512) (lf 3260743) (lf 3260743))) (node (node (lf 6375612447) (lf 105563585773596) (lf 6375612447) (lf 6375612447)) (node (lf 119310502125765) (lf 136347495776308) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007715) (lf 1103472078725873686) (lf 1007715) (lf 1007715)) (node (lf 3539321) (lf 7453376395475658784780) (lf 3539321) (lf 3539321)))) (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 891806189405683744) (lf 873787397950718084)) (node (lf 97318390292621) (lf 112163071557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531287650685304852) (lf 1117002667207360584) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1720444884832141406) (lf 101166881923120) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 1044942878038360132) (lf 81605370723245044590002182)) (node (lf 12886417560) (lf 837764092583641132) (lf 12886417560) (lf 12886417560)) (node (lf 6913040483) (lf 125351439925334) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7231754255613330292744) (lf 3162407) (lf 3162407))) (node (node (lf 86871553228934) (lf 109961363914776) (lf 86871553228934) (lf 86871553228934)) (node (lf 46734412161093) (lf 1008911876090232884) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032777) (lf 1130514566271811592) (lf 8121032777) (lf 8121032777)) (node (lf 3408215) (lf 1071964472581062664) (lf 3408215) (lf 3408215))) (node (node (lf 87046200935750735069642768) (lf 1026906483658752028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 102261695627322) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 134701180551200) (lf 2056419) (lf 2056419)) (node (lf 3539327) (lf 118757188173844) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000375941) (lf 102258474123275) (lf 828759099465662500) (lf 10000375941)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (node (lf 123159866572952) (lf 981896876067078220) (lf 123159866572952) (lf 123159866572952)) (node (lf 3350935) (lf 16443441336) (lf 3350935) (lf 3350935))) (node (node (lf 139277) (lf 125351037141003) (lf 130856380776510) (lf 139277)) (node (lf 1126004372998078634) (lf 9150449846254446313516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 59930162520133) (lf 1117012562812010586) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211569) (lf 6051207670890045292552) (lf 3211569) (lf 3211569))) (node (node (lf 119309428007061) (lf 83571339853848) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412634141899923931268) (lf 1008918473160097844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1103478675124649996) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 7010429357724455305228) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 8265123215508996046876) (lf 15235080355) (lf 15235080355)) (node (lf 5167996941) (lf 918839885556187200) (lf 5167996941) (lf 5167996941)) (node (lf 8121147495) (lf 134705744511008) (lf 8121147495) (lf 8121147495)) (node (lf 83568521052171) (lf 1044936278552674324) (lf 83568521052171) (lf 83568521052171)))) (node (node (node (lf 9739988966106397196292) (lf 8456142859) (lf 999900283486847014) (lf 9739988966106397196292)) (node (lf 4362477615) (lf 15435874388) (lf 4362477615) (lf 4362477615)) (node (lf 15101305051) (lf 123151745466452) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1008926172358901850) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 1035922479140995116) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 16443441275) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 999873890375434248) (lf 3506491) (lf 3506491))) (node (node (lf 119859250970780) (lf 981868287690981400) (lf 119859250970780) (lf 119859250970780)) (node (lf 927851487757353094) (lf 126450683002932) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040902830) (lf 1130494775867523092) (lf 16040902830) (lf 16040902830)) (node (lf 3375473) (lf 7453232280287582666764) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 9150566950839874437184) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303956300009) (lf 1103509463061299236) (lf 141303956300009) (lf 141303956300009)) (node (lf 900805692213133323) (lf 7305649325995941199894) (lf 900805692213133323) (lf 900805692213133323))))) (node (node (node (node (lf 548899) (lf 12885426183) (lf 7453376400973216923670) (lf 548899)) (node (lf 102266125508770) (lf 105565599039546) (lf 102266125508770) (lf 102266125508770)) (node (lf 598033) (lf 1035937872303800392) (lf 598033) (lf 598033)) (node (lf 208915397509228) (lf 1103509463195516966) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 95118293049477) (lf 105560230330379) (lf 972886382974910512) (lf 95118293049477)) (node (lf 102266595197074) (lf 136354475212896) (lf 102266595197074) (lf 102266595197074)) (node (lf 1843297) (lf 136347495776340) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 134705074339934) (lf 3473693) (lf 3473693))) (node (node (lf 702645114753925252) (lf 8456585227) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 14161584323) (lf 1026915281496997932) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 138001058430984) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 882806691161735176) (lf 3195211) (lf 3195211))) (node (node (lf 1302679) (lf 119857237147676) (lf 1302679) (lf 1302679)) (node (lf 119310502125705) (lf 864793388674187322) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 134702523662358) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 8191264172823892541452) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483101701) (lf 868363) (lf 108863999754272) (lf 2483101701)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834326425623) (lf 1035940071327039564) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 1103492971191943216) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 112155958018059) (lf 1044943977549987910) (lf 1695889)) (node (lf 136352328261784) (lf 981879282806980652) (lf 136352328261784) (lf 136352328261784)) (node (lf 7181492323) (lf 8456585302) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 6051198663690790535176) (lf 3309863) (lf 3309863))) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042021381) (lf 105561572507700) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835899593) (lf 1130525561388253192) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 8191264170624869285896) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972785569808) (lf 8412553052910864777244) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99739700883462732043010058) (lf 1026922978078392378) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 138000520839200) (lf 1859763) (lf 1859763)) (node (lf 123154362793995) (lf 972867689397911572) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 13221666949) (lf 112155286732811) (lf 118759605174308) (lf 13221666949)) (node (lf 4228243495) (lf 13690896460) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 9150593979034708475980) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 16846274744) (lf 3383707) (lf 3383707))) (node (node (lf 3288604689) (lf 9060728916) (lf 1071965576119238724) (lf 3288604689)) (node (lf 4362592303) (lf 8043681230626878980140) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076771388835266596) (lf 1035951066711900256) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 7231799291609604079624) (lf 3391797) (lf 3391797))) (node (node (lf 972878684850667668) (lf 900803494129762328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 112158642372660) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 891789700288266252) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 972858892767887372) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 1026906484061798428) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 1035933474257272896) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800663) (lf 1103478676735262756) (lf 8523800663) (lf 8523800663)) (node (lf 1008889888475185176) (lf 8560172037099036901396) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 110511187435657) (lf 102260219002891) (lf 7305793449980110340134) (lf 110511187435657)) (node (lf 106114751766673) (lf 14630469718) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101304989) (lf 8456421460) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 1103509465208782916) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 119855828156506) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 981879282807259180) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400238713586335814) (lf 1130484879457419272) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3408193) (lf 8560027915313891016712) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 83571340132376) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 1008926169741606964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893033) (lf 138001058529300) (lf 893033) (lf 893033)) (node (lf 3359091) (lf 8191120057635816423436) (lf 3359091) (lf 3359091))) (node (node (lf 95668720124038) (lf 11543593004) (lf 95668720124038) (lf 95668720124038)) (node (lf 778319) (lf 1026926275271098432) (lf 778319) (lf 778319)) (node (lf 141303956185273) (lf 1130496976098770982) (lf 141303956185273) (lf 141303956185273)) (node (lf 85770967367708) (lf 7305658333195195957270) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1335429) (lf 13422362635) (lf 999917874599149590) (lf 1335429)) (node (lf 26941055131661) (lf 119859250413626) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 9150566955237920948296) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 1130500274902138922) (lf 2105589) (lf 2105589))) (node (node (lf 774704907479523460) (lf 918844280247222283) (lf 891817192172601406) (lf 774704907479523460)) (node (lf 1387172460461588500) (lf 136354743648356) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 141302345490649) (lf 1026940568519524438) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211553) (lf 138004683014238) (lf 3211553) (lf 3211553))) (node (node (lf 85772108734596) (lf 8043483061248158040088) (lf 85772108734596) (lf 85772108734596)) (node (lf 15235342531) (lf 1116987274044571692) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 1130511267736879112) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 1044936277747367944) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 10469851164) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 9150449853951027707962) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056437) (lf 1130512368188047382) (lf 2056437) (lf 2056437)) (node (lf 3506557) (lf 1071978766500872204) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630618117) (lf 1032203) (lf 891817184522125344) (lf 4630618117)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672326) (lf 981896874993303628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 134706147754032) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 112157300195335) (lf 127557845844072) (lf 1433759)) (node (lf 11585104751532957909034) (lf 1116987273641361452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 9150593986731289870426) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 7010429355525432049672) (lf 3244331) (lf 3244331))) (node (node (lf 1261025489527685128) (lf 10201415704) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 125907571876035) (lf 981894675969933364) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093896) (lf 138004682309640) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539291) (lf 1071984263790657544) (lf 3539291) (lf 3539291))) (node (node (lf 2886000675) (lf 918820091528314908) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 900825484362317888) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 134703328296992) (lf 991349) (lf 991349)) (node (lf 10201653272) (lf 972868788909555732) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 188423) (lf 5771788299) (lf 828755801064947750) (lf 188423)) (node (lf 16040468655) (lf 125358016593996) (lf 16040468655) (lf 16040468655)) (node (lf 1558312547588464714) (lf 1026932873683042380) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3260681) (lf 1130514569895690302) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 123154362794070) (lf 999917877820375110) (lf 11879456909)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 9150621013826612281444) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522869) (lf 738665108095631368) (lf 3522869) (lf 3522869))) (node (node (lf 12550660253) (lf 918817892505059352) (lf 12550660253) (lf 12550660253)) (node (lf 56630687883331) (lf 125351037141044) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693645) (lf 134706147459084) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 6272568601973985820684) (lf 3457383) (lf 3457383))) (node (node (lf 10773348923200854310916) (lf 85770363551772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871693) (lf 981890277923536960) (lf 130305886871693) (lf 130305886871693)) (node (lf 974935) (lf 1130511269615927332) (lf 974935) (lf 974935)) (node (lf 1116976278524854283) (lf 8560181044298291658772) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 900803497552822404) (lf 1026922976333217803) (lf 999917875672891430) (lf 900803497552822404)) (node (lf 105564995960976) (lf 868438) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825498701915) (lf 119853881704532) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 134704671539270) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465171) (lf 1026943867054456843) (lf 29139004465171) (lf 29139004465171)) (node (lf 1153027620231119024) (lf 94566456410156) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777095) (lf 1130485978969063432) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 7010510420318724866056) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 9150566928849641881624) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 40136939708425) (lf 1117012562409111604) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317388120112) (lf 1130514567077117972) (lf 202317388120112) (lf 202317388120112)) (node (lf 3506547) (lf 891813890684928012) (lf 3506547) (lf 3506547))) (node (node (lf 1035923583015338118) (lf 12885426228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1116998269160849472) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 101166210834470) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 1008892087498440732) (lf 972874286601994262) (lf 1008892087498440732) (lf 1008892087498440732)))))) (node (node (node (node (node (lf 155653) (lf 85770362912779) (lf 1044936278686892054) (lf 155653)) (node (lf 90068884478223274941366282) (lf 14630469684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 109956934828104) (lf 16040845519) (lf 16040845519)) (node (lf 1040507) (lf 1130512369261789222) (lf 1040507) (lf 1040507))) (node (node (lf 1155085) (lf 105558753935371) (lf 130856380612650) (lf 1155085)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (node (lf 105784551419033653416149022) (lf 1117015860944044116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 138004682817606) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 9150566939844758159404) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 1103473177297993736) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 8191102041038283653128) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 1116976278928293912) (lf 1302559) (lf 1302559)) (node (lf 4899512329) (lf 125351439925300) (lf 4899512329) (lf 4899512329)) (node (lf 974947) (lf 134706147524628) (lf 974947) (lf 974947)) (node (lf 3449251) (lf 1071961174314565644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 688139) (lf 101166210138144) (lf 1335443)) (node (lf 11068532857727317475340) (lf 136351925076026) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119860928987282) (lf 1035937873914544200) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941725) (lf 1103509463463952426) (lf 1941725) (lf 1941725))) (node (node (lf 385035) (lf 1008916274136809483) (lf 891820490707484740) (lf 385035)) (node (lf 1396180759832051734) (lf 16643981418) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 140752589668568) (lf 123152416637014) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195173) (lf 630578716770140168) (lf 3195173) (lf 3195173))) (node (node (lf 711652314142883974) (lf 10200973336) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 46734143692867) (lf 918839882200645684) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121032805) (lf 909801899371872264) (lf 8121032805) (lf 8121032805)) (node (lf 3490133) (lf 7453367386077380771848) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293661) (lf 85767544537116) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874296258696) (lf 1026922976333430842) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023651) (lf 1103509462121775126) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 8559964871516177481748) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000343173) (lf 1026915279751708683) (lf 122060286967840) (lf 10000343173)) (node (lf 1062946280693858444) (lf 119860189937736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136904298930329) (lf 112158642454604) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293443) (lf 134703463465030) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 119855827861588) (lf 7453376422963449479230) (lf 1140957193)) (node (lf 12819325107) (lf 864785692092792876) (lf 12819325107) (lf 12819325107)) (node (lf 1035953273856082082) (lf 1035947768177016922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457325) (lf 8559955857719852957704) (lf 3457325) (lf 3457325))) (node (node (lf 119309428007063) (lf 1026904284635496472) (lf 119309428007063) (lf 119309428007063)) (node (lf 125907840311429) (lf 112155823800372) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355992207901063921706) (lf 1103472078054785036) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3440993) (lf 6272559594774731063308) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 85770363371548) (lf 15235063971) (lf 15235063971)) (node (lf 119860593516738) (lf 8265060184905422045248) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007269) (lf 16846094368) (lf 2007269) (lf 2007269)) (node (lf 918817895927611416) (lf 891813891221798932) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1368199) (lf 136347495333895) (lf 891813892429758502) (lf 1368199)) (node (lf 16040452263) (lf 14630469716) (lf 16040452263) (lf 16040452263)) (node (lf 14967070923) (lf 112158642618444) (lf 14967070923) (lf 14967070923)) (node (lf 3244301) (lf 1044939575007182910) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 136348502523990) (lf 130856380874826) (lf 5570207763)) (node (lf 105015844126878) (lf 94563772039212) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003056068993060733092) (lf 137997837049864) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 891787497707929608) (lf 3391803) (lf 3391803))) (node (node (lf 14698373267) (lf 83569997938712) (lf 14698373267) (lf 14698373267)) (node (lf 98531217821735768159698950) (lf 119852807929908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 137998641659924) (lf 15906480301) (lf 15906480301)) (node (lf 3506539) (lf 891789696731185164) (lf 3506539) (lf 3506539))) (node (node (lf 125355399856260) (lf 112161729380396) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062962225558880396) (lf 8412697187890150195264) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583272) (lf 134704671260708) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 85765396856843) (lf 118757322391574) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 286731) (lf 1105972) (lf 7305793441184017317910) (lf 286731)) (node (lf 837765199746654370) (lf 868404) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 630857) (lf 109958277005384) (lf 630857) (lf 630857)) (node (lf 2056411) (lf 138003206160422) (lf 2056411) (lf 2056411))) (node (node (lf 81000834017446539126980612) (lf 1008911878707740736) (lf 7305766433879904206896) (lf 81000834017446539126980612)) (node (lf 417811) (lf 125359358771296) (lf 417811) (lf 417811)) (node (lf 1008928926708908190) (lf 125352782102612) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522841) (lf 1103509465611436106) (lf 3522841) (lf 3522841))) (node (node (lf 83418980840614172431630340) (lf 125352782102539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97322144410151951708749891) (lf 1008900882987483180) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143297191) (lf 1130500272620437512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 7305703361494888349704) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147973) (lf 8456585268) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007699) (lf 1130494776001740822) (lf 1007699) (lf 1007699)) (node (lf 3187075) (lf 972886380558991372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 15301927012) (lf 891809487940616224) (lf 1089541)) (node (lf 130304007577771) (lf 12885590080) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308434414017740820) (lf 112155958083660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832141374) (lf 1130507971886301232) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1187975) (lf 109960223506504) (lf 130855038550084) (lf 1187975)) (node (lf 16644571321) (lf 900814488306352172) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 125352782102614) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7305541231908302716936) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 1026926274868150324) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835916005) (lf 134704671031304) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424599) (lf 972886380290555912) (lf 3424599) (lf 3424599))) (node (node (lf 87046201075363972919820312) (lf 1116978477548339228) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 58829174300739) (lf 102263037804602) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056403) (lf 137999715434528) (lf 2056403) (lf 2056403)) (node (lf 83571943604235) (lf 1044916484389994516) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 972874287541518372) (lf 11074117765)) (node (lf 4228259887) (lf 13422641224) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 9150566957436944203852) (lf 136354476007576) (lf 136354476007576)) (node (lf 3449251) (lf 14497022075) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 126452897726548) (lf 972886384317087812) (lf 2214731785)) (node (lf 1564735) (lf 864785694911365164) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1026943867457142880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 6124994647185017716744) (lf 3244337) (lf 3244337))) (node (node (lf 119309428007049) (lf 864774696976515096) (lf 119309428007049) (lf 119309428007049)) (node (lf 1026930679425286276) (lf 1026932871938015284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 1130507969470382092) (lf 893035) (lf 893035)) (node (lf 3391845) (lf 7231790286609372577804) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 981870487788011548) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 105558888316992) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 16846274592) (lf 8121147479) (lf 8121147479)) (node (lf 83571944112152) (lf 130854232948756) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 79791760533807327459983364) (lf 864793387331960843) (lf 1044936279760633894) (lf 79791760533807327459983364)) (node (lf 4362477613) (lf 868436) (lf 4362477613) (lf 4362477613)) (node (lf 14832853197) (lf 126450683002964) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 134704671522884) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1008926169741606923) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028256) (lf 94565114216492) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273482279) (lf 1103458883646619656) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522875) (lf 1044909887320227848) (lf 3522875) (lf 3522875))) (node (node (lf 119859250954386) (lf 1008889885857857560) (lf 119859250954386) (lf 119859250954386)) (node (lf 8486430125394151096454) (lf 7114244148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040706222) (lf 1130496974890811412) (lf 16040706222) (lf 16040706222)) (node (lf 3408241) (lf 7010528436916257636364) (lf 3408241) (lf 3408241))) (node (node (lf 6912598055) (lf 123156845821996) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 981890280339488832) (lf 1695823) (lf 1695823)) (node (lf 136905775456473) (lf 134706147655716) (lf 136905775456473) (lf 136905775456473)) (node (lf 918820090991050763) (lf 972867689532129302) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886007872) (lf 972886381230080022) (lf 77978150488493595035746308)) (node (lf 102266259726498) (lf 109963645616186) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396644405983100600336) (lf 109958277021768) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2105595) (lf 134706147672102) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 999917876343980080) (lf 112710479093893)) (node (lf 1387172460461703204) (lf 15033417824) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338081) (lf 8456585300) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 134705745428584) (lf 3490077) (lf 3490077))) (node (node (lf 85772108734610) (lf 136348502573176) (lf 85772108734610) (lf 85772108734610)) (node (lf 15235326147) (lf 1035922479409578028) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 1103486371437723656) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 891813890416492552) (lf 3490125) (lf 3490125))) (node (node (lf 1564831) (lf 123155772080156) (lf 1564831) (lf 1564831)) (node (lf 128106595147913) (lf 864793388808405050) (lf 128106595147913) (lf 128106595147913)) (node (lf 679987) (lf 138001058545686) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 1071967771384430604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 14497021984) (lf 4630585349)) (node (lf 97318390243469) (lf 125357211287616) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 112157300260940) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 134704671359024) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302663) (lf 981896874993221643) (lf 130855172767814) (lf 1302663)) (node (lf 136352328261784) (lf 1008900880973856812) (lf 136352328261784) (lf 136352328261784)) (node (lf 6913024067) (lf 136347898544214) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 6124985639985762959368) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926090784102505085681668) (lf 918844280247222324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093924) (lf 1103509461182251016) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440987) (lf 999917873659625480) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 837755301054070812) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 102263037968442) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 16443179040) (lf 1728691) (lf 1728691)) (node (lf 136348502523915) (lf 8560027921910960783380) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 13221798021) (lf 9060384820) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 11879702699) (lf 13690912844) (lf 11879702699) (lf 11879702699)) (node (lf 52232909905995) (lf 1008918475173527628) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 1103489673596534846) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 8456405003) (lf 1044953873959944260) (lf 270353)) (node (lf 8523358271) (lf 900814490588217388) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304034852) (lf 1035951068054077536) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 7305586267904576503816) (lf 3424565) (lf 3424565))) (node (node (lf 7969822186296669536392) (lf 8412616101106624823320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 47833655337027) (lf 5772050484) (lf 47833655337027) (lf 47833655337027)) (node (lf 893029) (lf 1130514566540247052) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 8191020978444014092300) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275619) (lf 1026906485403975708) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 105560230494272) (lf 121509793849541) (lf 121509793849541)) (node (lf 1040503) (lf 134702523777060) (lf 1040503) (lf 1040503)) (node (lf 1008889885857349643) (lf 7453376399873705295892) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 684626317392527492) (lf 102263641784378) (lf 7453376409769309945894) (lf 684626317392527492)) (node (lf 864788446912544912) (lf 15033172054) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738461) (lf 1008926169741606996) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 1130531062973005892) (lf 3326223) (lf 3326223))) (node (node (lf 1466515) (lf 119855223881739) (lf 1466515) (lf 1466515)) (node (lf 141300197744817) (lf 1035922479141011500) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400238713586335782) (lf 675614718748180488) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3440961) (lf 6272640657369000624136) (lf 3440961) (lf 3440961))) (node (node (lf 1279039888305586188) (lf 8265123213309972791320) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 1026940568519524404) (lf 1646665) (lf 1646665)) (node (lf 7315726385) (lf 1130507970007253012) (lf 7315726385) (lf 7315726385)) (node (lf 3391859) (lf 1071950179198124044) (lf 3391859) (lf 3391859))) (node (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1026926276613275712) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 1103478676869480486) (lf 141303956054201) (lf 141303956054201)) (node (lf 85767678558219) (lf 972868789043773462) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1597573) (lf 13690830855) (lf 1044953870872936470) (lf 1597573)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9150593976835685220424) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 1130507971483648042) (lf 2105581) (lf 2105581))) (node (node (lf 918820095555379332) (lf 109956800512011) (lf 118760007991358) (lf 918820095555379332)) (node (lf 3422871575) (lf 15301853284) (lf 3422871575) (lf 3422871575)) (node (lf 1153045214564942040) (lf 119853881704534) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244321) (lf 130857453920360) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 8412417942723020161048) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 864793387331960884) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 891787500862357512) (lf 7047274597) (lf 7047274597)) (node (lf 3375445) (lf 130854232850440) (lf 3375445) (lf 3375445))) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 128107668906121) (lf 7527172404258653405242) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007267) (lf 1130514567211335702) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 828744804740546580) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483200005) (lf 837764092583575563) (lf 891820483057057824) (lf 2483200005)) (node (lf 792728653582860428) (lf 12885934144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672278) (lf 1008918473160179788) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 138004682637360) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 112157300195339) (lf 15973679288) (lf 1695903)) (node (lf 1414197357364863026) (lf 7084387488397454164012) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15369789635) (lf 1008926171754922074) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 7231790284410349322248) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462613) (lf 136349643374616) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840311491) (lf 1008916274136809524) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080077512) (lf 666609718516678668) (lf 136355080077512) (lf 136355080077512)) (node (lf 3318163) (lf 5534689831825006821388) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 918820093004709916) (lf 6644097059) (lf 6644097059)) (node (lf 981897982156300482) (lf 900825485704495168) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 958565) (lf 134703462531104) (lf 958565) (lf 958565)) (node (lf 774702701744422923) (lf 8191120062033862934548) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 319495) (lf 119852807651339) (lf 828759099599880230) (lf 319495)) (node (lf 11745452199) (lf 13691076684) (lf 11745452199) (lf 11745452199)) (node (lf 1558312547387064394) (lf 1035940071595622476) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293449) (lf 134704671473726) (lf 3293449) (lf 3293449))) (node (node (lf 11879456905) (lf 123151745466379) (lf 1044953874094161990) (lf 11879456905)) (node (lf 105565935583406) (lf 8412634126500250615852) (lf 105565935583406) (lf 105565935583406)) (node (lf 130307766132901) (lf 1117018059967381604) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359031) (lf 747672307484590088) (lf 3359031) (lf 3359031))) (node (node (lf 14698143901) (lf 8043699234030272217112) (lf 14698143901) (lf 14698143901)) (node (lf 98530627489893313900199942) (lf 126450682986548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 138004682342412) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7305586270103599759372) (lf 3359083) (lf 3359083))) (node (node (lf 125905692565667) (lf 11543150636) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 105560230510656) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 1103490771363348516) (lf 16712130791) (lf 16712130791)) (node (lf 10469212167) (lf 999917874464931860) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 900803498022609030) (lf 102261695397899) (lf 7305703380186586021930) (lf 900803498022609030)) (node (lf 105564995944592) (lf 16643981398) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825498701911) (lf 1117012562409111636) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 1103503967784779846) (lf 3326229) (lf 3326229))) (node (node (lf 46732801122323) (lf 1035951068658057312) (lf 46732801122323) (lf 46732801122323)) (node (lf 140750441922744) (lf 8265123224305089069100) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777063) (lf 134699301470216) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457347) (lf 7231871349203642138632) (lf 3457347) (lf 3457347))) (node (node (lf 10537312397) (lf 981868290106933272) (lf 10537312397) (lf 10537312397)) (node (lf 7047028807) (lf 119855223881780) (lf 7047028807) (lf 7047028807)) (node (lf 974965) (lf 134704671129620) (lf 974965) (lf 974965)) (node (lf 3252619) (lf 118759604977676) (lf 3252619) (lf 3252619))) (node (node (lf 1400875) (lf 13422362676) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8043699260418551283784) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812229816) (lf 138001058676774) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 1008892084880637963) (lf 855785094336987158) (lf 1008892084880637963) (lf 1008892084880637963)))))) (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 130854232965142) (lf 286725)) (node (lf 90068884532267569981440010) (lf 15033172020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 981894675970031688) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007723) (lf 1103492970520854566) (lf 1007723) (lf 1007723))) (node (node (lf 42334217805837) (lf 105562176667712) (lf 118759605272624) (lf 42334217805837)) (node (lf 3557187603) (lf 14630600794) (lf 3557187603) (lf 3557187603)) (node (lf 123160269373646) (lf 123153758814292) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326231) (lf 138003206455370) (lf 3326231) (lf 3326231))) (node (node (lf 46732801122309) (lf 123154363039840) (lf 46732801122309) (lf 46732801122309)) (node (lf 5033730115) (lf 981879285223211052) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1130494775062216712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 8560036922513145774088) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 57729259970569) (lf 125352782102580) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 138004682407956) (lf 974931) (lf 974931)) (node (lf 3473785) (lf 7305793435686459179020) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 1106006) (lf 891803990382395424) (lf 1597587)) (node (lf 11068532859376786243596) (lf 12483280954) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 46734814781461) (lf 1117002666804592712) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058959936815324) (lf 138004682588202) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 385055) (lf 1026930675263766600) (lf 118760410644548) (lf 385055)) (node (lf 1396180759026647062) (lf 1032298) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 140752589652184) (lf 1117015860944044118) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227941) (lf 6124949611188743929864) (lf 3227941) (lf 3227941))) (node (node (lf 83573018345606) (lf 102264782405656) (lf 83573018345606) (lf 83573018345606)) (node (lf 55530505150531) (lf 105558753935412) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047258185) (lf 1103492968507588616) (lf 7047258185) (lf 7047258185)) (node (lf 3539285) (lf 972885280778911752) (lf 3539285) (lf 3539285))) (node (node (lf 53330676293657) (lf 981870486713958428) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044953874296242312) (lf 981886979388653626) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023635) (lf 1130531059885998102) (lf 2023635) (lf 2023635)) (node (lf 3473791) (lf 101165002129428) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074084997) (lf 94567060717612) (lf 127557845188640) (lf 11074084997)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 136903761928345) (lf 8265123241897275113548) (lf 136903761928345) (lf 136903761928345)) (node (lf 3318163) (lf 138002266783818) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 119852807913483) (lf 999917877283504190) (lf 2214731789)) (node (lf 12819325099) (lf 8043645201829859950636) (lf 12819325099) (lf 12819325099)) (node (lf 1876069) (lf 1117012562409242714) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 1071938084301602824) (lf 3522861) (lf 3522861))) (node (node (lf 101715094446217) (lf 83569997676568) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026932878649893058) (lf 112155958018100) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13355992207901063725098) (lf 1130494775330652172) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3490145) (lf 6493920523659648335884) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 1026906483659030556) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 8412634137495366893632) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 134705073340448) (lf 2023543) (lf 2023543)) (node (lf 918817891967762443) (lf 118759605043220) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 1630343) (lf 136348502523956) (lf 909828290939273254) (lf 1630343)) (node (lf 16040583343) (lf 15033172052) (lf 16040583343) (lf 16040583343)) (node (lf 14698569931) (lf 1117004866230616140) (lf 14698569931) (lf 14698569931)) (node (lf 3260685) (lf 134706147868734) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 9060728918) (lf 1044957173837004894) (lf 10134659219)) (node (lf 1581121) (lf 981879282807242796) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 134701181263908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 909801896485847048) (lf 3440955) (lf 3440955))) (node (node (lf 102265185861778) (lf 1116976278525345816) (lf 102265185861778) (lf 102265185861778)) (node (lf 127007083520195) (lf 123151745466420) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307430383788) (lf 1103472078591655956) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539307) (lf 828753600296828940) (lf 3539307) (lf 3539307))) (node (node (lf 1026915284114751620) (lf 11543412780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 8486484164185122619456) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307161204) (lf 1103503965503078436) (lf 206716307161204) (lf 206716307161204)) (node (lf 837755296490422283) (lf 999881586956828694) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 548875) (lf 425995) (lf 972885281718435862) (lf 548875)) (node (lf 95669055742114) (lf 16643981364) (lf 95669055742114) (lf 95669055742114)) (node (lf 794701) (lf 1117002666804412488) (lf 794701) (lf 794701)) (node (lf 2056379) (lf 1103503965637296166) (lf 2056379) (lf 2056379))) (node (node (lf 95118293082253) (lf 1008911876090232843) (lf 7453340386469849055280) (lf 95118293082253)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 123160269275294) (lf 126450951569492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375389) (lf 134706147967050) (lf 3375389) (lf 3375389))) (node (node (lf 86321931657363) (lf 136348502524010) (lf 86321931657363) (lf 86321931657363)) (node (lf 13356277955) (lf 1026915280154820652) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 134702523547656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 7453277314084833198088) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 10469670940) (lf 6375596055) (lf 6375596055)) (node (lf 110514274869385) (lf 136347898544180) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007667) (lf 1130496975025029142) (lf 1007667) (lf 1007667)) (node (lf 3219847) (lf 8560181039900245147660) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 15436144742) (lf 104465953177632) (lf 872488965)) (node (lf 95119232770189) (lf 12885606464) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685190164) (lf 981896874993287244) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884496544902398014) (lf 1103489672657010736) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302673) (lf 109959619084299) (lf 118760544862278) (lf 1302673)) (node (lf 136352328261784) (lf 918828887084269612) (lf 136352328261784) (lf 136352328261784)) (node (lf 6778806339) (lf 126452293746774) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 8190984947447971807240) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768341) (lf 10201235480) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 105560230330420) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659657) (lf 138003205914632) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490135) (lf 8191246156226359771144) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972919820304) (lf 85770363109404) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 981886981804605498) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 138000118136864) (lf 2056371) (lf 2056371)) (node (lf 1105931) (lf 828752501322055700) (lf 1105931) (lf 1105931)))) (node (node (node (lf 13221601413) (lf 109960223064116) (lf 882806693040783396) (lf 13221601413)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (node (lf 136354006106264) (lf 981896877409255500) (lf 136354006106264) (lf 136354006106264)) (node (lf 3482023) (lf 134705074077790) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 7114227723) (lf 8191246189211708604484) (lf 3288473609)) (node (lf 4362592315) (lf 7527172396562072010796) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 9150612004428334268512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 6493929528659879837704) (lf 3309873) (lf 3309873))) (node (node (lf 828746454143238280) (lf 7527172385566955733016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026932878448541828) (lf 112157300195380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742821) (lf 891789699885613068) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 7305577262904345001996) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 1008892085552283676) (lf 15235113123) (lf 15235113123)) (node (lf 7315497029) (lf 981890277923520576) (lf 7315497029) (lf 7315497029)) (node (lf 991351) (lf 1103473179177041956) (lf 991351) (lf 991351)) (node (lf 83568655269899) (lf 7305766418486741418004) (lf 83568655269899) (lf 83568655269899)))) (node (node (node (lf 9740205138888510980100) (lf 900822184887795723) (lf 130854233096230) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 16643981396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853149) (lf 7114244180) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1103503967650562116) (lf 3244303) (lf 3244303))) (node (node (lf 1237139) (lf 1026940568519524363) (lf 1237139) (lf 1237139)) (node (lf 175926222913568) (lf 1116987273641623596) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 1130480481410842632) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 130851010773000) (lf 3350935) (lf 3350935))) (node (node (lf 119859250970770) (lf 83569997955096) (lf 119859250970770) (lf 119859250970770)) (node (lf 1035937878814244998) (lf 136347495612468) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407076245678) (lf 1103478675661520916) (lf 131407076245678) (lf 131407076245678)) (node (lf 3457393) (lf 7305676342096147333132) (lf 3457393) (lf 3457393))) (node (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 647243) (lf 1008911876761583680) (lf 647243) (lf 647243)) (node (lf 136905775325369) (lf 138004682539044) (lf 136905775325369) (lf 136905775325369)) (node (lf 85770967351324) (lf 8560027923010472411158) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1106053) (lf 12885426187) (lf 8560181045397803286550) (lf 1106053)) (node (lf 1417261) (lf 12482936890) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 109959619199048) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 138004682555430) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835717) (lf 105562176995392) (lf 130856380661808) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 126459138850916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556818464) (lf 136347898544212) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522845) (lf 16443621592) (lf 3522845) (lf 3522845))) (node (node (lf 83572884127876) (lf 85772107743256) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624729795) (lf 1116987273641803820) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1130507969201946632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 118759604944904) (lf 3178833) (lf 3178833))) (node (node (lf 1826975) (lf 125354795368476) (lf 1826975) (lf 1826975)) (node (lf 128107668906181) (lf 8043645209526441345082) (lf 128107668906181) (lf 128107668906181)) (node (lf 111830139851395718072385586) (lf 1130507970141470742) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 999917873928060940) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 127555697704992) (lf 1409392645)) (node (lf 130304007577765) (lf 126456722931776) (lf 130304007577765) (lf 130304007577765)) (node (lf 65427317907479) (lf 1117004865827668044) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248821441) (lf 138003206242352) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433735) (lf 1008918473160097803) (lf 1044946176573243466) (lf 1433735)) (node (lf 1531963) (lf 1026915279751774252) (lf 1531963) (lf 1531963)) (node (lf 7181459523) (lf 8412724223781565628506) (lf 7181459523) (lf 7181459523)) (node (lf 3162411) (lf 6493920521460625080328) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527685140) (lf 125354526933016) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 97926681079912863791333380) (lf 109956800512052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 1130531058946473992) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473755) (lf 1044953869933412360) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 864776895999770652) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 1116994970625966138) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 16845832224) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 702645113813434392) (lf 828753600833699860) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1105927) (lf 5637570571) (lf 999917875538673700) (lf 1105927)) (node (lf 11879702695) (lf 119860458373196) (lf 11879702695) (lf 11879702695)) (node (lf 12765696389844703002698) (lf 1026932872340865100) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 1103490773108179006) (lf 3211529) (lf 3211529))) (node (node (lf 401425) (lf 119855827861590) (lf 1071984267817189444) (lf 401425)) (node (lf 8523341883) (lf 900814491930394668) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 123153758896224) (lf 130307766132963) (lf 130307766132963)) (node (lf 3473717) (lf 972859992011096072) (lf 3473717) (lf 3473717))) (node (node (lf 972878684850667656) (lf 900803495471939608) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 47834058006599) (lf 119852807913524) (lf 47834058006599) (lf 47834058006599)) (node (lf 893005) (lf 134704671064076) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 8559955859918876213260) (lf 3408231) (lf 3408231))) (node (node (lf 55528894341157) (lf 1035913683316555804) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871749) (lf 1116998268757901376) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 1130507971080994852) (lf 7986798679) (lf 7986798679)) (node (lf 1035911486239457304) (lf 972886381095862292) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 7379382255801213173892) (lf 102260353220619) (lf 972886382303821862) (lf 7379382255801213173892)) (node (lf 105564995961004) (lf 15301640278) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826911) (lf 1026940568519524436) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 134706147917892) (lf 3195157) (lf 3195157))) (node (node (lf 1728659) (lf 1026943867054456839) (lf 1728659) (lf 1728659)) (node (lf 141300197695665) (lf 94565114232876) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 1103464381204840456) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506497) (lf 6494001586253917896712) (lf 3506497) (lf 3506497))) (node (node (lf 156132798865420) (lf 8412697165899917639704) (lf 156132798865420) (lf 156132798865420)) (node (lf 4899528773) (lf 1035947767908483124) (lf 4899528773) (lf 4899528773)) (node (lf 892977) (lf 1103490770289606676) (lf 892977) (lf 892977)) (node (lf 3424627) (lf 7305703363693911605260) (lf 3424627) (lf 3424627))) (node (node (lf 126455045701766) (lf 11543756844) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 1116998268758081600) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 1130500274633703462) (lf 136904835801273) (lf 136904835801273)) (node (lf 981870486713761803) (lf 972870988067061782) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1204359) (lf 13691314252) (lf 130856380448790) (lf 1204359)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 8486529204579442917448) (lf 5839151171) (lf 5839151171)) (node (lf 2105565) (lf 1130512369530224682) (lf 2105565) (lf 2105565))) (node (node (lf 918828891648401540) (lf 109960223178824) (lf 999903583229689918) (lf 918828891648401540)) (node (lf 4228177943) (lf 15435907174) (lf 4228177943) (lf 4228177943)) (node (lf 123709958095064) (lf 1117012562409111638) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277089) (lf 134706148212840) (lf 3277089) (lf 3277089))) (node (node (lf 5838675991) (lf 9150287705672744402968) (lf 5838675991) (lf 5838675991)) (node (lf 15235375299) (lf 981886979388424244) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 1103490769484300296) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 7231979435594699227144) (lf 3391829) (lf 3391829))) (node (node (lf 35736342749213) (lf 10470015004) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044953874296258756) (lf 900822188511789114) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007251) (lf 134704671146006) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 7231799298206673846292) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 864785690750451723) (lf 1044942872669356064) (lf 4630683653)) (node (lf 1062946280693907620) (lf 112163608428616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419007622332438) (lf 1026932871938097228) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 134702926594110) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 112158642372619) (lf 1044957171689521246) (lf 1695919)) (node (lf 1414197357364863018) (lf 837764095804915756) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 15369789603) (lf 1026940568922259546) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 7305577260705321746440) (lf 3375405) (lf 3375405))) (node (node (lf 119307280507029) (lf 10201579544) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840344261) (lf 109958276907060) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930564976683) (lf 1103463281961631756) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342687) (lf 666609712812425228) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 981870486714220572) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 900825487046672448) (lf 113263389532354) (lf 113263389532354)) (node (lf 958549) (lf 138001997414432) (lf 958549) (lf 958549)) (node (lf 83571943833624) (lf 7305703368091958116372) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 581639) (lf 123154362794036) (lf 7305703377987562766374) (lf 581639)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 14832853195) (lf 9150621000632472748108) (lf 14832853195) (lf 14832853195)) (node (lf 3326217) (lf 138003206357054) (lf 3326217) (lf 3326217))) (node (node (lf 96766755176584) (lf 125351037157387) (lf 130856380842054) (lf 96766755176584)) (node (lf 105565935583390) (lf 918828889097732140) (lf 105565935583390) (lf 105565935583390)) (node (lf 128108474179749) (lf 125352782151780) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408183) (lf 792708304429383688) (lf 3408183) (lf 3408183))) (node (node (lf 12550643859) (lf 918817895323631640) (lf 12550643859) (lf 12550643859)) (node (lf 98531217785703672605851654) (lf 7114227764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 1103464382010146836) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 7453160222693544607756) (lf 3391851) (lf 3391851))) (node (node (lf 125905692565637) (lf 102266124582956) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 1116998268757917760) (lf 130305886822541) (lf 130305886822541)) (node (lf 16645021926) (lf 1130512369127571492) (lf 16645021926) (lf 16645021926)) (node (lf 10469212171) (lf 1044953870738718740) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 106507) (lf 102263037575179) (lf 7453340383171314171946) (lf 106507)) (node (lf 1466419) (lf 1032278) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 119855223881812) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 1130525565549002822) (lf 3162391) (lf 3162391))) (node (node (lf 29139004497941) (lf 123154362876000) (lf 29139004497941) (lf 29139004497941)) (node (lf 140750441922736) (lf 8412697176895033917484) (lf 140750441922736) (lf 140750441922736)) (node (lf 135805324288199) (lf 137997836353544) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 7305658325498614562824) (lf 3195205) (lf 3195205))) (node (node (lf 14832345229) (lf 9150593950447406153752) (lf 14832345229) (lf 14832345229)) (node (lf 4899528713) (lf 123152416636980) (lf 4899528713) (lf 4899528713)) (node (lf 958563) (lf 138003206012948) (lf 958563) (lf 958563)) (node (lf 3375481) (lf 1044936278015803404) (lf 3375481) (lf 3375481))) (node (node (lf 58827831877675) (lf 13690830900) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 8265060189303468556360) (lf 16040714443) (lf 16040714443)) (node (lf 9187586568371679461560) (lf 1130507971215212582) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 1026906483658555403) (lf 882806692101259286) (lf 1026906483658555403) (lf 1026906483658555403)))))) (node (node (node (node (node (lf 548869) (lf 11543830572) (lf 7305766419586253045782) (lf 548869)) (node (lf 102815948431523) (lf 15301640244) (lf 102815948431523) (lf 102815948431523)) (node (lf 647241) (lf 1008916274136907848) (lf 647241) (lf 647241)) (node (lf 1007707) (lf 1130514568285077542) (lf 1007707) (lf 1007707))) (node (node (lf 80999653353768227677749252) (lf 105558888153099) (lf 1044936280431722544) (lf 80999653353768227677749252)) (node (lf 483379) (lf 136354072559706) (lf 483379) (lf 483379)) (node (lf 1008928926708908190) (lf 125351439925332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408153) (lf 1103503968053215306) (lf 3408153) (lf 3408153))) (node (node (lf 83417800140907063963435012) (lf 123153758814219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033746499) (lf 1008900881645305900) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 1130496974085505032) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 7231889363602151653384) (lf 3227975) (lf 3227975))) (node (node (lf 4228128799) (lf 10469408796) (lf 4228128799) (lf 4228128799)) (node (lf 7047028745) (lf 126452293746740) (lf 7047028745) (lf 7047028745)) (node (lf 974899) (lf 137998775877654) (lf 974899) (lf 974899)) (node (lf 3506553) (lf 8560172032700990390284) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 15033171975) (lf 118758396182560) (lf 1597603)) (node (lf 97318390292645) (lf 109964048269376) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531287650685304900) (lf 109959619362888) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69826975096895) (lf 134702523875376) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 647199) (lf 1026930672914726923) (lf 999906881764573252) (lf 647199)) (node (lf 136902151184537) (lf 16644030584) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 123153758814294) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 6493884492663606050824) (lf 3309861) (lf 3309861))) (node (node (lf 86871620378758) (lf 105563317338136) (lf 86871620378758) (lf 86871620378758)) (node (lf 55531042021443) (lf 981890277923356724) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 909801899774525448) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359063) (lf 8560172030501967134728) (lf 3359063) (lf 3359063))) (node (node (lf 87045020344130017658339344) (lf 1008892084880834588) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 1026922976333447226) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 138004682424342) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 891794094777696276) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221568645) (lf 94566456066059) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007624) (lf 8486484170782192386124) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326211) (lf 14497022069) (lf 3326211) (lf 3326211))) (node (node (lf 3288473613) (lf 123154362794068) (lf 1044953873557291070) (lf 3288473613)) (node (lf 12550824107) (lf 864785693569187884) (lf 12550824107) (lf 12550824107)) (node (lf 57731139264581) (lf 119855224012890) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178801) (lf 675614713043927048) (lf 3178801) (lf 3178801))) (node (node (lf 119307280490633) (lf 1116976278525083672) (lf 119307280490633) (lf 119307280490633)) (node (lf 918844288368394372) (lf 981896874993221684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288167125515646877738) (lf 1130496974353940492) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 85769021210652) (lf 12013854883) (lf 12013854883)) (node (lf 5167996997) (lf 918839884214009920) (lf 5167996997) (lf 5167996997)) (node (lf 8523817079) (lf 138003608223776) (lf 8523817079) (lf 8523817079)) (node (lf 83571944095768) (lf 999900282278887444) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 1122313) (lf 136347495333899) (lf 118759605190694) (lf 1122313)) (node (lf 1450033) (lf 15301640276) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 119852807929940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 138004682752062) (lf 3326221) (lf 3326221))) (node (node (lf 1220755) (lf 8456421387) (lf 1220755) (lf 1220755)) (node (lf 35738356162593) (lf 1008900880974118956) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041038983332) (lf 134701986570288) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 118756382867464) (lf 3473723) (lf 3473723))) (node (node (lf 119857371906194) (lf 83571340115992) (lf 119857371906194) (lf 119857371906194)) (node (lf 127007486189767) (lf 125351037157428) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040902862) (lf 1103473178103300116) (lf 16040902862) (lf 16040902862)) (node (lf 3285391) (lf 7305658327697637818380) (lf 3285391) (lf 3285391))) (node (node (lf 125355869642884) (lf 11543429164) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854107422429315212) (lf 981890278997311552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307144808) (lf 1130525563267301412) (lf 206716307144808) (lf 206716307144808)) (node (lf 864776894657298443) (lf 1044917583901622294) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548883) (lf 12482723851) (lf 8560172038198548529174) (lf 548883)) (node (lf 102266259734699) (lf 1032244) (lf 102266259734699) (lf 102266259734699)) (node (lf 794697) (lf 109959619182664) (lf 794697) (lf 794697)) (node (lf 1007725) (lf 1130525563401519142) (lf 1007725) (lf 1007725))) (node (node (lf 112710479126669) (lf 1026926274868150283) (lf 8560172052492199690288) (lf 112710479126669)) (node (lf 12550824083) (lf 15033253984) (lf 12550824083) (lf 12550824083)) (node (lf 122610177917086) (lf 126452293746772) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440925) (lf 138004682850378) (lf 3440925) (lf 3440925))) (node (node (lf 86321931657349) (lf 9060728938) (lf 86321931657349) (lf 86321931657349)) (node (lf 13624713411) (lf 9150611975841031946284) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 101164197568520) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 855785093397463048) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 10469687324) (lf 6375858207) (lf 6375858207)) (node (lf 128107668906183) (lf 7379562422871689527354) (lf 128107668906183) (lf 128107668906183)) (node (lf 811091) (lf 1103478675795738646) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 1071965572361142284) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 107764488110112) (lf 1409359877)) (node (lf 130303739125925) (lf 119859653066816) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641470535) (lf 1008918473160163404) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884831944766) (lf 1103490772168654896) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1433745) (lf 112155823800331) (lf 999907981276201030) (lf 1433745)) (node (lf 16644513944) (lf 94563637559340) (lf 16644513944) (lf 16644513944)) (node (lf 6778806307) (lf 136347495776342) (lf 6778806307) (lf 6778806307)) (node (lf 3260711) (lf 5534689829625983565832) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 10201251864) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 1116998268757737524) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915977) (lf 1103503963624030216) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359067) (lf 8560181037701221892104) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919787536) (lf 7084387479601361141788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 1026922976736215098) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 134701985955872) (lf 1859795) (lf 1859795)) (node (lf 9060401163) (lf 7305649324896429572116) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 11074183301) (lf 109955995041803) (lf 891813892295540772) (lf 11074183301)) (node (lf 4228243499) (lf 13422805064) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454455960) (lf 1008918473831350348) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3514795) (lf 134705745166440) (lf 3514795) (lf 3514795))) (node (node (lf 139273) (lf 136348502523988) (lf 8560181070686570725444) (lf 139273)) (node (lf 69823350956091) (lf 900814489246040108) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076773038304280612) (lf 1026943868799320160) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 828744803935240200) (lf 3375413) (lf 3375413))) (node (node (lf 972861642219094152) (lf 900803493995544600) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026932878649892996) (lf 1117004865827602484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315742797) (lf 1103490769752735756) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 7453151215494289850380) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 1008892086894460956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167947789) (lf 1008911876090396736) (lf 5167947789) (lf 5167947789)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679)) (node (lf 981868287690473483) (lf 7305793440084505690132) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 9740205143287027277830) (lf 918836583665713163) (lf 7305766428382346068006) (lf 9740205143287027277830)) (node (lf 106114751783085) (lf 1032276) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305037) (lf 136347495612500) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1130525565414785092) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 119853881704459) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 94566456393772) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 1103463281693196296) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 7231862342004387381256) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 1116976278525362200) (lf 1286173) (lf 1286173)) (node (lf 1035941177416278150) (lf 8456421428) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407076245678) (lf 134702523645972) (lf 131407076245678) (lf 131407076245678)) (node (lf 3482023) (lf 7453250294686092181516) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427555) (lf 126455380754476) (lf 127005338427555) (lf 127005338427555)) (node (lf 647239) (lf 1008911878103760960) (lf 647239) (lf 647239)) (node (lf 141303956185305) (lf 1103475378334548006) (lf 141303956185305) (lf 141303956185305)) (node (lf 85767544340491) (lf 828753600967917590) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 972888580253368342) (lf 1204357)) (node (lf 26941055131685) (lf 12482953274) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 981894677043822664) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 1103478677137915946) (lf 2056413) (lf 2056413))) (node (node (lf 112711552966797) (lf 105561572507659) (lf 882809992917844030) (lf 112711552966797)) (node (lf 11363716796102272647188) (lf 15301689444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025212121) (lf 1008926169741606998) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 1103509466953613406) (lf 3178785) (lf 3178785))) (node (node (lf 85771907383428) (lf 7084252369413516525592) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161600707) (lf 94566456573996) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1103489669972656136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 999900281473581064) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 126454307012636) (lf 12819095703) (lf 12819095703)) (node (lf 119310502109321) (lf 8412580091001303466042) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023669) (lf 1103490770423824406) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 1044953870201847820) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483134469) (lf 1106046) (lf 15973416992) (lf 2483134469)) (node (lf 130304007577741) (lf 12885770304) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 112158642438220) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303889002688) (lf 1103509463866605616) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695879) (lf 1026932871938015243) (lf 122060287705182) (lf 1695879)) (node (lf 34638576115755) (lf 94565113954348) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181459491) (lf 1008926170412744794) (lf 7181459491) (lf 7181459491)) (node (lf 3195179) (lf 828743704423596040) (lf 3195179) (lf 3195179))) (node (node (lf 1261021641035644936) (lf 126454038577176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115941660810297348) (lf 109956934729780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425608) (lf 134706147426312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490139) (lf 8560289124092278980616) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 864776898818342940) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 7527172407557188288576) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 138001460477984) (lf 2007157) (lf 2007157)) (node (lf 702645106632753163) (lf 7305658332095684329492) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 73735) (lf 9060401204) (lf 1071984265669705764) (lf 73735)) (node (lf 12819243183) (lf 123158993305676) (lf 12819243183) (lf 12819243183)) (node (lf 1558312547588464722) (lf 9150611993433217990732) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3227913) (lf 1130512370872401982) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 119852807929867) (lf 1071967775276744774) (lf 9731940489)) (node (lf 8523341871) (lf 918828887621337132) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425541) (lf 1117015861346893920) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506485) (lf 8559964864919107715080) (lf 3506485) (lf 3506485))) (node (node (lf 972878684850651272) (lf 900803496814116888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 56630687899719) (lf 123151745450036) (lf 56630687899719) (lf 56630687899719)) (node (lf 892973) (lf 1103509461450686476) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 1071938084570038284) (lf 3424615) (lf 3424615))) (node (node (lf 10773132750418740527108) (lf 1116978477548781596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 105561572671552) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 1103489671851704356) (lf 974951) (lf 974951)) (node (lf 1116976279532273688) (lf 8191246162823429537812) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 900799099506311300) (lf 981886979388424203) (lf 8560181054193896308774) (lf 900799099506311300)) (node (lf 97318457409680) (lf 15435874390) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690034775) (lf 1035947767908483156) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 1130514570432561222) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 1026943869403299936) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 1116987273641639980) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726957799) (lf 675614719150833672) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522881) (lf 828753600028393480) (lf 3522881) (lf 3522881))) (node (node (lf 156132597465100) (lf 981868288764755992) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729259987013) (lf 119853881704500) (lf 57729259987013) (lf 57729259987013)) (node (lf 860209) (lf 1130512368053829652) (lf 860209) (lf 860209)) (node (lf 3473779) (lf 855785093665898508) (lf 3473779) (lf 3473779))) (node (node (lf 126455515504774) (lf 12482723892) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989319) (lf 105561572851776) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360920) (lf 134702523793446) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 1008892084880637959) (lf 7305703369191469744150) (lf 1008892084880637959) (lf 1008892084880637959))))) (node (node (node (node (lf 1335431) (lf 13690830859) (lf 891802890870751264) (lf 1335431)) (node (lf 11068532859376786292772) (lf 126456320278586) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 9150611991234194735176) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1130514568553513002) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 981894675969933323) (lf 1044939579503476798) (lf 253969)) (node (lf 7986274327) (lf 136354877866086) (lf 7986274327) (lf 7986274327)) (node (lf 1153045214564942040) (lf 119855223881814) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326241) (lf 5460866824533992112136) (lf 3326241) (lf 3326241))) (node (node (lf 5838659603) (lf 702645113209454616) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 102263037575220) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 891787501265010696) (lf 8121032807) (lf 8121032807)) (node (lf 3424597) (lf 972881982243979272) (lf 3424597) (lf 3424597))) (node (node (lf 35736342732825) (lf 774704904928591900) (lf 35736342732825) (lf 35736342732825)) (node (lf 972888033719779464) (lf 918836585679126586) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007219) (lf 138003206029334) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 7305586274501646270484) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 94563771711499) (lf 118760543928352) (lf 4630814725)) (node (lf 1062946280693907596) (lf 13422461000) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930377) (lf 112157300277324) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 138001461477438) (lf 3227907) (lf 3227907))) (node (node (lf 927837191354318982) (lf 9060401236) (lf 130857454469224) (lf 927837191354318982)) (node (lf 1414197357163462698) (lf 837764097147093036) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 15504007363) (lf 9150612001129799385178) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 7453151213295266594824) (lf 3391789) (lf 3391789))) (node (node (lf 101715094462601) (lf 8043555118842196099096) (lf 101715094462601) (lf 101715094462601)) (node (lf 112713432342661) (lf 1117002666804314164) (lf 112713432342661) (lf 112713432342661)) (node (lf 58830516477995) (lf 666609718919331852) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375457) (lf 6051198665889813790732) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 1026906483659014172) (lf 11476967587) (lf 11476967587)) (node (lf 119860593524939) (lf 918839882737614912) (lf 119860593524939) (lf 119860593524939)) (node (lf 958517) (lf 138002265882656) (lf 958517) (lf 958517)) (node (lf 837753097467133963) (lf 855785094202769428) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 1122439) (lf 125351036878859) (lf 855785095410728998) (lf 1122439)) (node (lf 16040452267) (lf 13691240524) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066955) (lf 1035940072937799756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 1103503967247908926) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 9060565078) (lf 8560289158177139441734) (lf 1204243)) (node (lf 864796144299262110) (lf 9150503889449974857772) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041039229124) (lf 1117018060370149476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 101164196823048) (lf 3424567) (lf 3424567))) (node (node (lf 14698127507) (lf 981868287690965016) (lf 14698127507) (lf 14698127507)) (node (lf 98531217821732469624815622) (lf 136347495596084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 1130485979774369812) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 972859992279531532) (lf 3441003) (lf 3441003))) (node (node (lf 94569074278532) (lf 105564659515436) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472097464516) (lf 105561572687936) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 1103492970386636836) (lf 2039929) (lf 2039929)) (node (lf 774704900767711243) (lf 101165136347158) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 352267) (lf 918839882200645643) (lf 8191210146121038413866) (lf 352267)) (node (lf 434227) (lf 123159932829786) (lf 434227) (lf 434227)) (node (lf 69825364418639) (lf 1035951066443415636) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 1103509465343000646) (lf 3211543) (lf 3211543))) (node (node (lf 46731190542357) (lf 123152416636939) (lf 46731190542357) (lf 46731190542357)) (node (lf 140750441873584) (lf 8486484153190006341676) (lf 140750441873584) (lf 140750441873584)) (node (lf 135805324288167) (lf 1103472077786349576) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 7453232278088559411208) (lf 3227973) (lf 3227973))) (node (node (lf 121506572181645) (lf 1008889887871205400) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 1117015860944044084) (lf 57729259986953) (lf 57729259986953)) (node (lf 958547) (lf 1103509461987557396) (lf 958547) (lf 958547)) (node (lf 3408249) (lf 7305766414088694906892) (lf 3408249) (lf 3408249))) (node (node (lf 58827831894059) (lf 688180) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 9150503904843137646664) (lf 14966972615) (lf 14966972615)) (node (lf 9445854496202495295672) (lf 1103489671985922086) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 85769020735499) (lf 891813891356016662) (lf 85769020735499) (lf 85769020735499)))))))
set_option maxRecDepth 524288 in
private def p30554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e60568278a457036491552378e321bb43335235809e0452919c25504f1476606c823323b148c63c086f2a45f071412d8212a45b1cec321522b846609da914c25503e1178e2f192278c221dfc3c98790a44b0df48c7c0a9231e01aa911c017008248860c0816aa38b02b405991c4a43f01840728124a43b15ac6d3464f8c9e1c8a90dc255230548662e385e2a42f1e84398c7930e611e063c187808ce319c40545215a33e3652316c60d14422a9416a862ca4071cb43a387a68c5b1834510860b150a2a943008a790ba211f431687a10f261b8c901471d8f261c72909c5bf05020a52908c60d157a2c5c1678ac6a41f174423d862ca41b0a04149520b8c1a0844107802301720b728cfc191233d481e305860d240d4826305860d005a00bc6a58d73240f039c0bd816aa40b0a1c16a82ba9ac704c40978d62a4070aec1408a0aa3d30fdc1fa91e8a403064c171464981ae19228ffc2650ad547f60738d5aa2bb16fc8ae51fb83ce099430691f985c6099405d856aa2bb0a048ae46b58f161ad28fbc0d700e544e60229138a3eb02ec05e82e2a3e704c403451f18c16387c89b8e1c8d5b1dec35651ef8d36195e3bd8656a3db182c69491371a41478e02d91e2a3d704c40d351e99c0e44dc70151e78c1610cc2478e0ea2bb0a4c8ae82ba8dc31e7c37051e581a2033467e51e3805e01a28f0c78d0cc144062ca861122021dc28efc6510c59477687a8748a3b7133c8d2c595234a1d228ecc04b013147463c686b68e17016c8e846a98cd21e2c32f464980820262322c70d01521924339463b8d521ac431d86450ca61c2c8dc51d78cda02a28dcd1b900d94756054835d0cda474e3bd8706a3a306e40f651cf860e10cc1b151cd8046084a8e5d1371cf94726043826d0cc2471e3c686c8a38b010c03951c38ef61a028e0c6810ef619b2366c6450d9946e6003835ca33b1e2c33e519980b200c40658131232301a4054918fa322194a728c2611bb3018c0f84d019bb234041bc8ddc83cf079c71d860d1ca20b6a0f3d18f03ce18543068267047a09748ce518fa372079c10a860d045a08cc7128e3b00fe091c8c781830336065c74c8da71b96463402c80d123260b9416d518f8c1a463c13082e2a31f372c8dc81e7046638ec1168e251c2a016c123807f042a18348cc82db05ca463a8d3d1a70d5146fe29681e2a37b1e2c35451bb80be01ca8dcc19303ce46e412b860d1ca20b7a8ced19d042546e630a860d047e090c12e81bf042546de1fd848ea36b1e2c38151b38d2e06a28d8c1a70152464434b51af8c1a182c0b451ad85c6095c17f51ab803a02cc16e41e783ce064c8d4c60d05c546760118d5b83260b720f3c1e7233a389405c82571c76085c10c8ded1ab6012c0ef802305b9469e3c586528ceb1e3433a51a58f3e1dc2728c2ef1ca1277632286b083cf18340f382da900b0104039475d8f4207fe3c9875c83cf394417289f10c1a27748ce8e2503fe201440481e705de463c71d51a384ae036413b51a18d6202a43228670a33f18343059194a33b18348cdc25d041d079e8cc8dca83c3078400c81e6a333060c306860b030a46546d35197891e3a628cac0ed02d9464e13680a90d8e46463c58668a31f182c06a826d0d8e18ec33480a907da0fbc8c5518d8c160fdc1fa918b9d0644dc7475189a30637b28c3c0ad015e0b8a8c2c06304c2460e0de81f080f3017c03c51818f4a1db62bc864d8c9a1db28bfc5c70c5645f687b85e0a2f70194186836ca2f3006c01381dea2ef173c3cec62b0ca31e74328878f8f1e18428bac0db04ed0b76306860b02d90b6e16e80b905b545768ae86e08393071c0e485b48c9f193c3c35173834212528b8c08f07d145be3bf86d18f261b42325c7810c961bcc174516d8b7a1054214516b8baa0d5c21c5169817a123237ac6f505d5459e8b184948e8712542de84150e861c7c2145165834a0baa36dc79f0db5458e38e87930e814586301862c8da71b4c175864b0de5457e3ce915d8f3e1b3a8adc2952253184489486d28bcb16e42f25159823a0a8a3bac7750b29455e347871f8f061c7a397c72f0f3e1a32344c64f0d11455638d91538f3e1cba8a8c64b0dbe0a8a8a7c71b0e4f1e7c393514d8d1e452e3c186d2a29317648a3c11d087545162d4859b220d450e12e820aa283096c106513f8b7a1054213513d802e00941a3513b80be036c039513980be0e6c03c4489862a122289bc3f9062a0f0a89ac06506d144ce3b38682a26301941fc836b09eb13d427e85b4a25f02dc014512d8aa616ec269912b8c221d34894c7830f29070e0e081c30b69449e03283f906d144961fd83c2a24701942fb85db06e1448620180bea23f03ac211511d88de0f922ffc6330bfd446e2ed85fca233009408b511788de0fa288ac43f0bfd444e2e085fea22314ec29a85db0bf6184c2da510f80be036c03b510d80be0e6403b510b84b215b2244c3f90775121624480bb0909442630882e90f221e4c378510788e61892882c6070752153c22a91038c221cbc880c79f0f1d43fe12f820ea1fb1dfc3a5c7930e9543ee2378624a1f3181c1d4845aa1ef1df487ac79f0f3943ce2dc85cb0bc943c613181f0a1df16e42e685e4a1db182414382cd057143ae0e2825b03f143a630384770836115210fc26b0aae087a2f0c5b90bc1439e205840f18a1) (ReplayFast.packedGroup 6 0x46bc0b6801d01ce4a2c90a860b0c1a028c0b680e71ae604bc904805707d60ff420184011cb2398472b8307250d0ebe12c856b075e100405b919f1b32122c14e8e02875f100c1fe83af0c1618343418e89233e366c2198c9f05aa2e92341d281245e100c93783eb016e033c12c80a300ae182c306919f02da008c06f80e703e613a48e58dbf0e12093c3b38e211b1a35ac34184331c354a061fe9281080649bc1f582590146182c306816d0046084c941824f04a237c2941c0cf25050ebe06782590146185c305860d075e46bc0b6801d01ce4a2c90a860b0c1a028c0b680e71ae604bc904862d00ae0fac1fe84030802396473092891cad4a368d7816d003a039c945d28b017d0ebe12c80cf0ad602dc1d7848b8146182c306816d004648a21d7c48b00fe093c201926f07d6015c054866b0f1a18f420083fd04b24a3403f862d0146015c305860d1c0639dc0b681b9075e037c0738013005e35da946c40324de0ff41f591b92503381c8cf8e1d853a366a245c2590146185c305860d019e4a04917848b235e05b40738e1d24e64a2e06c81809c3b467c6c6860b0c1a028c0b680e71ad604bc017862d00ae0ff4201840124fe388470e9289875e4a1e1be843300d60d6c942d1b50ca54a0692e80cf04b20ff420184012502387493f926f04a20fac941c25923713876051860b0c1a473470e52818146182c30691cd1be149fe051860b0c1a387c8e6d1cd02d949be0c5818f233e36828dcd1b91b7f015c040864523952eb62478e60972b2eb45ca448b87d6182c1f783ed1b7e39bc2458d8724de39da93ec47b19351c463c68710a4f7094c05f4dbf8c160fc41f68dbea4f3036405f527780ae02a4334878b0ca601b40028dbca38302a48e08120a4eb182c1e1527380c6095405f52718706104a937c60b07860c3c01083bf0c2a095405f80d9222d361e1318d86a4db09542b5518980ae4622935c0b124c302f413b523d88064876131856a9beb092c1288df4a3e7176488051a1a3420f0a733c1e71ccd07de03181f6a3e300b404551e9816209e235cc6570d71472e1f68057060e472a8e7c05723970df41ae51b989d215a2747ce8f0151468601080bea3170ff42b5518989d236f274cc25f0ad53a3e336865700d93a0e1eb83a08ce719cc0544e7d9bc2399a737c60b2315386e09781209bdb015c09881209bcf02b405c82769bc3093c7124ddd8cae1c5a6eace8307e63a3a6e7c6690151371e0fc824b1c3536fe8e58e889b7b46840f647738f261dcc2ca4bad8c16183416682d317592e56305860d17d60b545ca4dad861a0d1a6d5c1490221198602b86609b4b02ec05c856a8e0f195c3654703819601be02b806e8cc300c4034435f89d215ba180c6170c2601fc0408dad23e210cc250849311b507e612782471c55028e33080a3032a064c0c180bb017202cc02b860b0e0e383c7308dc7245e032c0988e2100fe093c6d28de7006206dc8cc80690ca61e2c38186391b2a3a2489b83c31cfa009c180830f03f2004c73784e9023e0de41af4d95817602e41f98e7d1d32361e285856e8e0f1c1c05180bb017215ac70a4d45805a00bc6a292071ad1340630591e88e0f02ec05c87070ad64632383c6610326015c68087030f16194c6c380310e0e36546db47079b0e00c468087030f16194c917866100ae1c1c6d68d95819647ca383cd010e0e1dec3368183017602e402b807f049e02a4065923c9b0f3404383877b0cda064c0c180571b4a36f46ea8dab00fe093c06580a89a03198405c80b31b2a361c8c180bb00ae019c3058de1226e0f0c6ee8301061e10cc680835a9b7b48bc6d28dce9b0f365491786610326060c05d80b90166182c0f88027078636fc72c8e1f00fe361a6d2c0b90166460a6cac661017202cc02b8d951b4a13a48e78dbd0a16460c6ee4dbd817202cc8c44da5817602e405981f90ade06f46f64d95810248bc3308193030602ec05c8d950ade0204917805709d2473c2858e571b7a361c70e4d959cce372c7128d87849e4662330c0a3032a064c8cf818300ae362c6c38d951b4248bc06586611b1a01fc12780a90cd219b43c5877b0ca61c1c6d380bb0172015c2b7850b0cfa13a46cc8da506fe46e26a5c2e504f119f605d80b909f615ba051c0a3233e02ec05c921c84e7085413946618c160fd41fb8d9b226e3662051c1930172015c305860d053a48246db80cb026201a432986550f161e34334867d0cc249ac0518249049a38ac70d920b24c2084c10a8d4b0046021c0b7816aa4d7064c6db813101960654730818300ae182c9358d7301c204842198e57226e396404083f5015149ae0c98db701960654730818300ae481c6a5807d247d49a612b92008d771cec35d526780c2066409146ff8ef61bfa932c1bf047d049603081248e1b1bb4386526385de09e2930c60d0452083a92fc0e50229497612c856a8d531aa4054525b82560aba92cc04b045a495e0df81dea46319ac05442eda4620bb292ac0d904e5494e8f781a6a4a3015c061808700d6493e32b8662a49b106c23b8456a49711dc667524980c6486a91cc0b92471080603f8200a43316e490c52478c2e182c306825504e602b406c8169248b0b740738180a487185c305860d002e013c0259220a4830b3c174522f8c1a48ba91fc3f1015148f62b58dcaa4771e84371c7930dc5)) (q (ReplayFast.packedGroup 6 0x2e405681f100e606f4095823d013a06040a38d87056e36d2336cdbf00be467c2d485a10046039c0f881f51a720544057826300ee0e6c6d0453f9b7e017c054919f0c2e185433680ad00ee01cc33792070a7e0542337c6170c2a0f92336cdbf00be02a48cf86170c16185430691af02da039c0c08d3902a2035c03b853f872e0f7a29ec07d018e087401b80868433004c91686b08153028c40280a31b2615bc682922f03f2184c17e80a90d0634e4095814b1b0e086405c81950a7a370c15bc18b1c6a034417382b68a7b0fd46ca42b780b20204305860d056e05ac0b791b0856f018c01181f084330fb46e191af02de15bc30982fd245e07e40548d390256361c0c580590102086406882e7236108662b78e34815302048cf80a31a16479467c8cfd00b2062c173821919e2038409682b7032a34c41fa80a90cd219b43c5877b0d2e1a040d7812108ee2e5215bc0a3233e33e402c80810c1646bc0b781a70d3a1d9c33780a907d60fd42478d308433028c6838d0b19c6182c30086150c1a481c0738ced047e0b7410c9211158a06545658abb0a7a14fc15b8d309a0b028c68288059a2a1a0c4028d389b2734a43418d3902963a12682cd050d0636dc69c4d87a33e367a69ccdbf00be185c03991f7015a364a341c0e7028a471416e456f8d0615bc03192290046399c16e80bb243915be3418255245e018c30986150ade0bec923921b04822e9606c82788adf1a0c031922900460b742b78019015a01cc0a5818301761834305816b1d0a018c039812b02de0954917919f24da39f46d3805904f20b946e583ed0102034c8d8456f8d06028c6948d39014633f40c3808104aa48bc031860b0c1a361c6cc8ba509d215bc0f980bb004605b2688c0a31a211a0e34180a31a2a36fc02f80db00e638fc0518d15100b052c72e4683900a1a0a6dfc0430c2e182c30692229b2706048d74d639b7e364a402c2591a0a036c30988051ac536fe14e8dfa900b34144028db78296467c6cf829d1c15201606d805f0c2e182c3068073100a005c02192209a0b467c0518d05053a33e26d8c063230536861c8850c9b3706f41318dd89b33095427d85689b1706f40f14ba58146341c5d28d211a6a093c1f6805d060e0dec8ea4d878802361a6c2c25f0add35e602f804500ed35de24981ac9ae7035491f4d6b8cde02a26b4c13f23ed358e17d82789abf110425249af872601da354c6a90115114e16989ae856f189c15b8452975b028c69c4ba58146034c67e467984b209e2335c7670cf10da6201925c81470da4051826503cd028e30680a305c60da21d7c25705c50da6051860b0c1a0da40b68025075e39641e183fd1ccd0ebe1b4860b0c1a028c0b6801d00460ebc6fe90f11ccd0ebe1b49215075e06146db43af875e0da471592150c161834051816d01ce35cc0978d5f23c6194c3c586690492020402b80a907d60fd45d64369875e028c30583690cd648bc0fc8d45174a0e9c737860b014618348cf816d1abe009407383c307d6015c7128da71ac636126a2c3fd24392e968db926e8cd70da434180a307fa122e93a802505b90da6245919f174a122c335922f0c161834051816d01ce009401183af1abe467c6f08d4500ae35a473b8d9b1af2387c017812f00fe0da405483eb231a123c744436980c6015c334878b0ca60da26b4c48b0cd648bc305860d014605b407383af1abe467c6f08057010235a405483eb07ea465a6b4cd691b4d0da6035837303e202f41b44d698cd21e2c32980571b0a00bc09780689a8b122c1d7866b245e467c6af8e3b174a182c30680a302da039c8cf8de106a2375402b8d451c3e366c6bc8d6380fe00bc09792249a8b378402b8081015219a43c58697233e369c305860d014605b407391af02de358c6e58d0185ce069a335c6830917122c90e848b1ad6122c051860b091e0ebc245919f0146357c305860d02da039c2b5825f1bea015c3358df11a8a362c6b48e0f00fe04bc68091908cd70ebc245866b233e028c6af860b0c1a05b400e856b04be00946fa8e151b320dc46bb8e1c9b330a746cc4d77837201fc8c483f5053a3682229c453220119ae245921d0916467c6b583af1abe15ac12f866b1c3a381a6b5c0a30c16123c9374d5f819603346d8466b860e0fcc0408df50c161834051816d01ce037c8cf8057015219a4335866d0f161e343bd86530c7a1a046b58d5f1b1635a48f38e1a9abf182c30680a302da039c06f919f00ae06e4009802f053a357a6b5c60b0c1a028c0b680e7233e35ac6c68e611be1122e1d780a300ae182c30680b7017a0fac2018401019e49bc8cf816d0046039c10981f9091639dc6cc8d77010204bc05486690f16194c8f181f11c05122e1d7860d017a182c051816d0046084c0fc80e7233e100c93780b7091607cc2748dbe83f307e46e38e188917183405e860b01460ebc0b680230426039c8cf840324de033c1f580571bea395c03f80a90cd21e2c329848b1c0e366c6bc8e61825e478a245c3eb075e37d4201926f019e02f48dc43af875e399c051848b231e0954730518f875e1a0a730c6170c1618349464e579be2385614e8d8c9b7f0df406783eb017a015c6df927f1b3635e403f802f025e463a245c3af0d0602dc2454683a33e1a0a5d2c18b1b4d1a0e70a829d1b4d0ebe05186170c16183412c80cf075e) (ReplayFast.packedGroup 6 0x116623c8458a4131c8c3c385e4a40b02048d891f7882e1ccc8f8c71f085147b62e385e4a3cf097416f51e58efe17928f1c4bd097600a28efc42901ee0602110c26b044147560818176a39f1d643bb51c98c2216042f242bf8f1e0a0437082bea38f0a0415f51c5a44e17928dcc07d034605d28dbc73323671e042f251b1882e116a8d7c25d058a48028d3c01703bd37f618683892269069e0d38dfd010d4666026809aa32f0efc1e1830f222d463e02781e2a31b0c1c1bf918986ba460e942806ca2ff05c4043515d8b86078a8a2c471030144ee019837906ba44c6942806aa21b11a42378167002e026a3bac04101351ad60c880ed02c9128e2b183e6893b128c30e849c8ceb095c13b441981b6011c886420585ce061c3364203840609340dc805700fe00bc31680e10ca6195431c91bd0d6a19d438582050bae0a6c14e84b30eea0aec08586e508321d6a893c0c900720f3c0454219843207b2891c0ad04ed141e018806c890f114424345038a06141c2da4da188a2123a261cda108790c6626185b4862f0c6418b85b4a243469c0f6511b86220d1a88cc39100e944561f8870ea1e301840cb80bea1d7137429d4e89805a0e0c1e7806b1d0b493c044466b808619aa73ec25904ed39760cd8e5c9cef0c0c1ad4e6f81ca04a2733c123004a44d2730c1a9011237f68f086988df7100c6fe430b86161bea72ec265224139661ff836e9caf19dc3314e45a3de06a271fc3ff226938ee01181149c6b0a0415c4e2b879e0222712c39700f1387614986d10de20ba26dec4dd1b79386e39b84549c3308e43124e1585e21892707c6e10f1d382e18691348693009c1a44e078e1e19cc329870d00da001c1ad4e038e1e46ca6fec2650ad937d60b781168cd705148dd46418cd619026f8c01f03bd37b605682e283cb070c0f24de18cae01b26eac401061a0daa101c0cd048e085c1014dcf8c8e1b3a6e5c0452375371e2768dc386060d726dfc401017d36f6186838b069536de38a84129b6b0cf42af914509bd369e26e834a9b431cb42ca4d99832e049a6cac65700dd364e32b80689b0f0c341a54203836e00c410186b98d7201a2189c6110dee0baa188c313062216d26b9c26505c135a632886289ac7010c8dd4d398492031c01b821d135d34d607281229a6317d429c437181aa0dc2696c01b223126be03e91c88d5301f4354479f80b636f23cdc60323bd18ee02e863a8f3306148cc4797862a44c23cac0cf24e10c0623a83008f2701f4928478d8b82448a3c5c065135d1e0e0c28dec8ef70fbc8e7477980fa47c23bac60922b91dbe30492048ecf180c8bf47618b824452036c05700d901a602b806880d7015c03545458c0a15122a3c6050a8d150e30285428a8318142a044598c0e116222ac60708a913462dd84d0811701f4045420380fe080a1aec05d06b9021e03e8086876702041d9435b80ba0d6a1b1c05d06c50d8602e836083db016c0f6412180b204821d8c0810761022603e8088852f16fc14b42958b7e0a5214cc5bf053110b62de842c885716f421544298b7a10a2149c5bf0525081603f82048c53180c31442b98c120ae222dc60708b5115e3038456857f182415f42bd8c120af215dc6090575179e2dc85e6884f16f4213462b8c0618aa317c6030c5d134e2dd84d2899b16ec26644cf8b76133a3adc7830ee91d5e3c187568e571e0c39546df8f061b7a3a6c7830e991d1e3c987788d7f1e4c35f463f8ef618fa352c77b0d4919de3bd86768e1f1e2c6e746398f1618e237cc78b0e1d1bde37c86f68dd71be437546d98df21b62362c6f90d891a5637c86948d171be434547458e8e1d1239bc7470e6d1cb63a3872c8e471d1c39147138e8e1c4a349c7470d250c2e3b7830a8eb31dbc3b0474f8ede1d6239ec76f0e9d191e3cf86468e771e7c3ad46ed8dda1cf238cc6ed0e311c0637687008d4f1cec353469d8ece1a7231ec78d0c791bf63c686fc8d471e3435146118f3618423c8c7990c211de63c886108eef1e5c30847718f2a18422cac7790b291bee3bb85948c8f1dc42ca430b8df60c2a009c6470025190e32180128c831904009463f8c7e004a31ec63d002518e631c80128cdb032c02b866c9a53035c02091ba9a43018c9144d198b7e483268ac6072499342e301920e9a0f170488d45ff8b8217fa270c5c309c107d603181f483e7018c0f945f78b8217da233c60b08cd0dae032836a82530184094407580be01d203dc05f00f5048e030812289bf170c26f44e78b86139a271c5c309c513962e184e480ef017c03b45f98b8217e22fec5c10bf917ee2e085fa85931834164436d80ca0db21b7c06506dd028e05191ec9a0b0c548934cfd808a443a67cc06321d533c60518d3099db028c6964ce3814634a25cac0a31a412b2e0518d189577028c6834805814633f2361c0a319f11ade0518cf08d63028c68a4683814634d2340c55f0c4904ee09d921e8cdf04ac90f466da4a601a2334c76f0d8518b606691e2824f0184093456f808201846b4453fa38e1ada227c0af0ad90eb62b183de86e335cc24986690f161a5c13581ae856f01941b841f98bea113a0f8c47b15e102a6022913a80e702a4722856f0152467c71f8d6300e648bc0fc40738ade02a4688853f1b7e017c8cf862d0c260be430b860b0c2a18345ca83ad1ac648bc33682dd02d6))) (q (q (ReplayFast.packedGroup 6 0x4e5c79b87d5215e018c86f90688fab22a422287d491434d9c80c939d102e2284295936701ee4b4447b840f118d23de20788f6a5a30e0c9d450d9882a45aa47bc8d911f610548b5914f08552286010801520324d9c9ce834b01ee146402f90d91142231c47b832d0aa6236420a842b0e421c6c39e8727099a4b441be8f10a1b343649cec01d002a111408a5367a0324eac9b3844500ca008400a939d06964e9440b53aba6ca40649d584450f714eae9b2806100be4eac0a687c0a757017c010801527523c449ce834aa753019402f83751e254e9e03293a706fa0e0c7e753a780ca017c75e83751d754e4e030805f27254e961be838321454e769ce8828a747008400a84d906954d969b28824a1bf13b485e4f3780ca017c79b90df070e3cb279bc37d06f63cda9d0c5610c494e7e080842ca0334e5c80c539d8a6243662078816a0330194030805f1e66406486c837d00ca017c412881708620e8c1cf85310a5e146418f882b105a154c25484cd0ea24c244104e1d84fe3872785c2791e1544ee181913aa7374a249ccd30305254e5e05b80b309194d9e9b38824a7273f7c9c98eb700c2017c9cac12d1d9d4e4e0308fdf00be3b7a7efcfdf026204cc7cd4fdf9f4a04bc7ef5391803a005408a538f90520694409538d816e02d403280630bb615ac28a50af80ca42ba9c5c2e510a54e26169862f270f0ba49c2c6f70f514e0e3688294a70303848e0488591b20694442537fa6da0d2a9bec35710494dee239834690a702d405582788fc31f84429537988da1892976d2ed24254dde032806100be3ffc789813120614dd63ea87c106ae1f2a9b9c7b926e30474412536f8ac2139a9b6c06500c64dae25c8512a6d3005400f81e2a6cf1ee49b2c80b10424d8e20a9361229e45229b0c10122d94d7e1cd807aa6bb1964384837d06b64d6e003806aa6b309243cf463b8c7607b29abc5af0b66073a9aac1910282048a9a9c46d030137862098de10e2d4d4602080d700e938960238e24a69f10041b5444f8162113a9a6c3d726970c3c1dd446188c205b29a4c1c91bb14d1e02c818d0ce10c7618e85b4a68b01441a6534381e204a24dfc0d700ed26a63bb87590a8125863ac8734898f16ec36786d90c8e1e2426385e0923726a44b0891b020226fa4b0c0fd020625824d4c943135203fc5ac534180c2017c0a748538f6a1f1c08187bc8fc3214c3f081010fd9214e07f80fd10a54cfe03180be8e5f1cbc0ba533d8c1a189299dc5c90bc14ce631a8624a49b010c03c44d1865a4934215858f0b2613449818294a49b1c84392873d0db2493299bc32d266b12ac26653338b0a161c978533188e21282994c54b08f24ca42c78585265f1504996c75d0c514cae0f382650ad14ca623c854b252a1152993c58f084a1342989c4b9262549462a984ab24a2150222ac47908a94c9625885408683158c04b823e86730ce41a08028a6470b4c17552fd8b7e4bf2990c5db263f18cc2fc531d8ee24c6e8a58292a243448403653198b72471298bc71b0e4e10ea98ac0ff22d94c4e29684dea623175c2589100a61f0a1c16a92cea61b43d4315530b8b2a4c263918426a60f11cc1f253058bca1dfc2ab8746a6071cf436a530184fe03f414a52ff84fe0a52929d2530c214bf68948d18a5f712ac26752f9a5da4bde20b8428a5eb17648ac52f38dae1c8c21452f188524bbe14a92ed8db21c92975c7590dcd1db63b68776a5d31ddc39e84cca31b0fcc8c652e7a39e150a967c609259d45468a887a2a5af1b6496b52e599fa0bfa971c28122b54b8623c84568ef300b4035924f0ef14b7e3ad87a2a5bb19343bb51f1a3e21dc296dd229084d4b662dc85e10efe16263a587470b12133a96bc7890bc14b56026809ca5a7299c528832b147d4b462c1858f087145de301855122ed4b3e2a881fd0f1e1b8415c41cb839607342da52cd80fe091c33852cb837a07ca964c05b036a18e2963c08107ea1c3a962c251031e475a961c1b503ad4b060c982c502c94afe2e7862aa14b0e0c85252bd87063f0295dc40106dd089e12982768417094c11381bf04154a262a99288a573105c22b50fda1fa178295bc4ab09a14ad61e483c71e954ace2dc92b1a44e43ba957c26b22114ab62bc864d0f0944c6898835aa557485c22b52a987de0df48c18360a54f00b41e48088a54b0e0c80652a38dee1ce2950d24f010d4a7e12e80be81e703cc0b651c180b2470294ec0b1015e15aa29fc24704da14fc100529b832203b409451e783260b148f35143858a450a94cc543252f0b2c0fd82c8a52b1cdc3d387350eb215042c18628a52708dc13dc0d9013909d613d80af04e91bce8a586f2a52311cc947c09703014a365068523140d4a2e87a8628a51312a42675287882a4a1a8edc4a923b54a1e68584290e3e1e8a941c471093d046631986248227046400b8112a503154c3c7527f85960bea938c5bd0eed49be201856ca4db18cc92ec2a70bf5494e34a8176a4a313343a6875ea49b0a5c2c884d0869f16fc3bb4345868a006c1a752478eca1b1410f523f809a0f5c1878346a45f17dc2d184e0a45b09fc36c8292a4531c8c3c852258e3a1d2c266858f084d488e23e8454a443105490ec71d084d486e2a58544a42b0b3c15e42a384fe0b4c15152118eee1d642a346bd8e761af2907c6e52296484a906c4bd0051) (ReplayFast.packedGroup 6 0x120a21ac17108691f0e0558015045a02623d9c07f037218f221ac0c501110c8e02f80651e56017c03281f900c23b4c191812d1dc50c8e191805f00ca0dc4789805f00ca34745ca8373089a1f0c2fa863108de3bbc784432386e202cc00e8443086a0c8c234847102cd10d602f806506e23b8c0308ed308861264796843506e218d402f80651a3e346c05a80ab1e1615d48e287471126244c3d082e70c550c8e0fc805f00ca0dc47718d1d172a0dcc05580150942189423a87c7276a1464790832302de05c4755809b0ac60262191c1f9007a017c03280d300c23b4c0c28371092203840318efd1a3e346c02a81a90d3619dc084841506460a6c14f84390e521cb43b987870376179c3d9863e9cc305c473047c780ca017c797852910651f0e3e3837300ca017c01080150f860d1c1948f20914300d406288a086e3017c0328ee32786019402f91671e5507e675a837100ca017c75f83711d6a07e47844f1780ca017c77083751dc53c26032805f1da23c841c08f2e9da30dec2f9c3751e4d07e69d3903f029217cc1b981f89d530dd47544ec586ea3c222f9ceb506e2019402f85f31d7f3c4c6d5c3751e2117ce75a903f00ca017c2f993ad1d7917ce78b8475207e0dc46d58ebf0be536ae00e801508e236ac9d345f39e2e0dc475a8eb3086617ca759c06100be0dd476845f39d6a40fc76291ab1d6618942f988e511c614a414e87669d8b017c00e8015275e33ba75fc61b0c461282759ceb5207e018c02f8ef7275a3aca75cc1311c8b39140344eb587063ad2045c21d01153ad6032837106fa428c81f8fcf029201848058eb92075221625c84de86e30dcc0108015068e221481f801d002a4ebc1b84eb180c6017c0698eda9d5f1454208c85305eb0bd431243719e2e0dc41fb888500be0df41bd8ec31f3e017c75a84dd1d6210447574eb580fa020474f83d71d7d3abe02f80631d6606d475a80611d5e06343cf80b7016a017c274856d1d893e7e1b8837d110a0dec02f8ec3207e17d49ce4371910a3c5c9d1840f00ca017c75e83871fb20dcc7d393ab00ca01847cf805f1d7a04c47db818d019e01541e283711e9a0f5c7e992c70ca6369c3308fae86e301940308f9f00be3af40988fb7031a0fc4067805500fa00b46b586a90d3a0dc40d7938b1f793ede03180651f6e09241288fbd1f9a0bbc42953a3910a4eb481f537785a64afa6fac6d90531221678b8df5276e017c81f847500c601841be837b110a3bdc76784331dbe124c9bb84a10bde0a74471876711c94dde02f806127463b3a6facf1700ca3f0c818849300be019478993771bea40c29dbc05f1a220dcc7918021002a4066311861d068e11ac80c503f9e2e11d4032849d276e40fc9e1c49310514ede23a849d276d4f062f0916fa2de0a529dfc0b5016618d417053bd819a092438791c10ca6000c03453b9870639a29dbc37d00c2017c7738ed509264e8e21988d89e2f4edc1be8f169e6f06e43cf44d38ab6075414c930309a53c5e79b8f17276e4ee4032837307064e8c86553bb849a1c2a9dcc37d00ca42b4318863505554ede78b8f3700ca017c795805f06e60dd4792904f094a018c02f8f0100c23b5405a80b30c6a0a741708f1ea7471294827c021002a11bc1a346c98d461b22779c06300be09241238ef29faf4b5c97f4f23804200542e1834a9e2f413c7eb805f1e464eb478b4f239fae3cdc82793a306e6017c24b849906ea4e440a48d111a1a3c44777d3b50c49136e1f7805f00aa4edc783807f049a1c3c32f853b016e02ac02f8021002a157c2b084db013a0ef47778ea91e46086c1e4808aa76f02d400f820d0ac214ea9d9c0b5015609da9d1d04f1fae019402f93ad1e25413e7eb840f00ca4e8c9d993b702924e946fac01506e6032c0328061003a0df41c38fff216206146d3904f0cc2196434e8df503514ede9c88fd6a76b008400a834b0abe0d1a9d9c065275a0df481853b186fa40ea9d7c14902294eb60a49390a747007400a812b02294e761b9853aa0eb019403190749faf103c414939d00ca017c75e83871fb23f549d38d751fae1adc1b9849709324e8c31253aba74e0dcc0108015068d4e761be939c9d7304c43dc4eb580be018c75980b5015609441248eb924c63ad29d4c5e10c8e1df29cec05f1d8a02dc05a856aa72f12ac2a684cea71f12e427053718a7614e425c84e48a2b02d4055853b0ac209da288c5150b4614427fecffd026240ba6d3c021002a369a9b4c4dd26d14d9e6c98662914305c4450536580ca01847f0812f1f4d46262b1809707d1459e1b990df8faa111a80cc0b3003a441c0b34e578efe1b4414948a18112395c08447d5a0321f542fa88a091ef4e94789489d803a0054095811527252216032805f1e260dec78c47d58faa23dc44290df025e04c4095901900ca017c22483a1063e20a4410841522ce10aa442d0df11ee1f540978131110a019402f889d11b20e8445f831f092a458c2164fe5802200148c447d581661f5447b80b700c24e3c2468fe4a1bf1f5447b806100be437c9c78ec6a1bf4dc447b48858faa23dc86f90af110a0474968c06500c2017c76b837b1da5437e0328061070e0df480a8131208142be032805f1dd60dec77148f791ee3cde207882891ef40643dc8445102d1f569b287d5054e1ee23ead3650c66406445085f90bb6)) (q (ReplayFast.packedGroup 6 0x4d6438581bb0d72348c69391008d730ec41d9845712c2150a354c1f9033a0dc425a81b907a6034c0c283ef09b60dcc791812b01c20154354808106aa1ae438881af053a0ec417492a308ad1aa602f84111e19192e0ce81f901c20eac09581b907a60fbc1bd867f08860dcc1af8431086e4ed48278f23063e0944124819d06f6136c32588cf0d52152c48646a98af248843b5464b8bc21dfc3c4871d0dee0ba4213933911010d7e069818509221ebc471812123860a748e0869b049206bc32585e680270dcc1f780e1016e02d402f80551dca42bc04083071b4e3b6401d81b500261c341b1835f1dd919fe0ce83ab06e6103c46c843321bd0f561e2834687a706e41b98021002a0d1c1b981b9004202dc93a8f2306e20f4c1ea84110f5a06e41eb83d3078a12d40ce81f901ee02cc02f801d0cfe3b7475183ef215e0354354818d1dd2118c0c081668d5300d402f80631db6092402a86a9043a4da476c467f83720f5c1e284b5025607e4070819d0166018c02f8055003a061435d8ea51d4e0fbc069840f049219fc35c843303523ab40b7846302cd1aee0c2812b03f200d4062840f1cc119fe0c280d1238119b60ef84e48c5b170422344db816a02cc8d4807286ab19fc1aa92308373067425a862d00be19b4762824907560dc478b80d11e1217d40c2812b03f203841b980550dda3aa40dc8375081e06bc35c807f00023c1c26d925926e106e60ce83ef00be12d4336819d1d8a3c5c17382e50dda3aa4316824901a2061409581f9016602ac02a801d002a0dd42078f1d0f6206a40b78099042a059496082b51e0e06e410086bb25991ec60c280e100be015435c807f23ce3c1a376c19d096a18b402f866d1d8a092478b80d1030a04ac0fc80e100aa01f40b886b9081e06a235cc69b0d2e470c387835586aa0482336c4b507560dc4095819d03f20dcc02f8f171e1206142fa85152766214c9b8821505ca08cc754803502e2069e06281a68c5b018c02f83751df512d61be819c875707e407b9341075607e409787b8880f040c45f43ab8756017c0318f01053a3c7c02f81f901ee01840a7819d06e60dd42078f250fa2413c9df84a48757017c0fc812d1dcd0dc60fc80f72726017c0fc806101ee05343dc43238d4e0762190c021002a0f6c1a3430b831a10cc090427386e61132101c383070e433a0cec32303f201940ce9031040640ac13993b3046e0c2c0558015013601946dd805f172a104440e8471081220a2185d3b3046e01946dd805f172a10441ed830a84e701940308fe101c2018c81280f726ca00bc1b98055004200547b1807d018609cc1d58663010e022410a83c506e2407c33081b50caa18f4190834720750eae0328f63018603dc9b2802f1b250c2e1c1903a84e701947b180611fc2018c81280f726ca00bc0b78273053a40e2139c01d0166059415a80b50156019417792c1205209cc0318065204a06e412680c30d720802101c1f906460674101429f8aa61842101c06500c23f8407b936500c64094316829d20721954351802f00c6019481283730042005400f8383070e4ec48208da70696407c26281b503b2085410b9143205106760fc8323005e0dcc032806300c2032c099819d04060a7c0c28ff11fee0e0c1c3840f0c5a402c80a86550cb21a8c34e81b100c201940318ff1004200546d3834b1fd213140da826b03b10a7e19181f90266032c017840f1c89080e0ce8323019607e4017806500c2103c10186ed1ffd080e1b981f9064606741c1838704060c2c9c5829e8617019402f8b9500c2008400a8d972016404c80a85f526f63aba14fc133005e06143364203833a0c8c0fc813301ee018402f87b5029e0c8c0fc81330f6a0e0c1c3848308861fb43f88801082a172c2f0921d0efd06760fc817102de0c8c09980cb00ca017c5ca83730156018c0308055002a0e0c1c382031b2e3ffc7f88f5b2016404c80a809b01320f6c2fa83d7042a3abc8088ff70ff202041f6862d0ca6196c38786cd033a09b2101c01d02de02cc0fc832307060e1c0b2816702e2019402f8b9506e602ac0318015040641d470090631ece41c483b85f50f62026c04c8eaf07ae0f7482e907301020fb414f87c3058a411c837824b0f310a7e032806300be2e543d88e010bea3abc875823c840706140fc80e1016605bc00e832307060e1c0b381710266032c017806500be2e541b98055080e35446a68f791f0a3e346a78f8b0bea1ec47578f750ff218b414e86530caa0a7c14d8f7f233a4b043c18f6d00fe080c3d9870f083a0eac25a830a8f63008400a846b068d101e059801d02ce0c8c02f81f901ee02ac0308015013602642b184070f6205343f047b188d6019402f8b9506e61ec479184108f63019402f8b9527721042203c4070ff202ac00a809b0132158c059801d02ce11ac1c1806500be2e541eb846327724334312849307e20a743e390c1277e1ec2203c7f9016600740b280651126101c3e3489380fe020484082c5053a430a3fcc065003a0924128824d21164b0483d47c7830a04cc065802f00aa4642376c1851d71120e20787f886e300546f8432380ca017c0fc83231e563b8c1b8849100be01940308ed3030a0384096812123861a6c34286ed1a3a2e5405980ab003a005406981a902de05c4755809b0132059c886856308a2189424c8f2d07e2) (ReplayFast.packedGroup 6 0x3cc62f2877f0da21c747154f2d83a20c7c2724f2b9cae179a791c6d325fd3c7e6708cc50c063c1278ed1f71dd93bfe77f8b609e2f148c6a84f0d8efe179a785c52b09723bea784c47d1945221629588849e0f48a42154f05a2063bb2781c4791dda485c7804efd8a563bf2780c5cf0c513bfe9948b569dfb37642884efb8bb6143277cd2bd1d6d3bd68a582989de711e423d8c66923f040c080891e9ddf43a46364eed882e1152774c42706ea10e2772c4172362455421349178206040448b4ee1a14a3c5276ec01b03c53b6e2cb86248d4b1a940aa41198b82046276cc27f26213b460df84e49d9b0cb489f47878e461e1c90c4ecb881e309a764c43f09350cfe19f83e89d8f1b6497f4ec584fe040c8b790ee9d7f486c75cc7590f4a18aa75ac34303ba1392759c103082a271a754c6031d513ac62dc85bd16bd3abe0e882989d5b18149084eab8c061d1c3bf9218909b004c42647bd829a1ef2754d21b0a96473a753c77f0bc13a967d284931f8d3a8e2dd8df09d4314944df4e8981ce045a737c1bf03c539866e484931d2d39163ac88009be318142a68df09c5710a42c98294857f182415f4df1895648426f0c5bd0206494a6d3c6030b8e47126c9c55319b5354691385e69a9b37042498e909a4f0aac7244d238c0618145c54d1f882a4c4268dc5530a962e0a67bc51b273533d60678de0935f031c4d74355818a0d52679c5cf09e13366067935c9843016c9624c1d819e4aa2344c54d0d11022e01b808a937f153499b49138a964a52486c031258523660648e2a919f00d48bf48cb8836488a453c0c91d11226e0a282a88f2700b43c94893838e07d21bbc3ed06ed10d601a8434910311cc8c448618a9a4ada429c0ed26a920062a593248ff3146c94447ed85a618ba3c5c19b1ae51d8606d878a82d718c43b041698c1618340b5802502d202ec1e1819300e50f4e0ca83d28f8701044df43d987b208c43e1809d0032006c10680bd07791f862c7845a8f8f01fc8e347c3815e02c4106802707791ed6201825f017d1ece1ff8dfc8f63453414a47af82ee040c46647758c06181c4794711901a1c44418464f8c9e43ca388c08100fe486c2a486050b7e473a385c43f114e0cbc44d46ed84aa07da35dc023002e078a35cc1bd03e91aa6066863a840b04cc01782048d4b049c73781568c773f9431d4689865e4ada33fc54b0aaa154c62a46718aae2baa325cfdf1e2912d629284b48ad31494290852919b1159e1be82028a2b147c52444c1948e12d62948a9889070cbc1968a3c88c3146c29285231841104660f851f18390c867c38f27005a0c821e9c0f508c10ec606b8774862316d418884c100510eae2e3917d0c510dde18283c707610dc627c934e86a707148a0432181864a840344273807e0e04265833483f3159c05e8568837318ac3d186df0eae0a842c884f2833b156426640e384fe4402009c06101c6004c0fc819d00be03dc0a78fe302661ee20cec06100be3b52071c06100be004c0ce80e306fa3b1a071c19d06fa004c0ce837300420054071834704e5038e0fc801300c2017c0dc8ea102e2038c07b8483053711cc0c041b980be004c0308cf319ee33d407186c306e206741b9827306420dec968840f0bea3abc4808ecd0bce1dfc2ba87468273198c35281d881c7004c25a806100be4b440ce827301c64da476440e380c2004c02f84b506e60dc4361819d04e63c8c82792d10bea07e414d81b91d9a03541bd83ef00c63b2c02a803b036a1ee441987ad104a09241ab83530b964d640f685e10d561df43c3863d0e4e1a240718139031210ea14dd2d106e6413c791849100c2017c3618021002a3b1c1a58347276a369c26283c51d920a6c2088ecc8537017c03080631d9606d409582490536017c03080631d9606d401d80d30156005432f86970d4210d40ec8ea1042a09ac04c816f03610a6e8de937d03d906e628a81b884e70df47594013833a0df414d8013075607e41b8819d07a604b4139805f0bea192c1bb8ee087a70a6c00983ab06e2067402f83d30fae17d476843d380260eac1b985df08990a6e1d5837105360f4a26dc417084d0f4e1b9801307560dc40ce81f909b60f4c0978021002a0d2c338936d0bda1132338c06300be192c33884ed1db519c6465810110c1192e02f8eea89b707e409683d380260eac1b8819d06e6008400a83d30bda4dfc9ba43d380260dcc22683aa86bf18a487b85e486ab00d4730429b8bea004c1394219836a4d620dcc2f50565004e1b98021002a06e479183d309b640641e981b90026020c1b981bb804200541a393b507c9004e0ce81f906e20eac25a81b907a60dec1f784db06e63c8c031805f00263ac477f8ea51e0a103c04083210bea06ec7578ef48377017c0318edb030a04ac070801d037604848e091c304963bcc34d8ef9035205bc96041bb86e60c8402f80631e4602dc05984331e06123424c8eee802707e40ce8371096a06e41e984db06e63c8c070805f00aa19fc82793b503763b94857801301020c1c6d3841106ae3b6476e803b036a092410c41bb86e606e40108015075619fc1a383c503f2067425a83d3276a413c221849106f60fbc26d8f230256038402f835f06ae0d4c21984370862192c35481bb01023cc424c86248377034c0c283ef01c2017c02a867106aa2774388829b0aea)))) (q (q (q (ReplayFast.packedGroup 6 0x3c162df8c81160e33544e685570c0641c2563c5cd2075271e3a1830f13ae0cf44e38ac71e07155c2078ad2958f0cf456389d89947181c9064ac7867a2b1a646cf05162d302e2078bba958f0f5c18f85bf053603dc7658603207127662078c0a938f16fc66a8603138d275e0b083c0938f2c1c2ab8c81074e058465b878f22a646c23a1cf031e3a1d0c4ddc9c7137627562068c6293772b742df86030ee2452c77689ba938f103461947439e3a328c781860d08d6157c4e38671251227542ab8b150232267c0818ac703461d0c57a49d58ce2155c762899e938f328c1db83b91e3a3c0c4ec89c719c211ac2af8885056e3b2c1f485310c920e824e3cf0319463c74235855f13b232342df860d0c061dc438f89c70232275c08190a4938f3c747818ca308d6276464685bf0c061e44349878f21ea1dc438f855f1e3e22144ea916d138e2f6c0d1817901060fa24eac10313aa4ea47804f1f93ae040c8574c8d8abe16fc6498c910c0622143c78c8d21ea45047804f1d9e06320466a89cd0b7e2c1c2ab86030ee2452c776c10325fd328e7818ca3077e2b741fe8eed275a49f2776cadd0b7e320465b89cd0c0e105c08191f099470e9c65192890ce2155c4cf81031e39328e2af8ca3074e27642df93ab1e3e22147768454a757324c64888851dd927662df8da719263b144ec4f79881a3122777c78f22a63bba781c16119463de478183bf15ba0ff493ed1370b7e0e9c9d585bf0c061e3c87a927d1e3e3c2c776527d99223c2c9cd4f039946170c306855f08e6189493e86711e0618cc9d7c55716293c0e9448f030c6d4a262ab8b169e0722141d3855716023c0c589527d874e49f43198c91198a4a24670527d8b7e0e9c31b888527563bb62df86030f1e43d48a9939b1dda330c93e8f00a73731e49cd8c8c9ef33de465153ad8b7e2b749d64f79a75e19c42ab8b011ef22c5a9d7c5bf1b4e331c30392b0a75b0e9c6d393ab99261156663841708a9328e2df83a7196e2c1c2ab8ca286231834014828d062126ee20689baa75311ec4e34e1b88f645ca651ce1b19454e9e3688728a7471ccc3959148a73b0c3c1e04add8aaa155c56e539b88f23c029c5c72b0e65386e20d860719aa1e4423e8e1a961b155c2a98b0c88ab181c3c8873721d21154658537f8b9640ea70ecbe7160232f413581d51c394df60248098a0ef075483b537b962e156c66e490f88f2243a9bac2d31a154dc60ea89eaa6d337c4581536588f21fb29aec1d5266d4d660ea89f2994b11f423c8ca4a6ab07544f445e38b72178a3d8c27f01fa1ec40bb46f58d261bd299dc0d104314cde2df9076a66b0b4c88453338b7e322c8d48aee9da33b44106532788362b8a992c1d514cd4c4e8748c6ea61307541698e1ca5c71e4439b90e918e14b6e20d8c6ea5a34c943ae8f00a59b0cb4962d33526121d42961c41519394af60ea89dea2e311cc8b852b78b7a1d1a954c17d048144ae89593349e0b180c2de8b011e0a2c1a951c6030b7a32f47828ccaa5433b6462f5295820210a2768c4bd1da13de61d38f78a51316f47bc8f1ea45b1564913c32f2199488e1968426a4431834883521d8aa21e42908c27d252d483620b90cca3cb09fc3b991e4a3ef0cbc9124ca188fa32828efd327220146de0808f309e47068c7914f1d96023c7458351a983aa407a8c4c0ff129145fe2cb859b0a1945f6977842ca2df08647a0506fa0de1d42690c0191a411a263028688a2cf1054979515584fe175c323500b8da207fc8058294a28311ec636510d89ce13841a1920ca1d74e1c7db4ee98e5a1c8c2e8841508f63ba286fc415219f4bcc97f50cd8b7a4b6a845c5bd21161e42861c083044943060ea8e579cae43ba857c5bd19c2180c3b8871f214b45b465750a3a2da2bd2845c72326c142069779360a0f74a5c315468b823a1c943458134937f149c4df451d8b9214726f8c1d50e9b09fc1494689865e153c2de87910ee237c4389874d07a2086c344431d86360c726facdf50c212b6e2a68ada955b15442a78aaca0ef48b43085075a0ea156c2ac8adca0eb2c342ae8c5495b715442a78ada810b02143c8871307a10c4e1698312a0e7099c11e4f31a6663cc2791c2d31e4541c60818791207e0a543918593085541be391842ca0bb111c833504f83a20a4a823d16d1951147628e85e0a07f1b5c36c87230c22162c215503b8b7e47123a1c47b0e8540e6914842ca0630c541fc83bca0570e7402383a2a0530b4c63e5025882e105464c501f8c0a12ac2a69019a256133a72bc27f1cad26a630284ab0a9a26a280ac1032409404605883c2a01716442a34ff781760b827f8c47d0755243e23d8c9891bf237c23d890e9fd3172c8e24fe584a6084a7f0c023004a084c05e83c29eff02e405d8f7e9fb309740c982de9e2f154c78b4bd5804a006c08a4bcf97aa2f345eb8fcf26522f3a7e9c4150eb53ebe0808294804300847d74fcf8b8218c431242ed85da17927e6c4291f7b03dc9484fb78ba60b4c3154faf816e0f0a7d3c4730efe1c748ef4f9f8e6e1e9c3144f8d8c0a12c42e493a89f1718242df92e29d5b10ac39187508fc31f842be857f0a8e258422d47e18f1e3ab48a987e09f0b07340df84e09eff084c01383c29dff2d5477f8b5c9ef3171c8db8eec9eeb147c99d4f67867a4c4a7b1c31f09bd3d6e0c880ed02cd) (ReplayFast.packedGroup 6 0x324a0ddc7c30299007e0b0801e810b1054866402180261f0200fc66d067a111c60380851202007c01082f1040900861a1833d067611cc2af820905920a3c0bd8021037508161a18205003a13fa102c343067a0cec2af904300464a6c08a910d02aa23a48088d78803f157c48080850cda0cf422383430676301c00f820912920bc442687d0810b1214336833d088e0d0c19d8c0708e6157c0b785c30c1a137404286371fe20b948579055040a42dc17882f506a6424c83c8d3902f63e52102cff1215e18dc242847302de18347ed894905e20bd40c090c50f860812047c485216d021628c866d067a111c1a1833b180e240400f911f011e0bc418885a70b8a0b240fd817b003e03dc2df866d067a0c7c042864b1dde411c81c840f1819192e239855f0bca1dfc38e842d139a0f92042c01f01ee11cc2af866d063e0f941d389cd010a152c805877f0bc23b9465c408f86860cec047904302ba13fe94d805f02aa045227bd29b02a9073e02f8154811f137426b834300460a3462881150bba13fc0e782c505ee4a6c20c8154803f157c336833b0686007c1048901180e023c17882c90b620a340ef84e0811f4a6c242833d088e25f404742099f0a25e2047c473067a06049a8864b011e082449d852912510826822849321c9023e3258932803f11cc48084850cda0d0c19e833b180e135c26e820905e206041a98159011e48fc18885a70bba13dc27e82c9080a007c4bc431189ae0c4429c42098cda0cf4223897d04110c464639043003a108c18848c78046108c628435380c60d4c3e8c28f0591082619e84dd09ae11cc242844706860cec93e818102b2057494d808f247e4d4432588c70622169c27b84fd09fe101400f90431e661f4200fc01f039e082405f43118b863144188912f00c6019405a856b0a2d231e2ee8c512086231c799c40f0f813b4623d936292fb4a6c0a84979a14a410a4b7d1350a21240631b8c0691d311cc2af817b07c919b6474855f0cda24024a4c4851fe242bc85b4901890a111c4808c0708e6157c1f480931da218dc971928912fa25bc1479351215e168c1648f3309be05ec94d82f11fbe14644a383ab1291244e8009067053a426a480c91311d3157c336847319961774971896e918f16fc48088c711d223f447d841704fe147c7c6496f88e6157c1f492a30126314482149139226157c33649138abe11cc1f4809325c6410c25e84df0a323b441478c070c6e0b2417882cb254631442e292890046049408a935125e6111c32583df074e2734042938712f225bc4c191b108ee244a9c3c5e10efe1cc48d8876712f54bce2af866d12fb4a24603844708e6157c1f4809326a23b44971897d20854b8e01083de92fb18dc011828d097a049408a82c909be0b2c17885190c962a4c3b3897c9da33b4405a820920854a8e0ae8422a513157c944866d804e006c25d866ca513301c31b844708e6157c1ef855f08e60fa40498c0700420f0c821828f017a02ec0118ed102520b24178817b0f86054a93ec0f50845483642e90429667103c59951cf8962150a8e4c6070c0a2dda8adc40f1671450623b8b6ca1d70fec24650afa15e2dec23b8b6ea15f11ec23c8b62a14b02d410650a38a5227ea7f8cff116fe14a459d4d518b7235427f8cb7116ca2e047f88b7ea0e315745a6504382ba00a2147c28d051e00a2102cf3320860814849504f8b7e456a823c6070c0a331281dc47722093d9e3c491c89e3f1e3c8a990f898a3170c306828d097a16d260dcc510816306a78ec3a926513c162a592889e0711ec77ec5d10c513bd62a5855716013bbe2a593ae95bf3bbc2a7855115bd3bbe58a855d18c117f629585fc95bb152c56e4eb388f62f62757d3870c5531fe1d48c7e97873edc5e14e45a09e138a602d2ad24312f3e07b8eae95cf144c28789d7880244d24e6c085074e05844e68ae515ce4ca457749cd810a154430285bf074e44dc5e78c0513ae1ddc3ac8801191e176c4e649d7a26e154430285bf074e27646428bcd0c66301c4eb83bf004e02f41fe8efd0eee391463b4c8584d640a48754c05810a2f3c2a886050b7e0e9c60292e318f930160428bcf0aa216fc1d389d918f6321425c840f180a14b466589d7004e006c18781df09c5332e2af8f66990b31dc28f8eaa980f170c2af9220979f15442df860d074e3214665855f08e6301c08c85df179e09ac6a2cfb705a64e1a4e6c4b90a562732665cc730c0a0e9c6178c8d8eee1e3c3ac915318ff15042c790f8980f321464185510b7e157c13f8c8d18fe3d9c603852924321dfc3c286d103fe1934149921b042e15e2646c605239e20024ecc6050f1e454c22c49cd9e163514289499f9dea1b023a1c5410b0618aa22ad2f3052d021622a8085161a1d0c4e68b170b7e180c4cf81030ee21c7c85149cd810a11543a18b0d0b7e27640ea89cd0ee2180c55249d98b7e33744e8860302061dc438f90469377180c3038cc68e872c342df8aeb1926321c301907688ab05841d38085161a1d0c4dd8c8d0b7e11542df860320ee4a8a4e6d14b0e99271e2228d0693772c342df8c9302c2180c1d38eef18f11d0e0428b0d160e3354665860326b902164e38743063e16fc1d389d915ba26ec5838cd5139a313c301808493b3271c3a1831f067a3c1478189d91d9616fc30187710e3e0c7c8668eb30859)) (q (ReplayFast.packedGroup 6 0x4522104c6050e8e1dac2068a8513c508160b0828d0ce20814104831111be2a2446f85bf12022b743c88737108926ee19490cc91bf24042df8add0e8e1e8446f8fb7081a2f0247ecae5190a2f3246fc5bf15ba20063a387a10c6f11e45a74209840a240433885bf04122b743c7873b0c6e200446f85bf15ba1e4439b841711fa26ec62f48fd8b7e3b6231bc90115ba18da46fc40d189923464ec847911d20ea47808c308413081414689010a96225419d815d02b2157c10485b111861382104c9010abe0d4c10482c905c202d488688c383a24cda44ac35308e6157c971884d09bd211668a8c43137631c231bc5bf0f221cdc3a387a10c6e211413f8fb717ca347c5ec484595ca31dc5e6902922ed18de4ec88e908f20ea43f68bbe840b240414686710f0a08141888add13aa16fc3c887370e8e1e8442243118f0a176c9b684b90abe0d4c27084df02b20cec8218311037a35cc2874205920216fc31b8add0e8e1e443d08737040a23444ea46378abe0d4c31b88c3112918de56c863691a323a47bc48c3867a137c42688df0fa9225648087470f221dac3d08737040a22544748eca912b330c5f38c17160214845424845908a23a45f393751935211663c936517a50a363c2828d11fa14c428c86710c0a16fc56e87470ed610342078bb7150a2b32400cc3718fa323c1d48800851b058447e854b0f0a157c1a986710a3214ac47e8bc30b620a340ef84e506760a3c30285bf0e8e1e443b58737118622545428844918719c446183530f0a157c47e852b0a322f0c47485b1051a077c272833b051e1f5423d88d491870d4c3c2855f11fa14ac28c86710c6e2c4c2d8828d03be139419d828f0faa234423c88c29787152c30285bf16261e4439b8bc313ea23a44f44bc38c0a16fc3a3876b17862a1451d4bc38c0a1e3c39d87910e6e306c4748a82962716fc4f286050e8e1dac5898a8517ad2c4e302878f0e761d1c3b58c1b17a22a16135857891fb05843c2853111fa2b7433885bf12021d1c7658b1305a6302a47ec1610ce21e142958c070be223f42988a8496271e847658afb8ba618aa542c5bf150a2b667828ef511d211e439b87a70aae3c045894a8592021e4439b8ecb11d22a1247ec1f904ea2f4c575826b2111231e08090809117180c46385190e8e1e443c7876b0e6e1cec0b0857911162b6463f8afa911709ac51846718f0a05844a4888b0c66301c463867111fa18cc2df87470f221e8439b8be1178609fc2e98bef24fe18aa5f7c2a7209e04044b94bc38b7e1e4439b8c2e91fb16fc3c8873717dd19c64a485bf0ce1222e0b089490b7e222c46387910e6e23f45f78bc317c130be20b90f908ae11f461d4be198a626ec65d4bc38b7e1d1c3d08be10b7e1e4439b87470f42105c87c8bc297df31cc61790f9083631a247ec5bf1292231c338c7910e6e320465b8cd5082e19c2445c161129216fc3c28c0714ca23f42a587470c221e443b586c50e6e2fbc796888a97c33edc5f0488b8b7e05844a4855f0a961d1c3d083531f6e222c2e9884d0c56138416583109e5b16fc4a487910e6e1dc438f8f2d082e46c41d38f8497df05841a9847317de24145858cbb04d621347b391b091f711cc60d826b1e6612e447d884c9f0b11cc2af85310bde17c41ef83e5063e05ec3e1842b02ae040449948fd88e605841a989490b7e32dc58388fd17da105c426826b0aae1d1c30887910ed61b1439b845b1ecf0e9c799c5570abe15e428c83e509c2020c0e882249e5b2bec5f0826b0a5617c413a81f921113ac62068b4c983302c42464b4f8ba618a23c2c161003d1d3e301860519c113fe194913e803f007c27f8eb1189e2d3c7968b7889e71e143a784f2969f13fc60c8b5f003e2d3c5bf8eb1082e2e248a091049833007c27f8c189e5b47249584e45851219040834c8396fa2d2462791c915bf1e443c787370e7631fa2aec10125ed13fe00f84ff0aba2b7c5434c5d84fe413a56fcc8315be328c55185bf208e2b7c3c88737082e0c7c13f877122964c4487c8c5d097214b47224c83a08e16fc56f87910e6e320c6488c3507524c4a2aec01f0aba2b747998a8498a3186c273455d803e31442ae4f0983a2138a77fc4b909c5306e8bb84b1253119c678484568abb157479644ff803e13fc3388c1b169e102459f4c1b89fe007c60cd1c91d62313c958467196922cec5bf8b571dfe2dc227fc01f09fe306c338904718322b7c2df87910e6e3d9c20b8ca3065243e46124f67a1ce2ffa338c5bf15ba19c43bf90ee9e6718145634c518c0e3cb42a485cd18a13cb63038ac69dff0ca456bc5cd15ad306e60d8949118e2b1a27fceff09fe30342048c3489ff157427f8ac69dff157427f85bf2562320a60ccc190812312a628c4170b7e09fc2f2877f0da21c743b9829309b6129c7964ad7a412136a2aecad70aba153c5754ad79866154456b4c4f955a41c455b4b3596862d544e6cb5d07523bfa4ddc41721f125e600c8027068d19c638e87470c0e162c3028671084d25263038605196d240630289ba8b0f3d9c36c82930b1a161c8e248e9882e4b82463c8c70a9e154456c48c7989e1574583484d897a12ec821467198920ca460b466d86761392325c40f166918de2a5867089ff181c3028c7886a711cc2af809306860fa2188d25703be0bc614682c88373174c0dc4205a736) (ReplayFast.packedGroup 6 0x329c5c081d504fe106c56dc5d91b9e1d324b6c5d904fe373a400c093053519c613f8fae8bdf07544fa41f183e218cc2e0801f0bde058440086710b7e2b6c65e8ca912da2d2a56dc01f03e217bc0b088010ce2174c48085c10c662b6c2df890f1ad12b6e2a4922115b519c62e9890f0c662ad45c18b730ce2154415382fb16b20b2c4a1c5bd0f3520064808cab198233745888b850aa216fc59645ef83e2007c344894302c218cc2e088010bde25b62a4922120e917be40086030b7618cc3a387710f42452c38f8af908f218bc1658b4b18da15742f7896c9697180c5964af99be22c02400c5bb0c0615343a387a110023c0c53849438d1207c400f8161120216ec586878f22a6250c6638d151961250e2dd878f22a61dc42558943155a4ae4638841b15c309fc2ec875a928712ac2dd87770ee21cf438f8943155a11dc57c8c7123523a8428c884518292ab664f8c7d04fe17647e94943928611dc4b8855d18e1250e64f8c7d26c225ea344c01f0d12058485785d30c0616ec5868d6891bf11d43cd46898b76348c5b78b8b0a9a05845968b7a8ce32d9c4a1841b0ce117be15382fa83e3058400f81f10bde2764480868915c22f0c4878aad11be16fc78e8b82955b276461e8b4b0ba22ab25e1cc5919ba32ac5c2841b08ee16fc8824ae19982326448785d116e62ab62df8aac8d132fc45f98bc51e3a2f8a2f7c01f03e227640b0890117861a242f74aad85a61e6a344c68908f216ec46f46898b761a245708b17155a2be2344c5bb0c221b645eb86891be22e2a344c5bb0f1e454c1d490e90d1231c25ebcdf116a117be00f816103e22f0c4ec89010bde16ec5e4c7470f423eda2f7c5ef16092f0e4ec85bb12022f245e1880117ad2f265e48bdf17d62ab45fb41f1803e2c340f84be18b7a2342400c5bb10012f2e1d3826b0b761844362822501061ddc39e8861063e0f822f7c5bb120241dc5bd41f183e2007c0b0890117962f9400f890f12022f842f78b6697cb007c487890119322dcc2e885bf1ad12f2e6558cc11a2a1cdc3c885bf170907c60b0890117ca2f2c2dd890117f607c446f4bfb8b76240440085bb08e624043a387a10fda16ec48087770cd21cf4135847b215e326c0ea822510c226a45f7c083063e0e9c1f04bcb8b762f0c5eb878f22a634544748bca97af19445eb4be58b7605844808be515f22cb45824be58b7624043b8878f2296454c6f88b7b1a2a2dba5f0c5d11f3e34525ebcefd17b117be2df890f0bdd07c623c81f097a3457c3a64bcd88f211ec4b44bc388f23aca5e0ceb9177f12ac2a1499f84d64e22111c1d5133e088a586c54b16192ede2588a9496af18148954b4da6064bea5a4c27f03aa4e6497d4b3d8c0e181465e4b3b8a4a28fa59ac32d0a4a105c96246f3a2ca1bcc14a4b338da21a1a596d1031a292ca639b885c9643006471d4b13a71610ea4b0d1b112c2150256fc0651b7d0c4618892b895b32b4c83b8b3c959b0cb465144d1982e25dc580810103aa134255bc10118b92ace1d4832f1dc902161978084955b106c81d4aab8b7646a24eccadb20e9275623b93a31a2927362dd901e92bb0cbc96248fb82024bba44ac415262d007e0b0801e911707e485d485d8c0a4872426c5e521ee18aa3c2c40d13f91c861358a2a8c974e2c8744209825a1252102c5b91b4d007e102801f16fa0824102864b003e0814758401f840a007c5b88209040a192c00f8205081a2d1a31bc26b145d007e10482050c6e1c841a9801f0abe0cf429884df097a12ec90647218c6e08145ab85bd190519c65a79203229118de10482050c6e192e19e83530abe007c29884df109a42bc3ea46378c6e08145b082050b7a105c5a890af220918de1028b35120216f455688008bdf1e3c87a8b4e851f0fec1df4209803e08141048633180e19c45a4840b16750826147852b0a3224041028209180e17bc3258b7d16522d5c559854b0b7a18da325c64b04ea07e43908ab7165a09ac84a47219202103c2de8aab1642154431bd2dd150908261478519040a08245be8b57170216f4445420995ba456c31b8b2316862d342de8208851f240410287210f0a0d4c44a833b12ba2e045be8b2916ae2acc42e8b710a9616f4147878f0e8e18448a9873b0ed61b148d883a711f52576102864b0f0a225418f820522b6105c213871b22a623a47828ca28f0b1e141028b490f0a08145a18785040a2d1c2de87850e4224041028c4f16a22c8c23c88df8f1e43d43f64785840a0f144808c4f0f0a2df45ab8b710b7a2b7a3c2c3c5189e24043c28637939a0f1462784090c6e2cf23c2cb7b16aa2ce42de87911dd22d8a390c2050c66301c627867116762d245ab8b7106522df426d87210e361d648a98c7e8ce32ccc338840916823c7459e467188122ce231bc3a90b7a27642048b40840b0584102840d0ce10c46399871f09b508163c282050c6e19c43198c0712020c446318c3318922b742df88d18f1e454c4744845888a0a9c2ff43118c66301c42289010b7e18cc6038add0ee21c7c3c7872722a6176c98f8a55054e0c4420b842911d204044ae484592022b742df87910e6e1d1c3d0884514aa16fc3c887370e8e1e8420b88d12541211661b88d1185918de3c282050ce205843198c070a622b742df89010e8e1e84206840f17f618dc600431198562564146c41b08ee))) (q (q (ReplayFast.packedGroup 6 0x3f3c2a4827d03e2058435f8bef11a227640ea860504fa2dba35fc4ab0c0a16ec5568bef15662bc435f8b05082a23f2559c1d50c0a4cda556cbef0ebd276620b84ab0c0a16ec6518771065a2b8456748d1882e12ac30285bb159a47cc59b475f895618142dd8b63167210542ec91a51d4107c62558605003e11c43068fcf0a92169c13e85bb02c207c4468875f16fa2b0c5718aef11fb2b843d18fb68ebf16ec25581f111a218c45a485190bee10fc292875e91a318145a98b2516c2174c20d8867a5be3eda3afc4ab0c0a300c20d88d08d7f2b1459a8ac08d1316ec866832d15b107c647e8c7c823f11f43af408583e227645f0874f0d12058404287910e9e16ec08f8ab31651047e632811f18811a263a785bb18de32540b0811f18f507c60f886bf003e18d43a78be50b76219c3c8933108ea1a224c1c5d1095616ec5a58b5e90cf058454346298ba2218c314485d803e18d45f2847119663254664841517fe30a499884a508ea11044c1875f882a2c1a35fc74f17ca16ec35f8caf19c2047c0b08cc48d7f1d7c3a78be5003e11c453681610d7e1e444bb8af710ba2f7235fcbe5003e11c45f48b03193a09ac2e88b7903aa1afc31582cb059207ec9238bbe90bb2c2c86684cb10cd1d7e6598c95082a2c645fc874f17ca16ec00f847102c2332442e873708b62f2c0ea8b8c88af176c5bd41f1803e11c4586875f1602255c0f88aa508ae105c56689559826302c4aa445798da30044b141f1803e1d7c22b8471160207c24abc63108e2110c25241f1961a255c5568c0f0bb6105c3038bff12ee2b3c0f88c10981f2ab400f8ae512a1302e23e8b0692a3105c3038bff12ee2cdc55b8950980311f45dcc41b160d2ab6303897715c6300c292886692af181c5868aad082e255c2ed8bff15aa07c46114957803e2b945ff8c1512ae422c5a04aad981e14949998b6088af1d7c58684570b76007c5568bef17722b346134bb98b762b34303811f18252ab63038c6d023e324a22bcb0d0ebe2ab420b8bff0956181c00f847117de115c4b0897717722b3c5e588670996328a22bc41717fe115c56a4bef88e22c0222bc41717fe18c42dd8bef1d9211d422b4bff865a14949624bef882e181c2dd8bbd10ba1cdc22d8bcb03aa2d025bdc631087e2b4629785f6955b181c55685db15a225dc57181f118d52b4657781f1191d2ab6303801f0c6229bc4bb8ae310ce146429285f7087e300a4bbc5d108fa106c95586288ebf007c2388b0d155a0584480875f0b8a176c5808977182e326c63c8cc3065a14941ab84a9244a1d54278497794c625dc5788aff15a2105428d92cc960318c45f7497783e22a0a3afc901003e2b943af8977193631e48458b7695cb18c4221925c8ebf12ac2dd8b0115ca2c1457885d3082a2ac4570875f0f4641ec5df4b018c62219c28c85250bee10fc5214aad82c2240458685bb145e2ab45808cc705a64aba556c4ab02c228bc48085bb16f61d1c3b887a11f6e2ab25bdca2f120216ec3a387a11f6e2dea5fdc4ab11a316ec4684bf1865a2ffa4b6c5bb12da4da25f7c43f09492ca6648922718c1115e5948456810b32740428c4a97c3007c238860d0aca3f3a430c5bb0eee1cf4866886119212dfe22b847526612df620b9326962f110c1544791882e4b6a0f8c51b10cd047e23e8790803f007c0f88a97003e047c3028b09961a4aca57ac5b91fd12b6e3028f1e8f23106c344c7910e6e115a0f8c68903e22a3a263c5cd098d2ae62e8811d0fda218e901843a8d1307c43448863023e007c30390c115ea2c349bf41f18a9a047c2dd8da703e1218e08f81f102c22ae43018adb10c62c0256dc54d0b76369a55cd0af06bf171c1af49d5a7322182468c1d504fe2b6a0f8c01f11a2047c2dc89d503e22c5a4eac01f11a21814507935d13e923462a6937a856304ac15841f193aa2e2a08fc11f03e2007c3a78cdf199a322466d8b0f0aa205845f08cbe823f07c43a78be5023e2c249ae8b7e823f07c45be85bb023e2ae458a84ab03e22c643a781611606105c47487330eb709fc2e9875a852f4b7c317411f96fa07c45f285bb0e9e05845f7811f11a2331208fc4ab03e22f945f785bb0e9e047c0ea86110eee1b6439e827f0ba6477c14b411f83e205bc08f4bef8b761d3c83b8b8c97d737c45c64be58ab6153458a475d969e1d742a14b7d83e21d3c5af8aed03aa2df499b4bd7895616ec9734bc5a46e104a5e1c0d50a7d2e0e2dd85870e8e328c2658f0c93ab07542c349498ab610a421380f70996430c14d48678ab616ec3a3878f203e1dac39d8579042e2efa263c5bb04fe191c98584c70efa0a4c26585e090c7156c56343118b9a479208fd0470b762db45bc886710c62e2420a84771a2a12ac2ec89d50622252439983270662047c38f875b1c8a45b25bec55b0a9a2baa589c5bb1e2d2c1e2ec811d12932c4c22b41f1929207c400f8a8a8ed34c343b44af9852a4e9c21d494983e22be45be8b0703aa156c0b0894904fe2dbe2dd931c965b0b2c5884b0b8a9a18142dd8bcb13512be60f88a7303e2058430284ab15f22c2c2dd85d1083611f45968b4b8c522b843d14b2d83e22812585c4ab0a9a18145b88c970ba209fc2dd9101082a31ca57cc5bb19762be45854b118ba2106c23e92ab22c11afe255854d0f421d2c35f81ff10c208945f7854095f3) (ReplayFast.packedGroup 6 0x7ec83940e38c0a12ac071431b8636117c1e14c61a44a3a9a1a4c0190691317e130934898b3181c3b84c538ac21382627c05700b2017476946c9819a091c0db8031042e09b436481d68e0f1c1c33048638ba2218c8b04b7f80822dfa4dfcaef061e01ca256d0fd137d0c9616a82bc8023100c8ff4007843a004400386ab23c21a8c04581d90aa612b419292e8989b157c2734743a13213b482f4651830e034c339457b84be084a2a0c6050a9615ec3ac85410e8615f4328457b8f4a1ddc2bd862a98974e149914c3d987a2a6428d8a9e98872a649ac8a0c987b148c28f8a94987700c40354c379e2a04c48004c2f87f6118c9a54c2b838a13ec0f9416788a2059a383c70704d930a6276863a984f09443874c25860e0fcc1ae4c1b805a01aa60bc199024d14fe0db82170a7d30560968f469827418c14e90988ccf1c043334c11808a078c0ef856109bd303e31884a4981712e429584e084b7071412d8dd89807036c9194c01808604525ffc3f9062a0ada5fdc05900b60a925fac26303ed2fc60809382862316fc18847878c3622122c1c4150f0e10a22c0c5530b764b642c1858120312fbe0c782d7167d1fe695f91dd0ff12cfe06a83f12325296e59f82fd04ce3012478c631087e17da354c2490d5123962a5855514b523562e991510c5d22fe02b8e8e83eb07240fa4273878e09ca414c0cd00d9101e4788407105220dc3f8c47b06bd101e478885711ca0d7c47288d5117e47b43bf86e30ede3cc420387f097d717448a88d0a90e73fe421990908fe31fc40b0887297d3209489f882085770a0415d41cf80c2073a5f3c0cf00d92f868f7806a91e320cc4148be10fa9235641488f108f611e446a4be1904a11ec41b4bdd80ca018c831843320d12f46097812d1dd5255625c806500c625525e6c46f1d912c1e0968b068947025c2514b0188de2c025a9c6352661031e2b18eb48117031c04548cf818a233a25ec56109792bc63018b5287c7183457840e38b7e038a1f0c3e30c460f82583c185160d1e0e1c1803300d5000e0988cd906fa44cc3c1800f000644c22c4c5bb0b112f2e138826f017d23ee9b0828111f512fe25f9134977f44f44cf4bb3808601d25ccc051068d2e460d18494971b152c2aa8c60971711e43174b89808e01e25bfc0d701392df627384e109760d1a5bdc475093d2de61e08072897b12f40ed84e096ef0604073923495c72b8c5fc4b6f81760efc0394b6d9fbe3b7c9ca8eb6969b0a045a64b6b93fe27ec19489fc96bb085c1744b538c1218145d94b4d859e0aea5a5d1fb00e52d26129820e9683491431242b983fa0ae259fc2cb0ecd2cee02984de91b300e446c4b39837e084259bc191024d2cd60c9816c965f008c8d34b29a356060457880e723fa01440398b1b861e00a258ac5b91d552c4e1e084bb061e1392585cb051f523b040988fa0960f03840904b05960a3b540998fe2960b04b40978ee695ef09741094af1804e008c305816d1ab602ec577d27500e52bb66528c9d08f632e2369c6d305252bae0bd81568547174c1514ae3859a2ed23c8c791258631ea556c2d315592b86017806a95b328941668a3a81e303c42da4ad586f60e1c7894acf83320552566c2d305aa2842561c013102d2b0613181f2909b171c4264ab380b64ef2556c2d51731276677989d8920b0b3c8b0923b057923c648288f108ee2392521c097260d0afe2df82be93b331a423e8c7293ab2f344b9847d12d525ee4bd897188ee25c24cfc0510229260e16a8b9093031b7c3d1496d88e23f3a4b1c0e901d616d24aac52b0bb6144a251c473094525465e88fb692930b3c95f49458aaa184247ec2cf13ed234616a8b1a876b44748cb83b52249219e23884a490c30564247485d874640ac8dd475f86f204da396c1fb074e151a360c0af015a0b8235fc3fd2341134623e84d08d13095c170408582c202144808b128b2b180c3028c9289a3106c8a3411f865e2fc2042c085023e2f9413e801f08e2134431a86890d7e1d3c0b08595162a32bc0ea841510c2422c19689811abe30922cac74f003e18d42dd84ab10ba174c54387910b2a1cdc5bf46bf98de32443028c9502c231ec3c8847d13051a2631a85bb08e22d7c5c48b6d0c0a12ac20a85d90c8e16543a4872d1d422cfc6af9331128e11d48a344d197ca09f43a786bf09a2058434484ab162a32bc6628bf519c211f44cf46898b761a243c887712202452c2e98beb163113460b084d08d7f1d3c2dd8b2f16be2e245b68b8d095610542e888668d13327420a896c89a3411c6378aed192231ec20d8bfa823f047c5f041f183aa279208fc01f0c6211c43068fcf0a92169c0f8868915ca2c04161816125360bec0f086bf023e134420b8aa512aa0cb426d871b22a62dfa08fcb6b1716251408f8b768d7f31b45758b5d12c62cec0ea811d1fd617d47f6468983e2007c238860d1f9e15245f786c10d7e0584480868917ce331c1698e1c8d7f058435f46c197a6324c5758b5d04d64c22344c4170d111afe8e48b6b082a1a220f8c01f0c6211c43068fcf0a92169c13e81f115ca2c04161816105fa099c35f875f11a2105c360841717fe254456a46c184fa075498d82930d821b5436b873d0e46252497d48d1a6aa27541968a428ebf1d7c20b8bff12a22d0235fc9ff13ca07541498b3b169907c600f84710c1a)) (q (ReplayFast.packedGroup 6 0x3b7c79d90770a0a3d0476f8f3b053a3d24823903909d202847a387611e8a0bbc80f8f1f1e2d1d863b08e9f014240e42749047004a19847ab8401226a0dcc00592768ec33b7c79d80230ec242447a447618ec240e400e81c906ce3fc483d4761804a005c79b40a1802e028474f90931e9240643b050939dbe3cec0119091853a3d04840c0ef1bb11d860508e9f07d600740e4876120f702fc1328f568ec33fc43b0907587e23d4a80cc12b203201e2050cedf1e76083483d80a107d6009483a507b80ce0fac76f8f3b0ca646f41f88f571ea614147a0829d20f63d247a3901101b941ee81c84e91dbe3cec00e81c9053a4eec7a4929f1e8540e60129038a0f310047ab45058a0a3d5a83bc1851e7941d6037837322693b7e0e48edea0e73d3c2748bfea0e30e247a85047848a008c6ec90468a0b00942824f8586fa3e1474f50559e9a37f47a850479e8209447a4824503920b8c1268f4304a20b147a4503b804e40e671d8f569f5f10040e48f9584b23fa2698c4e909da3d541cd8d309f1b099406d92629d631bb47a047619c7e3ac47aa801b0ec23d1418a8f4f01020fb47a88f3d01a23ebc7c68f951e7d3ac671f8315061a3d2c1f08eb107023bcc4a6502d8722341203ac01b00e940a638c8412a03f034c79e501987223d4277ac3751ced07260e481911e75371e1b9839b072e3d546e38f4a839307240c98f488393072461dc29d1e812fd60e582128e0f3cec33ec29d1e9119860688f3c8a13033433041c983220722173c50103e507262848f3d1e763a7c0988f57032607241734509815a02e46ec80191de646ea18dc2771e890b9e33e8f54841b04c479e41c9841a3d5c74f80cb1e92060c05d80b900ae350469e92491e7e00c45fa8dd904b601a427485090a163d0c32b81c91e9a3f6c8c683f71e9e0c6c7a9420d81723d1474f8f4905ce092c0658db11e7e1c1c10a82171e860714106479984b601fc7a1478b819e22fa282c50b1c7502967ab82471e8a029461d4305832e04a2139c25b1e85093e183835c81e30c1413940ef84c63d5a052c4fb1eaa02c405680af014a3a7c7f48f32814b02941f7901f1e99029679e80c1016202b401884e900fe350469e90191e9a0df460e8be70cb21a743cc80a5049e3d247ab85050a1203bc79d813108663d4c3c5848d05ca12440d740ef825203bc07847998f323bd280cc0310a023d541c38be709d2194c8de90191e82407e2858f56a03306dc12681ec9877407c06d8e9f1e7a40647a080af18763d3481481f298773cf406d8e9f0262061402b80c106fa000c2198c3b1ea6195c7ed8f4920571bec7ab5029804e02c415b501f87da0fbc7a78bff1e99406603f824d0f320a741f88f471e923d4c7ab901185de1e2a805c12b02623ff60918f3a838f10cc0e34ff181b63d141c98fd29fd3017c06d80be9fbf061c125870e9fb701fc12791d69fa715dc7aa4faf8306061479d8141024d369e7a8839b1b4e3d1a6a5cd4b035d3e567739138890f121c1bb4f8d9cb213a4280916e9857091412382491e863d046158f569f0b0dd47a580471ea20dcc77380789ef3063477a4c0380622f9a0b2c1c5037a08ec60182410c4606040b28f6785de3d1a0e3c1291e7505960e281c700460b240b24c03838a06f4601823a9e6f44d405880769e6715dc7a24f2d830e3cf2690cd2100ed3c7e03f8f369e2f479c7a14efd830a3bd694d8f3a9de73d44773c14b1e8d140e2319136833313a4124800b00ce099c6a08d3d24ee0fbc1f88f4d1eae3d4c03280dd1cba3d2414e8f3b0332140a005c00100164482281c129268603bc2814edf824e3d1c0a18f509db304fc7a34ecba41e0aea764c38b06e12fce046818097630b3c50a4b9797e60b345d84ae385a60b545cb4aad955a2b8a75ccdd7079e350a75ac0cb23d5259e48f89669d673ff47884eb1879e0f1c7a74d259a2e31bc6924d8b8b86362a755d35b0ef53a9e029834c8ef3030c3bc4c6f809a170c6374ea180a2045a637c30f18dd349e2e08d269d1f17041598d6e9c8b248c4968103122938ee20082b69c3b17041598d0c9be317041558e4e938301344e04dcf801e0d6a58bc5f7162e17e24d6c1930591247e48f918913592f7e5ef8dcf034a06844c44dcf9462067c4c94bdf9266249c0d1891497572eac1668bde9b7f27e495e8a328be70df42f94da781b6052c03d4d7381b6356e02380769a3f036c03d4d1580a2497a56dc54f15b53386081904e99bb035429f4c4b98961fb266cd16d0b7a48a24d4c5bb135133562b19106998f155c9574cc5a05a04c47fd412f825e3efa661c02d135d080e28c837f040532ee16a879a9973157c8864cb7804e00941484cb18abe137a256c527095932be1f483e5063e0e9c92847d1995e081c3e84caf82c600a2652c6050a964c62651cca31a6531ee1be838318f639fa651c37d1cfd327e939850e993b173496b874c99274dc45454c918206263a2c8c591052532164f285c32649320e17e82aa9903170c2e0853a98ff170c02281e3037e078430f87c319fa08fa63ed1a5099931ee7388053138131de1248e3898e706d4638c24903d931be1eb834c8f07033c3c14b578a9a2d5a4e0c5c31b0d26ae4e08101135531b6081899298d7188430c84a492f727544bd897e98d318ac8ee939698c741ac801829d213d117e16690ed05d2) (q (ReplayFast.packedGroup 6 0x28400580c124923cfc05282728183059406040dd81ba3d1a077c2a9055617d40a740dd801602841248f4504a23d2417786c08143059405080c181ba002a050c0a11dbe3cec7ab83f101823d4c7a08ff11e8d03061f78f4d07e23d4c7ab850b0415028676f8f3b02ca3a7c1068edf1e7641dc07781f31e82028400580c102ca3a7c02b81c72321028600580a1039201fc0408f431e9e071416292c1228605b422e8bf283e73b7c79d81651d3e083476f8f3b001603040b28e9f1a7634fc11a8f4505ce0b940f986590cb61a743668f3d04da061475a855724a507ce00580c102ca3a7c03481f300020dc2173c0ef1dbe3cec173907706e308d47a28edf1e76002c06080b102ca3a7c02b870f23ae464455986530d5a001403781ed06e60d5c274836f1e9908d60778f4705de0b9c76f8f3b00163cf40c280c10162059474f80570e1e4644329803300de08d47a542e780fe3c5a11ac37d20a903be76f8f3b1e9230ec0b28e9f01de071e0188f3f037a42020ccc0af1bb103be76f8f3b1e92062c0b28e9f00ae002c06080ef014207241b8919081df3b7c79d8f490f3230ea005c00b038e3d340328edf1e76062c0c68f491ea639747ab400b8332071c7a6823501de3d0412481651d3e19841738f4b00660e0c45f800b010241ca173c5051e8606640e38f4d00ca08d40778f410492059474f866100ae072418682e723ae02047a783f9017e097c7ab42e7838e3d341739135038e41e47a645058332071c7a6823501de3d0412481651d3e198402b807f1e3e475c2748657049a3d2c18682e7269e3d5a173c1651d3e195c1268f4b038e41c47a6424d80660e0c5f341999ea241d40e38f4d0f663d2c0b28e9f014e071c7a6823501de3d041f683831e9e06645ff41f39dfa3cf20e3c351046a03bc7a0824902ca3a7c33081c9038e0df41f78f570c7613a40f98f4304be02fc0308f3b049a1eb402b870f1c0e194c08e806e849b062c1738f4883e703bc7a081651d3e08d412483ef0cc20df431d84e91eae0d440e381f31e92099412682e721e23cea173c18d0df509360778f4100fe0fbc0b28e9f06fa08d4124866100ae02840e4870f1c0e194c037812b023a3ff20f9c0ef1e8201fc1f781651d3e0df411a82490cc2015c05081c91e5a1c3c329806f02560a747fe40ef81de08d413381f31e663d520f9c505049a3d3411a81c903e619cc99f424d8a020b9a11acf450e0e3d5411a824d1e821404376424d9e8a08d403281c9049a41e493d424da03e3d1411a8065103207247a1807f049a4eec4ee8761017e0fac1ff8f5325364d1c79d476184b23d5a33ec563267108d65608235039249cc7a08f5704b202fc0308f3b1e8e0bbc33e42359e9a02f411a827907d620640b28e9f182a3d0479e80cb1eae100c1fe87611ea63d3c8e9808118423d9c7a4476182ca3a7c1fe8760982b49843118adf84b64924120423590323d340b28e9f1a8234f47ab8e7d0cf20ff47a791cb0e1a197456f80311e7e08d417a8f4695bf0df45f34ac18cf23d5a40cc4e903f23d5a353c1b500622f9c0ec86a70cb51c1e38384e91d621c1c0e484ed1eae3d34384c25915bd1c1e7a387090e0e02d4931470780c63d0403087068e133d5c0b28e9f0392096405f83fd1e9e10047a691cb0e1a19741c3901f02ca3a7c05081c900de0dc68058f3c82cb05942748d3110321c247a2416586e23d546158c151e9a0dc47aa81651e8213b47998709982a3d347ab83711eaa3cf402f81c904b23b6413c80bf1e9e0b9480f83ef06f6100c1838f5306ba0624249870923a61a7438b81af082604ac95a831b808e46ea0b2cf5706e23d540e48263158234c40b28577063534c61b88f551857036c7994c159eae3ebc7a288199fa60dc67ab88191e9a0e4c1b8801b1de601e240ccda71e8a30ac80f8f3d1d923cec0c2805907de3d441cd8ee7025630545c48f4b06ea20648eb91d31b8e370c6988f409dcf3d441cd8ee71de624a2773cf5107360dd47a58ee717113b661fe8f949d9302840e48ed90245370e1f783751b85371e1f7807b1c4a01e40578f4b00320dd418181f309d20d720e3cf4d1e82092402e901f07d602840e48f5707fa100c7a78f5301020c1c7c281c68ce73d5c1fe8f4f08063d4c7c283070102017480f83eb014207240e28f43048e071e7bc91d723a6071c1ad42e7a0760b9a105c3ff056e009c5608f56833319840cc4163861a3b2206fc189258d028601280a11e9a037c1f583f707e619cc7a940dfa03e3b7c79d90771b8e424c7a480df1ea63e340b18f411dbe3cec02c904700463c7c3cf8f43036a0b148a191e71e7e082c10a82e523263d127c6c4e92055371e06f8f53004a02047a7857b87f615ea339cf4f0af7118c1e140df81be3d040b1c0232101037e7ab857b1e8a09640b180df1e79058e012802300fe02047a181631e9d037e2bd8f45203e3b7c79d818d01423d34219904701be47040988c15053a3a7c7c68f488af73b7c79d818d01423d342198059208e037c00b866120223a7c7ab857b238219cc095870d1ea2371c03c457b804601fc7a1857b1dbe3cec162867ca023198401280231eae404403f80811e863d3c12f816387fa084c0b183c2a0233b7c79d9047031a02847a6843301be08348e04ff1853a40447a446fb8df63d4a3b0d1cb1e9d141627d8f568143) (ReplayFast.packedGroup 6 0x1ac32c86570d3a308417582d1831206a20c5c06500c2017c76784331e25015687987890dee1df439385cb0f561244031805f087210ec02a82eb05d2061406881a90d361a5c32b806b1a1e3bdc72b831106124b2202ac7ab0922018c02f805503160a7477b82d12046032c1f78e0282a712441b981530fae1f2c030805f21e6400478a87890dee22a40c280cb17c206a2454c06300c20bac1658912906f02cc79890df11c50086030805f029a2db401047438bb617ea059c0b315850b8621f8406816720dc40987430a5e02d405982e1016e15b416990a08e873ac405a80b305c2204c0098742914b304c80347439e0e019403188ab114a0b4c4aa8c630e8622a2783d38d002622a428d8c629d6305ac2034c938aa6148c31ec5cd0c7913ce25484f298c7018c0308c628be712a428d84cc82a7017c030815284bb097478f45678ace17cc7974b9b881e10345cd4c879d620a542c685931e0d31462988c510a6217dc2d184e293a3321c4e84b7199262812324c3b10c9211bc1d64b65a15e2d945b84f378982393a6facf7d02e240d266fcf370032337a260cdf50a4613026fac4b51499337e6ec80bd226933361a583470abe4e3a127d0d306ea436a0ccc1bd008a093c0cc4965859205b235cc49312c919166668cdf19b64ca465f424f8d72093c32286b8962b152c58a4645808a1912210c421083e00a2127c24f037a01140f184b9182119160de91be8673158c88b424f8d7206f46db838d06720e5c0de8dd904c6091405e91852492096c27483731bea3d1c864901d2106437487190950316016403f824f01aa19127a3c3ef07da435a7a2c9f304d628e219cc1bd008a017c07683389beb0c3c19e83bc86730ce40f14db7808a078a008c01100e50f6e1ed9198976b012c0f14b818c0618245da412f825e3c3a4d9c5bf020637d24b2c3ed01a6037c6db46a986fa1aa2229c45312ca26ca5b2cb8108fa2d92650cca1199d06660cc80769e8717bc5074f41830211b459a4f3fa6a63b9a79ec07f048e475a79dc6230c361292799c07f00fa3db25f2c32f20de0672245c19507f6122a2d8c5a70b62143a587cbe5161e154466d4dbd8aaa1e3a5abc5bb16ad251e0808946973b0b4c5ce452d8a5a4e3a5afc2ab02a1270e8ce8b0685bf099416f49678a96282a48fc91f12ce270c07e8b60936f177c15549ab80a636f2229c45312cb0b3416a89b6928f4bb497b491d923a26ac07f80fd16bd24764b2891d0206251a58fc2cd163d3cb607e853d0b26413a619cfab17a23f9a592c5bd0b7e2c925d1c5bd0b7e27fa5cbc54b186526c65d18eed13612b8e5718b96990f3b146434f1f8b4e167c2d685b317e93c6e16a8d0a9e2f0b543174cc995da3322542c55715093bf62ac91f68be70dec2f945438a96150a594c60d1651021626280848eb7180c3ad4c03870e300a4d3c59b134d3bd631a92828cfb11bc33e4ef387de3bd2690c0db1a4107260a381c89837030c60d4c6b888231aa74cc3fd1d312f363188bcc9dcf06448ca4edf8b4216a40fc85130802182c89b91ff00e53b2616e80e702d2185c8d5802515de060412b92788627180c1894eb58b7a4c2a3f0c6070fc12f062a68bc092bb15344ae45878b7e161a5c1c60717051d762a5875c9d6316f481f44d18ba213423adc5bf0eb5088e2ad82229abf11bc6af4e9f9a0a0f92703c2f30c49269e2d185b10b52269a6e3c3991101369e13081f698c30cbc6304d9b882a3e9a6a0cd3d003d34fe36f82a0989711ec6254d3d8ac6488269dc4c50a6534c62dc8746997711ec65d4cc5823a331267bc5db1e164dac6cd938e99af14bc9904cc585aa0a1c5f54c4b8346312a626c4b926d648f428649c7850e4bd2433c5d1059e49049c291608ce718d4433463da55a178229ec5bd0ce50f9e2b1933c86c7155c3b842858b864e8210ec52f138d07ae0ea8cf683af3314787418da06e40140988f1a81f311ac2af83b906760f9a034c0c3005a01a4329919d236a01f402b818d07ee0c2c2199191001e07ac1b14007836a016c10e803700fa1aac00391e10d4618f429e808b03ae0a142aa80f9209d30ee08e89ba986f408c7f781311ded30ae254819c8ccf16f48f8459180720ccc3338088899f156c0ea874b0da216442674c1582862cda5f9d1810c5d2f9e0cd826508060b8e247816105c5000e1f7800297af06140d449b581fa04044da4b33867a3132241c483166629625dec05117aa0d2a4bcc3172269008e011802712f232e41a54b33a5a6120c1948a468907120c96943c387d211ac1e183e0958318d499e4ab389120e7a524c2cd05aa2ef2521c2510f1510460fe841093bb012404d49bb81fa04d459992fe934f0c5c1b648bf8a2614641d5481995da335a2b4c5690a36148452345699492149454a40dd8ad2037233ec5970b4219f23d6c04500f11e662a68bd68ec316fc884419d865e0672383c61d07d11bee2aa89ba8ce703fc8f84661804a006c088450581fe04044d344618c6a0bea008c01103cd117661b90328823152c8e743718ac21392192c6d90aae1842173c1fd064909ce20a832f084d08d60ca90ea844f066c246420d8ac6290a105c12b02262db20f9c3d7273907260219118838f18740c0416581a6445206ec461082103060268b1a814b002c06c8229044d02861eb92d4801703747a08edf1e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c740b78c3b144204ac2dc80fb1176315461f88b9082a44fc198832700c2183c26484c718f60a243b94061941631545638b830c1201842c1c161173d03ee62685cd055a30ec07d8ca90b0619fc57a45839056058459e41cf987617341568583039e4a422c1cc3b17b632845f68a21055a177c5e38bd317ee160c90c80f70efe1c7427f8c611775328661d85cd055a17842068bc7012e366c5e94ad7882e2b5c188c311063e129c27246418f863bda145c02d034d0a2614582890c8131ee38e85cd0b7210548b687730516041a636c7c30832090a631c54b0e8d3186220929b16bd073e0e78a0a80cb0cbc0324c5b8c0a15346a84a219876316c49c40ab8e9a27c40558a2098b730ec62d8a0a952f154c54b4c5b855a17342f0877f0da219c4626cc3b14d5305e2a58c169877152c30292b2936b09047f2824292974d449268180922f245c4da894a985322042c2820c982f18146a84061855a32f40308c488ebf10f43af842a85db11cc1764c0f86e6305a5cec0d3181d000e065800288bb0b0422e45f38aa617ca594c61716510b0625d8b9c84bb0b0412e40418c2e01040218180948700c452142978c060a5a58bc631162d307e2958cf686ff0dfc61447998c0a1e62011c019004530660688fde82cb06240b24c17870e31ea609c5bf22a9303e0c48d76981b182497e472d816a1cb42514959812a01441f44825865a0cac4ac482185aa271a28fc0e722890ab6156852310420ab429185df251a209456342ad855a147c606854b153a332c4724c0d8a2a4aca5f5c61b047909ee119827a97d3366417d40e582aa039418247218e4227925f0c44115b318d4252490f8206181462e44c7882a131a2d9c6351abd055e13f8bdc81cb055c07281548b6316cc2d393490b6122ae48788aa94932b3456c45158c062922156c2ad0a292f76081917c95a709fc670420384060dec1c08f20855b2f7425c82ad0a32428c62981d11cad0ab61568529147d161e1698a4e855b428c5ee852915a6015428c858703a20ab418f8efe884f109c1564ad38a96155c56944278b16109a5eec5df09812f2e0819166975f052417d4b9d867632c25cbc555172d013e025804f03012e3e25c936b061a2b9a5aec4712671108621084669637158499c4af98a96155462d49b7a71e188c30d8eff094a26dc2504ac38c46137a524c605154914562948514936f1ecc62642df83260b7a4aac1030ccd253620a847b10c64a1c07b811b0299244e234862491c733e4965823c9057182441548ab994232d2454cc6d14c922760568c1890e7119c31085b484e71c741394865861a275a246c195091912fe288850f07fe12fa42bc23d176a08fa41bc01701223d02293c527153520ce02983a0905b123c998479d8c061e72415c605175d115620a810308a920962a58a969043181454b481d96f61e6a40bcc172001204e08e8bea901711e43cd4807823a11f446a47d78c6a0bf23eac7d514922e3a3eac2cd17391f464c589fb12521f0452041cb839608423e5c5bb25d11cbe397845a8f83068461d47bd809a4a4a33ac67505f5029e2ec80a68f73099c0a947b5996e25e229ec4150a79004e00987b48843004c21040238026008a060c01301811eae00987d08dab004c8f1464f80262f2a2c4c013208516160098b1a88bb004c65c44298026397205fc013017d00a6009802881c728fc52385531482292c4fd84150bb2038a203c32f12990d6e3b8914b06673ef497f42ed87ce0212174c2e903f6099c1a042e180aa3542156d0cd0b0a4c6208fc563023102de2218c0e816b158c04b824080cb0ea492840619dfa3c3202fc553057d01563028a4a8043303408f8c1e803b11a424f40158b121daa009c06500aa004c15387b9004201540328013054e018402f801d002a0454585402180ca0b845614013802602dc0328407016a1ee2009c013080e019417080b500421f02077c303066501960778065272103be03287b927260abc032c40700ca14644198ac31016173407781cf84fe03dc9e0406590662b0c032805f07420c7c2e685e50efe1c745f441b1855e06ae31a82fe8317040c867410587de44ea077c4412681027e0d8809f035502de030805f08b902d622181ce814f047413f8af8804304ac00e8015022a0082031c3ef06b501560098817080e018c02a843f1065015602a8013016a20b403188330a5e205a02ac0b7014e01549c682ac816f20b405ac0b709d2029c05a80610ada4dcc80e40b384fe231a055c2cd16ba43b2053cac31042029c08280551026018402f80ab0a3202cc2e0852f0a6217c407780f7235609ac405882d100e20ac97f8cd509521b5440e873d0339054e04b8563048502ae032805f01560e8a0a7c56112d902ae02a84450555029e4128055016a02ac13c82ab088a053c22b80a6829f019403088730fa90416031806100be007400a8833088a045c0a740fb8ab23182066c64f227d02ce1558054814f02dc05a856d2129018e4db8055904202cc02a886500c6015442b406380aa2274030805f21e610543bf871d085203dc3de4055913a2b0c0598813106e101c07d8105020603dc1b9806300c212440a984410fae1f2c2e590f3082a1e2437b805508ea062c06680a717ba3fba053c06b0cb21a743d5806500c222a405383f703523ffc14e82ea819b032c06682ec9153) (ReplayFast.packedGroup 6 0x6040738c009cbb18cc17e4b3987322e2256bc52b18a5083e00f820e915720640d38ad7115632aa4e6c01f16711cb62a685bb16ae27343bb831f03a21d6439646fb882a1bea104c47b082a3c0c31487a10f4e1c743a2820922d9395e682917b07bd386e31a8d988f6b1ed489a4d998b863662703c4f9257537b67628a3e9b9f338451f4dc787da0f1c3ca4daba33a46d421983f71b9e0c2a0ddc44503752b5e4558ad692f3058424746458c8a25e26cdc0bd23d10d2e00b834a96b316ec5ac4d998abe43ea03ac36f06da02c403a461d8c3a0bfa6c9c52b0bf135de13589ec8c8b0ffc2504319863219126b4c4bd0052077422e4d3f8c1611ac08f4d23a29e4bda4d3c475265d137e4d3917b09bd3466239855f16811a06239868093a7274c68c8b8493e3155c2a589f09a33040c6454b598b7a16fc5ac4d0f8b0a0f920bcd14d02f133de0818a6c8b1f180c2c74cdda2da458c70d458fa19a163c3e545cf8b9e174453b4cdb88f6174493f879a9993282c0ea89f0998324ac197892c997332e44904cbf8c360bfa542c5d108fa2cf23b4c76915090c462a98310997b175423d8b3c9977187417d4cb983aa248a658c5bb23b52f4610382f096c31b8c15d433f83fe4a42049c47301260cfa55fc1a700c1200628b838f0a1d069e29181a68bdf0a6c0868b34899f46b417d42f3a26a0ffc5a941ff81ce267a0d3c59503fe158c0e7847305e616a42cd81a7235e381c1a042f3839e16540ff809708e64a442b185df098a069c8d791fd068209bc56f82f305de381c2f784cf1c9e0fa45e88532834f073c2ca81ff0bbe131423980970ac64a4407381a70f27267c1f445efa31608320d3c12b2522025c10a82e502de069c29d8dc706e617bc676828b0f26158c23982f50682054c0df918e8f273c543c98f7a8bdf0e54440428b9a561e4c6aa41a782560a2c85c9035213e3df40a38187034e00b478c428b825605140a49045218e3e5c79a8187051507fe0ff81cf003e2bc42628543961a3542267c5a11db512b60878800876b124c5b841ff839e16540ff80970ac62d4c1da80970ac6118c88e41ff839e0b9425685e70efe1b4437184cf010a07fc68c82bb05aa17ba256c1cf0c6a16542ef84c50b9a154c0428a0b16c20a242568543055d07fe2628b0d157a07fc55f4c5b804e3b725e1c1952661150e2d980e2839f148c62d8a0b0b9a073c7eb41ffa4321dfc3a59397095607fc5548c050a86074c5e148258c061dc2203c825080d32a613f8603209d31f62dd8c7c9943174465d4a5b8a96296a415c61b105521ce30588728d530fbc3544c89815e37b417e4c7b8a462a6a630c52313d9315e13282fc88431614210441188222a9262ac4e507321382626c07305de3442589cb1300e5240628f816c8b2b16542e682ad0b7217843bf88e512021d1a2cac59502c22bc42e682ad11ca178a5cbc39509352d8652d8b608b2b0ab42dc85cd0bc21e046268b970b2a1dc2626cc4d055a17342f0877f0da23bb46528998989b282c2a582ad0b9a348c2f146378c6e27a2624c395088d30fe49c8921126e10444924c3b8c6a244a619c46504192a5e2a58a9697ef34a4054823e97b71034495431998ae32fc1d48cda8387070c18c4bd384b63fca376c6ed05f909ee025827a97a314ec1c5851683fb07f43cc4bb789562eda5ddd0211fda04c477843118a4a0c425d8c4ab0c8d28862a58d9292a7455c98a402195da00824a7ccdd0af106761978ead03391dce51087731d85101e4a7840712a52eae1ab90ac959f2b3c3524ba9817a3fda5cfc60b26f12e0e5c18baa9727174c3158d3f0f452e0e16a82d317252cf63018d68849f093c1c0837b21952bb65768b3d1911260e5d88982967b0ca41968c5695db0cac1968c349227182c4894ad7a49633024dfc489073920665768819199211dc659412f825e3fea273c6170c16185403989bf09cd2b5630687d70992079a563c37d20812886619813302623e8a1a5c025069523de207840b14ad22e681e8f270262403a415c19b26611e269528ed48e871d0c52245838b060e041c18f348ee72f4476b474388f6293a300c6011ded1cf631987428def41b427690b28c1f42b41be8f148c030df48314583a1a60e1c79245678866000a072c0e505f5139e1f483be899b0c5c8978978899309948fc44c7819606ba101c2030acd117e56583751729109e213838707023c42213cf19070642a21d7cad5075d0c9e19388f6875f3c641be90b08667047453043318a564c82193d3a51b550c462de87770e7a0cb4266858f21990a2617f82fb075e095c89141f58a3612a45f240ab8c1611b414240619876282c15685cd04fe4f040e78c3b141601842e682ad146e17843bf87890da21b8c37b80ab0b9a0ab42f0877d21ea05844808d511f6e3c12030cc3b141609fc03085cd055a4f040e7c999020629aa07dc7c30485018661d85cd055a17843bf86d100c20ccc50540619876073c626806101f607d430386090b06312207dc55501f507d62b085cd055a17843bf87890dee1c743718a0b193a074422f8ad703ea2ea40b08c9a83eb1054188913e81f7313403085610b8613142e682ad0bc21dfc38e82151876177c5058c9d158e109c0e88601063e0ca427284e700aa16bc2d184b903ea0aac6fc8e4b07361a9c6874061989a173415685e10efe)) (q (ReplayFast.packedGroup 6 0x126624b84991c311e4e0e49061019e03bc00184910cde1ee48cc8b991eca0c3c60d90650cba0f2481446d5800603bc252c441022507260778003092219bc56387831bba1e520a3c1471ac503be0e480ee85a30f141eb879308250726001847102de124404181c920c21f5477b902301860dcc25286010c360c3474f8b988187030c3378c1b0daa1964834869d05a1129623884a526621ecc30047d58392202c83041c9975a05bc00184910f72419c5e281c90f2e418c1b983ef0fa92f160b7866f114e3bda5d6c0c52045229660d80c31d09000e00190668dab034c337802d183619548f08089254e0f1436a40eb81a619bc6ca8716800703ac33788a5028e04f48118ef71fde000c831838920c21e0c32986f9175a121e2439068975b19bc3c1865d0e32196434e80d309260fc45eb879502de2b1a243c3ff046a0654243906480072294811813d1fde06140a38ef701a6000c2198bad20d12f0677b866f1b292eb677b80eb06e619bc11a819520ca36543dc8ed71723091405f840320d922963dc8b91114a044a563c7b9078a0f3c4ee8f64914b19bc0ff88a520c103be0bd8f6481d7408c8338bad1a5a1ee43cb8ef701d6418456380ef00923a22077c66f20c21e0c32a91e11bf23d9407790631767275c8364bad8f72419c3cb8ef701d6418433788a582de05ec4538f648f2f051c5d940eba0ce1124811813d1fde1e5c77b80eb20c61804001843320d2038c22383690a5607e48364369a0d615dc82d836920d903ae0288df71bf6361c5d68ea122f612e44b185db20b903a607580e9061a37dc6fd88a4975b01446c3830d068e01a45d68b2f00a2361c5e084b91baa41b25e0c0511b0e0c341a3855f1bee37ec4b184e109fa0db25d6c051061a00a483380511b0e2eb44d5917b088e176c5c74bad8046058c8364b919ac63bda59acd0520c92b1e3dc83750706418c0e48ef68cdf19bc811494f966e3fba452c4f506d919be09587b90cde3bdc4528fef025a358c7da4591879e1642452c12b166d19be03381331f6a19bc61b470380ae06241f88f3d0cae1c0a429d24f224d202e3cb90668fab0f3c5e288d88f734a748364797872e051c926479387da4192262c4c506691b56617906481df306c32a86fd0ca646d401683cf224e3bcc21a80ef0aae3362340ce0720d917a691881850af7214c7f744e782823fba262c4c501c5137694d8fee894716ec940445d9b0235fc312433f812e16cc19f833886a7025c657433d8bae0b4c757431d8b861a0217ac6330a6236d2174c1f9217d07760fd91c683b70b3417441d783a21ee20e2c5db0899054e2ed85f681f326344ff80fd125903ce0b480698b86025c94880e700d234f466a80ab1a322cd405d84e680d34a440738069016a07740ed406980d2184c94880e7012e170c0a98edb067603e4251831d058e3dfc0794153a522039c17a8153038a0d4c36a8371067600a410387d4838b054c12980690c26170c0b08c3317e901a6309929101ce0bd404b85c30b4a169c2d180c709ba1e4c0a9845d06e217a420c833d067600a410381c51016056c106857b0f2e46bc0308129155a0aac0eb909d114a3ddc7fd8f0f00d2417a405c4dd2522039c2d180c70f260dc419d8029040e054c17a87d5a47205b23c9c4dd2522039c04b8edb067603e425187931efe05b23c9d29101ce364c26ec5a3018e4a4407380b503b7076c61442f585ea1f5426e888085bb18347bf82dc85eb1f5423985c3012e158405a81532522039c3c984ad0daa139419e833b18da2ca40148b5d023e0bd4103880b02da3dfc983480b82b6111c3524793a522039c04b84730ac21e4a3eac2c11ad2039c9484789875215023b0c5bf0ec2184413386d925222f3c0a942bb8b7e18246de86e105750ba694880f724261b3c36886e10de20ba471a47458b7a321a3a0c62b0f4a19345e08553129e31a235fc5d305aa202a0bcc0fd260206840bc421d8c064cd2047ca8b14ea11ec35f8995011e24d48b987410e3a4c54533408f951629d423d8f030f461d143c08a33081a29642078a47043a2a547ba8a99054e34fc222808e843b3c0c2078a470f461e043c482a704391d1653a8a8b0e8a1afc4ca4789a1e62a623a2c7a70e8a11ec5c846bf95161afc2068a588d7f2a2c53a8a9b1e06299c3d084150e3a3f322e4c5c309ca18542da451d8a763cda03ac37300ea45ec1b68025024a1e22279c5c909e61472358cac706f60e1c771466d88a212122c2c4030941077e0f08c431bd1013e02781de89930d4c33640278d62006c77e860d004a009c35f87d503f23b7c26484f90b0a01ca3eac01b1dfa2eb235fc6b100363bf43058025004e394403991370b0b161422f46b180363bf430586130c1a2eb42648da5253a1ac403986bf0faa096417e4efd8c1a1f0c03b80b1230e139a56cc4430c3a2b62778c55712a93bae2388b768bfb176c2fe466d8abe1b5433685889b27081c1a98c289303176c6c942a18ba60a844c0862e8de709fc16986f284c712e429585db15ce36c405e8263226a3c2a14ac6d10e3a0a542c992949dbb152c1568c049aef35dc5194b4d8dd62d3276dc1dd03b600a2563cac71dd5219e23d88669daf017404083f323ad3b3e1e78d3b86ea198c37f91d30606370c19a84e91a751c1e30d8706800f06d40038c709d63370c28d83349d5b) (ReplayFast.packedGroup 6 0x3ed433787b90026062400780d309263d940609061009a0f148cc816f03521a6c8e1803520c6018c116403581824184026803d006a419418681c8809b003c7b2803d009a015c320404d8026124c069803520ca0fd40c4808100063ed4337806b0d72475c9188e03238647440b7804d20c6018c3008fef01364e02026c0c120c20c340268fef01d641b2026c7b9001e3d940609061009a026410a80ed1eb61ad401487ab056a0b140d9820120b101ae0609061007a030c7f780ef00c621948364063807a003c7b2906300c61804035935080c700d483283070cae474c06980031f6a19bc031809b15c23bda077c00f1eca0304830804d0026124c069818908ea00d433787b90d3606a40d7816f04d202641ed905b045208cc0768f5b08424d5c23340c3848a004c24980d3031219bc3dc80c320b641b407591c30d36352a075c0031f6a03840609061007a004c33780ea8187030c83640eb8616219483140c380063ed407080c120c2004c24980d3031219bc2bb826920d606bc0b1869b20c6470c18540c1807a003c7b28013092600d4832866f01d2190201ec013092600d4832866f0182418c01e906101d23bdc1c8906681830dcc0609061007b00f483340c1806a419418380130926034c1fa866f078e03a42098ef70e2e026c8e98062807b0dcc0078f650026124c06981890cde1ee41cb8bc10d361c5c01e81a881370594009406b8282419a02ec7010cf500f60b782d12331004e83390690136004c01e800f0c021f0c7b2403d8cde000c7da9069007a3bdc01780cb00d6194c04d906325363fbc0c28195006a41941f9805d01021ee45c8870e807b00f400987b91ab5003e001800f1f6900f601a90650136418c1f983070026418401e865501820d7402e80810cde1e0c0698ef70bd213a4122926f20d90306009803520ca026c83183070e0a00f60018fb5007a00d483286fd078e1312009c01301860302064d133160d030e0018fb50026418401e8373006a419404d9063060e0fcc337849101a60f1c07484131dee1c5c1cd91d30dfe3ac4835401386e600d4832809b20c60c1c1f9805d00063ed433787b9072e0e5477b906b01a600bc0358bc10ca646d41ae86f70852417c0c38fdb20b2065400940c1a0c200d4832866f06d20e6c77b87830ca61be43368376813703bc044c3ff091900d60018fb5204600d47b2800f82e2003a01ac0c32046026c834849307e200d483180d3078a419c0448d0508260e440758ef6813700d42819062806b030401a819508c6123a01ac0c3006a41841ba83ef2046034c1e290690926104c38b80eb23a6026c77b40c1818600d4830837507de408c06983c50cde0fec1db90690182062424981a9082605bc38a8dab1eb63fba061c0c308c60a3a061d02301a600d4830866f20d20fc40c48493018206a40b783b11dee0e0c3c1865301860fb483140c3806a051c83040c1806a4184833866f0d36195c3c18ef7018240b483140c18cde00d4830869b0cae1e0c77b91d320d2026e0b28ef2811300d4830837306ea3414831405986ea0fbc18584330d0a1c3473b403580063ed402c8f65006a003a02cc30f07ae01341a6805907fa41b202cd067247e0e543dc83d725aa12f4060804d0136057c9a6403582e2408a007c0031f6a003c07084dc801f419c06480031f6a00d433780591dee003c8329367254d003e02c8ef7001e12943009023001e12640619069092208d202cc00f063e000c7da866f1bf2011c1cb8e25204605047f7810920c60164832830f011206141ea835481131244249823520d101661f78059019200d403e83c9060e022445086630cbe19dc8e1863f0df2041c5838283076610c421b84b71d69042600790231c4a05047f7818500063ed433787b320d21294249906507920d52007d061001e0dcc1ba838120c61a04835400fa0c2236432f86f90cc619dc33788a71dee0f3c0018fb5006a020c6fc9067001e1094084810703a6418c1c880ef1a0a290483283e106ee2ff423b848683a7236433186ff23a6197c1e7807d00ba0c0c7798dc3066a18e42ea81d30a36154c1418cb08213000c7da80e10af5003e46c86630cee032401a8591001e0422252c3891a0912660018fb502e2124c06143ed9b5613721d6c0d11a0105962198165129d08b67f780e10615059621984e720cd03be077830d02ca2eca0e4c3c507920d1c0268f6482cb0e2c1c4906b02ca1ee42bb905b0e1241b20b2c195093903be0778da520d9051e337878301d2197483287190f2a0f1481840efa0ce418424880031f6a19bc3dc8df9204603bc77b80570f0603a43299065233a0fe468280bf087e11041c7824520d6049c7f78b070a0641a40b2857115ea1f62077c3911a0a15ec8309065078e0fb404080d30922000c7da866f0f7201640c283551eca19240b78e03048a02fc200906c81d31e0c6ee8dc68007419c001879301d21b54077906100a20c346c38b9908de157c74f40ef8daa1e4c3dc81471dee07241f68b3481d3000c3dc80ef13ba11bc9be879301d20eb42528d0481d308b407780490f260c341c48ea122f603a4666422d80061ee4077937d0f26051c77b866f1bee37ec8ec822d0932416c82c906901aa0fc481181c90e0641841c389ab20d51e4e3dc8003028e3bdc24890630daa18041f780cf0f260f142098bc10e2d))) (q (q (ReplayFast.packedGroup 6 0x18a408d815088ab03dc080843792fa0072217c42905f910960138aee871b3b547f9838d09da404a210ca371332068c5474407864e01521facfb9025a2cdc7f943e78c464aa219fc5db15a10cae2e691b285331814631421f81f203fc0808986806b246c1b9832b065a101c4dc80fd168500760e7801d126a00d449585590b7624f430187710e8e1e3c3ab87a10532087a189c60317910a663018923003a24d42ed8937125e12a4609851b1e0210bc679421f843e10941fa421f927a007449a8035125615644968cc10b1d073e00e8437126900d600e8935086e073c4938923003a24d42dd85c1006a24cc2378631127a180c10f83e7124a2d3414f421f927a180c01a89330c621704491801d126a16ec49081dd0ab630343b8892522960bb47228298806b073c248803517be24f4493801d126a16ec2a98312806b007449a8553127a180c0e789271246007449a85bb0ee21ddc8a58669067e24941ad89271246007449a85bb1242077401a821f24220a4a19fc60312460b3c606876103b9073e00e8935067e24540e7893b08aa248469f8931125a10842a689388843181c21044559246007449a81d50e9a1b642ad85bb0c22181449c41cf867e00740e78934886f2afc49d433f9246007449a89390a9a0cfc0ee8085181a249219fc01d126a24e42558605086e24cc19f80550a4a1cb221bc01d126a24e425586050e5a158c00e89351272153423985bb055a24ec69f8235127a24c435f8924884b146429288f100a90fee2388284803b24bc00e893b0b96329449c401d803a24f2187c40b00a9007600e892b0abe0fec2378b0100aa24bc30186310b8624b42de8415061e14ac49b8e5706ae248c21289210aae25545428915173e24c2212c55f07f611bc5808353172a053c0898e451faa17d47e1430f87f62c04212855f07f62c04160830e884b24bc02a855f126e137c1ab852103f243821d7c5db0bda137c1d7401d87f6180c318892f0aaa24b42de86fb00aa1d1c22b843f0f4224dc780847508fa007449843fb92720fd4212806907f624cc49685bd0c0a007c3bb8759187e332c218c40f00a9109648a84311272181421244318a9624e2212c92d08432b4c49143fb8aaa155c495806912410fd65ed893287e7265c0ab8a6887db4be497f41bb85361f0c575929b037503b62ea80ec87b700b445243ad830e0eb216ec60b05b90f561538ad8879b12e456b42358c1a0462027c59902d2185430b861307c6013c1198b410326182c92181e3046a2dba1b1c14525c908862ab822085c3110c33942979026164c55c40e391f601542078a6480ab27ec52080551426038c1e6892881c7038c1b18a45147e29044fd805514260a042df82e1149e1d0c2e88297144e0b3c43385750f350a5e2e884150c660a9c17d82ff19b60b2c2a48297129a129c06d8d731af213921b1c9fb06c624a402a8a1314820f3647d8a3e86c70d8c4ab82e080ab0d8c17080551252255c1e683d5144d0f365278a4514820f6c68587a10e3a1d0c2e8836305c2170431983d7147e28f44a183cd227d0f6e02a892905c20b2c2c38a2706d30a9c1b440559482176408e89fb04fe16fc02a8a4f147e040420a936117e2072438d86870dba1ca423f8647026a04dc97a82a5087a032c16b84ef0c750f5e30682ed063a291a1eaca4f13f601541ea854b14950f562df8bc8878f182c0138b7886c7293c1b18a27131627ec51f8eed0d9e0ec687a8fb686c70b844fd8363147e0ec42218a41016624a21d8ca41149e262c4fd8a3f020617443a1916d25161c6a1b1c2e106c60a9c93685a50b4e17042ff85a3222227ec13f86330762262c02a83c713c2155c6e743c786e2158463680e486c70b844fd827f0c66262c02a89292602452c3e88a4506c6278451f8ce10aa615545238a3d01e636621b1c9fb0b7e0d8a1d8c98b13f6074451f827f07610b86526859501c629344fd82e100d237b44c542e1949a2784156855705c229321b1c05506c5030e29582630582030c8bc43b78b7e1dc43a2914b063e3c2414c43b395ca2c5a1d8c45514810e2e2eb82d30ed10dde4d483c70f950da631982fa86b716fc1ad435984d628ea1aac3831fa109062b0824086a74d445c483e8869b231c2c6908a866b17cc3a5876b0e9243d42a992bf1e024ddc5f78578861f098c9c7430d923a073c48d430b922e2682146c64b0519054e2958152860f11bc1f3430394b6282a171c1030e890b460968ed2856b45b49cf828386522902134cb3b09c109162208ace846b03cc142422d89761392114cf43153504f609e8d148403310c6e941dd997224d20e9c4730ac60d4a0e4c89526c106be2e8847b0b7a2cf20b2c3811d75058e0cd82e2828f2dfc75641418b862c6a088c04901ce05ec088410988ea2f32083cd1b020e152c2a989d0820f2c342e68097053603dc1568fd71a3503be0ee80b481db0d6425984f081d711bc7e740c38ac222146058c1f00a636b2060c54b0ed9026e1c5917a813309ac4fc40638132026c0318581009902666df809904d6026c02689e70b963294664409b9aee0266031804d04ea0aac714854280c701341558c6104ea148c6bb806280d724d48db8a6680c738a42ab92b2809b09d47a281e118860aac824403d8c3619d465f40359242331c4934013815e096464f400f858a2bda001d0230006) (ReplayFast.packedGroup 6 0x1410a816f230a372c7f98ed502fe092411c80a6800b08547fc816f015e02347af81ad1fd636c47f98249135e09b40158005007200b436581e3201a3b543568349167207b41c6901a835b3d7c7fc81d11a722f4c11d413981f204e2088c0f9022204e60f08feb0ce610345b841119cba03e47f1816f016e0a9c00e821504e2086c0888feb035a281c14d8ed502fe032c11b822b1ebe3fd404381b702710a6e00e866b1f42040453341ad9cba09c407c80b7054e00740fa81ad1a520c6c3358f5f201a4d4c8a2832f0796298c1468a64835b03e405b82a71cba09c410d82151fc640240c3816f05ca3b54065817f046e3d7c04386650d3a10340d6417f816e0a9c00e8b0b01f2367c02086330b8204645cf8bd5268a05fc8068f5f09060f2c5599016822309c405b82a70d76044210dc02b23763b54018802d1fd608cc7af41119b9648d458540f9816e07d4153811d0039029e6618f5e8083170431980b701f20a9c0208cd5014e07840fa8b37003a0a6c20c83b7081e04747f58ff513ca02dc153821b02223d7a207d19b169239721dbc6330b820bb4533429b81ee2c14694829a814f02dc15381f5082a16f431980410b8233544f880f9166e00741db80a715e2103c20c81011416281c4fb85d909460a1c5d84419823a3e82053c6330b8202dc15380f903ea2cdc00e82ed1a82281c77a8b0508ea029a207c0f719b10ede23982a705cf34a475640418c2a168467680410bee2ce48b891ba81f302dc153863301f107d605b82a70c6607d41db82e714ea03e618e82f501f10b9e05b82a7003a29840fa83b714f2280408086330b820bb450b8947242629c43678d3f0dc2279c1738a7c876f07d4207846f016e0edc53a82a70226280400e8a61020235f408f81e113ce07547d8440f816e2804153801d14c2263c089840e876f02dc1538113131e280400e8a61076e103e20c8a72876f02dc1538113131e07d4500801d14c204042378b01081d07d605b8a01054e0074530863314a607d453a83b714f1106608081a11f510ede080827f0c0a153c20c8a410a6217dc2d183b688330404194917c83eb02dc5298a01054e007453081010c6629e425581f514ee176c2fb851917c907d608081f4881f02dc15380550abe0d4c760827f07062f721eac05b184d067667c88931b4e0b220a8cda70dd904266948dcb048503e630b894b19d902de0a88a0f0c66444c0ce853102a204244918a01140e02dc2078f010f4a19340a880f90c66444c28c85530af2099c1ea82f9140a0b2c94389fe881f054423a847b093a28120cec19d02a228020cec19d00aa02dc0a8840f140a127423a8f010f461cac86c89fe833b054450741098e7a03e405b8151083205445008437016e12a40a880f90c66444c28c811d141e27fc20a819d04122814314810913f910de0a88633222610dc2988a06886f054405b80f90e7a106602a8a01025604741b8c35700ea404c90f8fd483d71aec91a4151816e03e40f5831f0832115423a837103d618cc88981510a6229d423d847d151610dc54041518c66444c39e81eb22f6054459c860f00a9115605b83711e021e8436880f925fd10de2348b96883317cc763875286e307ac18f80b701f218cc88983710a6229f454d85f30ea21c8c8b68a6e86e307ac05b80f90e7a45ec1b88151083210dc5d58ca6886f03e40a8840f0833290400e811d2002487c7e2415189ee18cc889815103d50dc60f580f90ce60dc40898fc486e318cc889849d02a22b3a0f5c63322261cf40f583710a69023e0478a9a83d718cc889853103d6124407c84190aa6145462e44199536180c0478b0d18b907ae05b80f90c66444c28c85fb083214c40f58a93086e2a2a0f5c67304fe07ac3018437132a299c6708b0d0cfa19fa21bc6030aa631720f5ca7d14de2a6c20a84a9033a07ac52f867d13e9106631985fb0b46169c2d291130b8244441b8c0f90c6617ec2d18419086e33f406d837100ee39f40218fca886f18cc17f44199dc2015205bc73d08322a34207863322261cf407c8419016e14c421b8a4124fe4a1c604443799a6103c61140b7883202dc2df873d151a2a8453b8a95086e154c65044378c66444c2fd85c50e7a10645468aa114ee11ec28c85a705ca287c54e8bb7086e4a5c3ae443795422a743a08a94883302dc07c873d0c6617ec2e084370a9215542ab8455083230ec1f68c46883302dc39e86330bf619f457984190166250222acc310cfa2ba221bc0b701f21cf46548cad21be323a05bc0b70e7a2d6a05bc73d16d203e439e8633170e02dc502927f250d02de319873d01f22e1c22a845708c602dc39e8b870c66444c28c8cbb0c3a11bc1658267086d118e23a847d093e11a45ba44579246044c08e929b1f41115620a80f90ce6281423d916d250e1c6c165872706d24524491443795f22fca20cc46f016d046e2068a6481f3046c07c8a6082a3106417f40f9823603dc0a8816f12fa03e20a8c43702a2046c4c64151823603dc339897d14ca11ec496833302a110de537811b886e040408d80f712fa24f221bca0f0237046c22a867301ee261c07f843688ab115408d8103020219cc31991130a32007405b846f08d232ec30e89910596099c23e88e517e5115608d86731922280208dc11b08aa28020a8c817216d046e20a80f708aa2814104847b1246)) (q (ReplayFast.packedGroup 6 0x1fc44688ff120e084e90d87590f4a3eda0d6c08100fe21fc45e88bb24364ca43b288b30dd6058490a886e801f088c00781ac82a33dfc7f0816c801f020403e807f0c1a182c0078d4702a2354a007c3e30c16183404b8231001e084c03980bd077d08c68cf808100fe363470f830109163882111c631010201fc0d6920b1c3e122c998421b810201f403f8843111e242411086bd243507d603f883d107e20ec2ec8905108d06de2e9890482f31f1c0b9c6e7028f19a411040a5814a20d4002843f0886051c238894b010201fc0d6860d0c162aec67181519fc20b720a3c0a5106a05444068169028e001421f84430c6a05cc0db81f502f105ce03e87df0f7605cc41f41f58b821c4448981f50f6e40543e741f580fa040490282b50fea1c9434a91d4836f11bc08f417980fa1fac3e288b102e7254c8ea4151814a20d4002844300fa21540b987c8828f0014221807d028e21543e4815102e71ec43f74151800a10fc221821502f1051e4068005088610fc0a3821502a205e43db4151800a110c0a3807d00fe0404111815102e505e6238894b02f206b6388896c82e700140809205087e170431a82b522da05ca0bcc07f24162aea0b9c8d711ba1fcc458855f173d051e0a3868f22961c7c0b981031c5505ce491931510b1051e03e91d502ee04e607f8922814b04e40a38835014a05cc0bc87c902f2020414688c082ff1124002417982f2248c040828d10b105e604091b10e721bac399871f240a18cc2e0855d02061f1c3df87b71a8210343e2417391ae02943e7885b016623120a8c7250db219c2052c71102a2216c00288c5088a227c46b82a70c66170403e807f11e61214204847b1dd222cc37487a70f8e342c43b82cb24420be45d787f5020602947dd4151800a1c4422282a70c661704040807d02a21ce434a86eb02f21f1c0bf81ad11823b948ea817324421fca0d6c2a70c6606b4469927f162106b623b841b054e18cc002844502a21ce437587c702fe1a54399872b0e3e020403e8ee523aa0c7c0d6882f22d622b45968368835b170444281ad0fd20f5c2068898835b488c27f87fd1a8222da0bcc1510e661cac38f8859109e215420d8477244643640bc885e82ff0544399872b0e3e21c443a886d082e11dc91190d910f205e64c0882e82a302048d890e91181051e09c8081120623ac46d841b028e2814388845b046a1ce450d86eb0f8d051e48388db0ba6188c0028081083611f44658bb90e661f4c38f872b088a10e44518a6506ae44fc766882f063e221447c413980fa20d42e08633000a04e40a38151140a1f4c22288db114629943888235173e11ac3fd88b523aa455c27f4151828e04e400286330b8205443888235173e11ac3db87eb088a10243f441518c661c4411a846b02a216fc0bc87c911a622bc15388c119b6153c4664179800a01f408191d50d1e1c7c216916d02e611143e64173850622c20a8c00510a2248c2228409109d051e31985c1028e1c445cf815102e6200c3f18ed10fe505ce03e81a101fe05cc347871f22da05e442c415180fa28143d887fa828f299431985c100fa21543888179173e1fba09cc6330b8204e443e8603028e21c4424807d1bc21c445cf87e4828f155c2aa883b1a7e21ba09cc6330b82051c3888b9f101a01f403f87c70dd21a4c8ea87fb081a0afc2ab8138828f020403f880d0f8e1b9c3ac921b119904e63f58d3f0fbd0446932824281f3193c65f40e3a09e0a0451140d194422e340348eee816f35bc6b88624814f3b3c893408d837a2ed203ac2e70225010668283e080731f040598a64800b02dc153801d000a087c08981f5023a2cdc7d040058c6600140a98041016e0a9c00e81f50072023450489ff023a054403a85310bee168c053901b01a23fcc7d084ed17aa404c80e84010f19034680d8fe301ee2c140998d29071a2b0c0c040a7816e0a9c0928127004a02b405d82b710b901d602a832900ea0d5c8659013227a0492046c0b7054e07d404680a7142a034400e92130d9e1b6c4108a6e81a302dc1538633000a054c0a88041003a03dc09c80d1015611b459b81471609034604680b7014e2854304827f0c6600140a98a6903ea0a9c00e833317461764531841b01a22cdc80d85310ce6038a053c633000a054c05b82a7003a067405380f7022203e409cc3f5204d044605b80a702c20234531827f03ea0a9c00e8333000a0444165880714dd044605b82a71cba4a6c80d8b050a62347a07cc0b7011a09fc319800502a629a40fa82a7003a0ccc5d185d914de180c08840a7816e18cc0028153033a023413f8a6903ea0a9c00e8333174617641b880550a6229bc30180a701f20446068841b02c2298a07ccff302763ee2068c4ed09d6130a053d01b02763f72046c0b703ea0a9c059801c8073010405b82a7003a07d44fe8a5104fe176408e841517e21ca421d847514be3bd41048a56800b4a6c05b8041000a07d407c82a705ca3f8c33f8039042a27f413f881b103e176400e8a51082a04045f886870dba1ca43b5813725ea0a9421d843d0196061c12883f723260dfc2bc403994b227f40f089e303aa3faa002d29b01f205bc05b82a7003a07d41728fe302220b2c1778ff901a204e40028feb035a34a476a817f04623fd429f86c9138e2d8436e400585ca02dc153804101f20bbc7f18ff901a2) (ReplayFast.packedGroup 6 0x3df40a382712376005c0218fc9025a37d446790030cca499c34e8b9d2179051e0948cbf0212113c85f4129817a30f42b0810b0212113c063410b84e202a418d936e817b18cc98f93210b4602f417f82fb04e20b2c0948147108a05ac0548c53003a023c28d810a828f35e4629856882534c8405e931f0252211400280550ad215841d741298c662fa4990801d03f20632085caa114ee2a3408e881308f6164c43140c78aee422205ed32105d102965068aa31336243c5364081881a2a4203fccf7141901f6532840d1859017e31a8bc31201003e04b9144801b000419a400987ba07fc0c040018002173400085e50efe20c4302854b1a62000600080a510290006000880900fa01fc00481470d210026085807d1046475440640018012003c040807d000223cc40188d323621ce434a80c68003003400080bd00122994475808100fa46c439c869523aa2812000c0090eea020403f805f0ec61cdc0a8800102520024040807f1d4623b2000c009017a20d4318877500be1d8c39b81510e261d9434a8759001e05a40528159111200046cc88b282b300243ba805f0ec61cdc0a8873b0102116c2bf854b0f1d017e004808100fe017c90d8151810223bc46588e080bf020403f915300be486c251890880bf454c41a8631001e05a40a88d991176017c4664151810201fc90d40bd801e020403f80bd0e6a1d6490d87fe817b002400787f50102232c3f9400d8012003c052800d0fce200c05e87f4801b0294004808100fa0034479889703461cbc20d88e6801b0024040800d23721a348a9845910b6231402ec1031e45003600480a5010201f4425888908b21ce434a805c801300244348009014a225c085800d120e46e434788d30e3e040c8b688e6801b20d400781690019042e00787dc818f475443440958b760a7a02ed1d51105002602e8095010201fc90d87650dd600240528234812b029402e800f00fa01fc3ff887b1122485437486930f5e282a02ec835001e05a404a80c702a2002447f800d88d21c447e74009810201fc10940018a9600340048001010201f403f83d124e20d3c751817702ea102c0cf833700ba042a0a8c60302b2152c20681510fd5056620688ba82a3020403f91b90d221a543ac8172818f0254052889110fe0294007854f106a05a4040807d00fe486c2068763111a1c4c318846907a20a14443840b0e16223c2e8849b0956269a04ac603014a020403f80951122152c90d8759069e212a04ac83508d6003c0b485631f9e02542d7841f018e23fc470847b0ba20542063c08100fe486c39d854b0c061504751878f059616f43d580c7119102562e9809508ea20d4235800f02d2158c7e7800f02a3020403f8159265a486a04ac83508d6003c0b485631f9e119c0a885d3012a05663ff88ff23724a2c346415188d6003c0b488350ac63f3c04081510c4e15043ff88ff03461bd48dc415188d6119c41a800f02d2158c7e7809511fe11ec4704095877211ac040807f0a96486c75f873b05961eac2b180950c060fa41a18b590f1d04a62a587e080bf16f46de400f906a0294007805e817b0b4c0408459242e2e2a050c1010de5017e02f80bd003d017e02f80bd010201f403f82db014204a441d887d05a641f47c0826b211a094c92a4129817a028403e807f02b2211c1668128814321ac44b888d0ede1bac3d48f1b110d017e02f847501420544435876f24763c5a0a8c0bd00be11d4050815102da203a0a8c07f036e20ea050c0bd0141017e05e80a100fe017c0a8815910d60b6c169907e82b302f40a8807f03ea05e42e8890502b105e644380bd02a207d40b6c2cf0395054605e815102da05e4420847b107d05e605e815102da05e450d847b10e905e605e815102da01fc15e86e70eb219a4375860302f206b20e5c07f057a1b9c334807d044106b603e807f044222420bcc08100fe15440b9c5470afa18420b6c07d00fe225c423812910f9054605e816c825305cc15e40a180fa01fc44b884710fa05e4434405f817a170403e920b21fe3f6410781510172057c23281cb0bb604a45ff805f1f323e0c7c78f6108662e0a02fc0bd041e08440e680af139a020403f83d90142139410d8ea300bd05b60b6823b08f620e20b6c08100fe22344838a1b108223fc90a855125d615120acc84b0aae0afa05ec08102da01f41118f93044601f4040816d02b20b7c7c080bd035a3b9c7ae82311f2208ec2198f89047201f4040807f1b0a3dba11cc07d0102142c14e8f68817b06b40ac822302da020403e807f1ede02f405d91cc82db05640d6816d07fa054411c416d846205640d68223050608e403e807f05be3dac1468341247205b2146c07f00fa3b9c7ac8f7109123ccc219823a82db05b401280e725220eea11cc07d044608e2141c159035a0542118c1ad090905660ac823105060b14344834085072f440ae8223046217046a08881185201440e3423980fe3dca0d6c161035a01a45ac8239035a01a4141805f80fe242443d805f14150a0e040807f1d5108e6040807f12163a8c48841ad847206b403f88b5120e286c53285550c0648542de8e0e8477221c47382cf10e908d643587c71095088e1118097046908e603f887f10d6155415f884a846b08d4206887e846b08d420688bc846b020403f840d042622ea118c223035b10340d642238102)))) (q (q (q (ReplayFast.packedGroup 6 0x100c43983131b8a38346978e5f030e084a00ac00b0a32099c2a980150af102de03180130016170c2cd859704aa09640b688011d2902b631086190882091424f4063815a09542e085c30c3e018c5d28ade815b02b42e0800b0b8614cc6cd859b0b2e349c2b58800815b09642cb859b2472004c00585c30b8214cc28b880107260aac35240138c4202b417385c1055e007400980e6815b044c31086190b82187c05682af016d02b62e185c1061901361578b6c80270644168400b801603bc02680f08017013406692390b8224ec0568619002603c400582fb032e0b42078c5c1055d03362e0804d127602b42e180cd188603c413c82af0016039e6d982f71a19033606680e701e309bc12940e78b82013449d80ad0c42170c05f80e724561aec6e5923516ee048c16f891d05f1039e02686210b8618642e08de91bc630f422583670b0a45fa066c04d002602b62e085c3015a02c406d80d9019a09c418080e71276310c6d48cff03d604cc69a8d6481cf170431085c30c3e16541f480e7045207748f6877f0da203c49468671190903c631086190c3e34cc6e48e93026604c422e813d1b45039e2e082af1ba5033606d80ad003a17041598db31c3a04cc1688d351d1d01361b9804d019a039c06d80d9074203c42e1859b0b2e170430f8df105d22b7c2898c3c81e30c7c06c80db016202b409585c30b8209c41808b0f1886077c67f8d4319ca376c5368c3d18360fbc2748653236a0d741b0841d2199039e19180cd009a03c40ef826f04b6039c2b5917e84b703340ef826f009a18842e0859d04b607dc8bf83fd08062f8423388191d2d096e026859b0b2e144c16e40f18646033402683730c42170c2cd85970b82167461e84e90a2645fc12d83fd08062f8423388191d0e39ec61287050e1a1bf432e80f11bca06644198d8a81e3300c0788d2f1cda0e5c748425b809a17042e18c3d22fe0c8c066801304de15aa066c04d019a0c7c1d0839d029603be1568e4e819b03bc2e18abf0b9a17943bf871d0dc6033426d842d16ce32ac64c8103138a05843b78ba681df170c55f8a66811318640c982fa810317042e18a98809b04ac02682ad1c9e3a4c22083910712050c6e48d331ce2368c3c181850cb21a746f882e5098e0224730404d809a18840778be1010103be2e185c106ce0c6a040c04d02560204009826f01de0a2a0adc5c1133503be2e185c114da4a34073801304de02fc510859b0b2e167c2b5874f0a1e36c412d89ad14460a04670899b0b6e17043a785c314424a3430886eb14da03bc0ad832706321e44916428b8ad63a72073c5c30b820c6a009c5c30b36165c2e08de724d609dc0ef8013187902061b985c30b8202b405880db01b209c41808c4303be33fc6d48d43187a0d940409031064e0f246ef40819a86306c32a91e10c3e0f141e183db086a05bc6b280e71d41013609583730b86170430f8d9b0646036c06c8c6b010240c418a83c507860c7c6fe804d0516085469987791aad0a2e2e085c3009a28849468a6d042a0b8c14540818c42187c1f283270b820202193c5c114b90c8e6cd92390b86166c2cb85c1017e004c18dcc3d05b90c4e2e185c111550c062e1864f03c107ae09585c3026604c46ae81eb1b110b461688d908403170c2e081e104010be667781311ac10bde31086190c3e04cc09880b71a6a3642178c5c3034e31ec1148c9d17090ba691c85c10556170c0f08dd31b7e1a2411482d31c790b7e2e185c1061a3572129c59f0b82095c129825905922ab473241df8b8617040ef42dd83f23a72168cd0d026236ca167cc431ac90b3607f8cdc857f174416a9158856f11c415b42bd8532282a15bc60d1f9d0ad64a48b4d0f5108962558376844316fc189408388e60604041815d044208940fd81d105e2132214fc0f30c6a02ac1fd87d704f605aa14dc5b9020e1d1a14ac5570a962af2146c34b068a267c94741ad864606b2141caa30a960292094c1290405092647b8054847701c4157423984b2315a111c01d0446015211ac52b0bb62c5a118d04f0b26199a0e3c18704960eb434e81c684471dcc358838706f60b4475e40f388de03cc0a0421b93323b14535400180020f5210cc0012675084e0008a428423000460c420f80021e2a0ffc0010ca107d60008b3e839b000410c41cb800230820e3c0011ad506de000870e835b0004321419f80021e7a0bcc403044d05de5cd8a1a82eb0d644fa417384c2095417b416d8a66037c29a416b8ac203cc5894159858a3cfa0a8c6030df5051e4c0861b181504a62fa832682172f2c776410993963b1463c40fd8aaa295207ccc3912b602cc61640df888a0012063cbf10dae1a1c39487230ebd02a6080829480870dd402a400b8016010a049c1111b6d010e6948d1f0f5a32fc121400b817a34a406f80c704e202a4085831b2376010c946801d01f20bec0498fad1f82002c26583cf1f96296421483391d4a2a2a049c01d0202024c2ca8a6c8127158c049821e81f318d438381c70b2a266c54880fd03423e92063c0df197e042494e80c681bf04a42748d29042a0b9481a8f7d018a051c05680b104e203e417f9087048608fc31a8199000642fc02d82491d3209b485a86c7113a037c85e41479a523df418d91bb2152010c7e488cf2172198c1c891d31b8642c2094c01d1a5208541728129206a) (ReplayFast.packedGroup 6 0x170c4d58c6f1d4e380470280972396045c3868d670cba2b82018c03124b206fc8ae80530056170c0f08215006600542e0803f00ae33ac68b8577224e0f3c6998d371a7613e468e405789d215dc02b8e711bfe39d435484f91cd1015e274824d0ca619548da91e11b86449c6ab8d5909f2353a01fc0011a1235247168853049900c601980150002170c2cd85970b82011c6848dd11be600c4289803f1c6e085426084b50d4e132c02b8e2c806300040238dd1002a37cc0da8d090062033c67385c1006613a42e185190a76018c1b982150a0e1a9c32986550aa646d48de86a303da243463b8c9304fe13e45368e2f183a370c3bd85d9082a0c2463e40478b82005401984e90002170c30f8067008e340c2bb8c731a6634dc359853b00c613e438683730486022e68e8c251b863492023c0330b82005403384e90002170c30f80cf008e15dc7088e130a76018c27c8373048638042838653236a472c6e18e0518de37fa023c0330b82019c01884e90b8631cc35591bd23c2194c4148373096a023429d8047049a2704738406789d2005467f8dcd0d5215dc6ed8de909f237aa031c0330b86170429d83730a3200540008b0d00c6374431e8c4280c71464274806319fe37346f586a909f2376a031c0d50b86170462182290ece0eac12583f1031e07346818031041d00fe01980150b36165c2878513007e15dc2e085c309820004310861f1ba2310c2ca8e9907be015e1c48e32807f0054019800109d2170c6998e371c2237a40ef80cf18e61ab4114876707560fc40e540338b82170c61e853305b9005600085c30b82187c0f480330a6630f467c803f002a37a411e8c4313de13cc4f640158002170c30f81bd002900fe2e1821503c2000471b8de9042e388a019c06300ae018c045808d0066019c01f408d8b8617041b9853b1945019e2e181e109d2019c27d8e7f03be37a41f78595006208a41e28c1d0fe233d2033c0550b36165c28683951d2900fe2e1808b006607840338063011a13ec01f408d99460e8402a403f807e13a42e1859b0b2e1704286853b06e63a040538e748117018c280850b1d3900ce031803300af34cc27d8d368067018c0198e7f09f63a02019c06700c613a4000861f006613ec65180550742015c1218de918de00c4414808b1d1500ce03384e90b86166c2cb85c10a1a14ec1b9808d1cea00cc053cdc30e1a1974414408d8002187c02b824318de37ac74680311052022e94291ca80cf00040318e370a0238bc0338dd1000234240188e2f06fa015406784e901160e5471691831b85022e0008e3280cf00042e185c100ae362c04681e11c5a00ac6a48215014d018e00085771a120e1c02a851909d238e42858e2f07420e8c03180cf0002015c6e88c030caa47840338d49006246346378e3080cf170432c869d24b6170415780010292050c6b68daf1b1e10d40b8840d17ad018e00085771c4d015e0298d8a808f37a40008e370b86170430f82431aae310c2ca83c5011500fe02b8d17007e33fa00ac85703c1004e2148c8280172a64536832f14b9000600980010b86170429d80010016011c6908d328017011c000859b0b2e002c00a8ae71a66006c887400b80c6011c00085c30b824aec29b8e7f1a661f0c67e800a80c7011c00085c30b82018c29b80dd1a66036c3e18cfd00ee006c1b6800b1cfd018e00a80470002170c2cd85970b82143c8bf8063098234ca031c0db00ee006c66f4047800202b468286210c3e018c0238e9e80c7005400080ad1a0a019c02a85c30b820d1403185830256111c24884c11d1603a473840ad80023204033800100aa328c0008089870e0152031c00100aa17042268e6b070a3a4a02bc0330062375a023c9c107bd00560008c80802700042e185c10981002e02a86210b86187c69983751ce20d141a58023008e343a000c5c30016000454b851904ce18f42e185c10c3e29b45068a9914f62a8c1418415155625744f98a5d012e2b7a000c00100c6004c00585c302d900060318013001618842cd8597000200541c9851717c2186417d81790b36165c2cf859d0112393476c887306250056000800b00c6004c31086190b82187c056801501b209c40728c4907d2165410040158026000405b80ad00c6186417d800b09d2005487883eb06ce039409585c1189236cc6868e411c86034c89d40158c320bec2cd859702aa0e3c40081791b6634347218d910ace3932000c063002618845f0800b019a002c00a818300c60bbc27480130256039c02b812b06e60e7c0a1800119f636e46dd80cf0209000662780011b2e380414e8e548003034c1f780ef000237fc89d8d0281df344c89d8e5280030fbc0698251000207fc329870d1b860d749ad8d1680af0dcc2e08c491a5637047048e5b1cf2015c067825107de07fc0db870d0ca63aaa073c06305de004c005813f073602066ce8e09053a396a00ac063016e002c2cd85970b3e167400a839307363fa428b83fd080621cc1898e90802b018c009800b0256146413385c301ce00542e685e10efe1c74040864f0b2a0bc40838c048103069c2cd85970a2e13a42e1859f0b3a0fac1fe840310e60c4c45f8dc51a5e39ec5448c8b019644ec26d401581ce005404040e78016033627c838f1d29005603182ef06e6170c2cd85970b3e17042ce8517002a310c32783eb07fa)) (q (ReplayFast.packedGroup 6 0x2c7421d82ed0e5209cc5a34071807e01bc06f806d151229c42e9827f0b76180c03889d5090211fc4ec811d26c2040420a8bf10e361a1c36e8647026a04dc97a82a5095e12a406582d7033d01c62e9807114ca25cc08e81c880e3298c768801c80df018c517406d9512018c01f8be31932001406f843f12ea32d463a8ed116e5018e50180631512019e2a9822080c72a2454082d30c0616fc01f80150442331c2a489510aaa0744605806300d22952031c2e515fe18dc19e40598a420152022c27f05a61b4a01fc03f00c22a1a01fca87034e00fc2ab8a87040a2a2201fca8113d22a1c00a803180d21652017d2190efa43d42e3862b1dba2d3c015c2d905ae07d200ac0451512280c110802f002a154c2ab8afc802b00fc018802f0056110c318801502a618dc2ab8ac515fe0cf4544402b8056155c581402f805600fc0178631150d00be01f802f006603f2017c015145e00bc02c85531501016601f80310886054c5018a8314320ad45444057865a0152022c015145d00fe53f8991002a00fc5938a2b0206437c5ec403f9322280c0d1803f0da23bb42df829918f100fe37882eb05a62a22019c001060d00c600e8a71140602cc5314015802a00be543802b94062a2415685c70c06178c2a58108802b00140158443002a01545448603005e00cc0188a6301660c444ba4033800a005402a802b08862a24017860318ce25a455b854b193500c60008005002a01540158443151200bc2df8603006226f44af827f26021b3c36c86db128a0afc6168ba108de157c560403180562a2400a805502a210540028443005e180c07c80f301662464778893e805f180c4d2892316aa2d8c188853d02a22dcc2ab8b4701e62ac2015c02b002a10c2015ca05139229940858c96802b001421f80df1512264400a801c80334e744df401594e229fc1668a628027074c042400180263a5400985c30b82000400a917f0635005600a839b1901000600c8015000218842e185c10c3e0e4431687b31a0a01541ef844d029606ac0308aed1c8100660098e95002a1704015844b02960062009c0150002170c30f8019006200cc02281e122ba06fc0888bf70ade04ac0a5802f00260e4c1cc8e79007e36747358e9101c20162009c013002a006430f80330b860784022915d037e2fdc0a58e928027146400a80190c3e00cc2e181e1008a45740df8bf7028a0664009859b0b2e170461e8a6d251a144c200806300ae4a440ad8103007d018e031802f802a006430f80330b860784022915d037e2fdc0a2802f0061018e0198015008a45740df861f0b86078431080010222035c35d859f0b3a119c6d280bf04ca259202bc015006606642cb859b2062144a019c0310026006400a80010c42170c2e0861f0066052c1cb8d2904860fa46218eb9064d00ce02b8013006600c400c80150002170c2e0861f1bc63a4c1c983991cf239ac6218243047a035c694856f04be04ac6ce80e100b23a44214808109f6238a02bc0010aee38ca019c013003200cc01fc0150296015a019c015000218842e185c10c3e34a403a8243059d00c600a80010c3e00cc07d8030806731fc00a4031802a0064018814b1bc6004c2e185c1188500c60098019002a000431085c30b82187c3d693511296090c48e8031059d00be00a8071003204fc0a580010c3217042178b5e802700cc0178019002a000430c85c10476004a019c02f08ea170c02a803306be149a019c033005e11d400c80150002170c2e085b7075600fc0a58e3319d23a4c29b87c318fe13a427d8d551bc6001c704403f802a18844a5891e8067006400a86210b8618642e0861f0066015401f81450a5214ec22e403f802a188430f83530b2900ce03180190066018c0178019002a000430c85c117ce0bf401f813f028a2d7a031c019002a052c1cd8063007e044a031c0010c32187c3108d6d0aee117201fc0150c420b9a017c019002a188401f802f00c6052c1734063802a1884173801500af05146bd402f807e005431080f703021f0c01f862101ee060400c8015005e011e0a58d28805f0dcc01f816f005600042e1802f1c66370474880d503120fc46a68a65140a04040d486970d3e1c64209832f11ea333c108884c807f006401580150b8200fc0a5844a807f00640158001006638cc6e08e9101aa0fc46a68a65140a141408187f7139e071c42640339af600c600a8145022500be00a80011c6639ac1cc85771d2500ae3108619094100660008e27003200ac2bb8e4e805700541cd8e488033170c2e0851c802b005400085c30b8200cc27480310032342470b8df3019e4eec8de865300560dcc25a853b1c6d00ae00085c30a0e01b40378dd1005600bc09586bb022a35b200cc0310066005402380570002033c30f85c303c2215c0d98019042a1aec27486210c3215dc033803f05ca018c036806f005e04ac08a8d6708ba360c35484f91ae9018e329865b237a1b34638826d048e37ba01fc06700aa17042bb861f0002170c0f088570366006411f8c5b0d7613a40318653237a31c400182b1007d019e2e185c106e614ec607406380da01bc017812b022a3a3a02bc0310c3e00042e1804703c2215c0d9823f0b8200cc27480151a0615dc6388d331a6e1acc29d84f90e1a0dcc045403f86e63844274803f1bfe1e0c32991b51b86380427c8e12807f) (ReplayFast.packedGroup 6 0x52017c02f1531029601780a480ff00bc03f40e3805e038a09ec02f153d04de0178c42826b00bc5c04133805e3d12098c02f155904a6017874e824700bc61a4117805e3102088c02f133504260178a9081e700bc55340d1805e2b22067c02f163103160178bf8815700bc63240a7805e32ca04fc02f1929025e0178a22812700bc52e4091805e29ea043c02f13e501c60178a0c80db00bc51c406b805e29b2030c02f1545017e01780d0809f157c19d822c807f11e453240378f8633f4049403588de033a018c58300a900be0178515154a152c959402f805e0ab458a8a6a805f47b43c085b9005e2394412402fa3da1dfc301802f1d8a259c95b402f806a00bc03491ed0efe16e4018402f805e08142ab87f113cd00d62ca8abf00da2a6a018c299133100be030802f006200d450289eb14362a4c13f82d506561b9415c8a8e806b177c31a8289055e00dc13f80351abe165201bc2ad0606283a01ac05500e214a40e88f2a806301842ef8031006a00dc01f859501e216cc08982af020a35c201bc0f30b2900d6027803180c22afc0058031151500be01a8215006e05bc0174037806a018401b804f940a264c7628a64806f18340788594806b018455f8037009e00fc01a8a06809f183470d8594806f16e44f58a930b9a180c98240358b2a16cc035402f80c20b9401a800b104e2a4c156802f151d00d603082e5133a1f6c156802f1331009e23380148043001402a86230c2a0b84031894b006900661948054801f1854309800f003208f48d782fc8033003c01080190016025c694803719e2182c4029207233e1adc361812d12f500660078021012e09bc2d486150016009c3e18c5507c6182c2d485a10c2618346ec920105f601cc0a591372316006428b816c804f467c903860b006e053467882a70b2a2062010c6150c1a0f8c4da400f809e183430982fd240208e40f3400b88e2002c0a08561001e009c06786350156017c9a8829f1a220bbc56a400f8c6a002c055847102821584007852d265605aa007c00b08e205040138b7704662b52005c027001634a428f8c012289002e010800b005a009c0d8400b801e002c5a980378c160a3c626400b804211c40538237005a003c0138b37006e451428f899f003a002c7594037804e0084157802d887e0012010c021000a11c4013894b00aa003c016402188e2009c4a58021055e11c40d58d11046e029a010c027001e11c4010800512960154016c34500690086007802708e218d42ca83451786147c4a5801d098214ec01081231171009e1708109004e003c016803f004100b60138109001e0d1431a82e1025611c4248821502de0b94260853b207a39cc04f80a70d361a6432b91e1012245147c380c5010e00dc016905306c63c9a048ce730f86022c11b8f2720a6142484740278212015431a84710ac2050403480ab019e017c04887c3004e0d1c179845e821311c45f0400b8b2a002a07fc0ff0d164c5207cc161002903c62b1846f014d00d609483730c6203c4250846f0c464cc4221810906da275c44280f90bea044c77c8035215503e631880f10942188c442846f2662110c08980f9123600d429290d48213110c01281250c6203c4998866102220422078c44306e603c408b8427040617b41ff813101de045408441318d060e0456540f186e6499c01280f0822f17d42218373022e04a471f866101f9045e2f585f5092e0dcc31881291c7e0ffc6888001196e04560b08860822317d407e41098226041407c4107828a4932082c21f1c8903f65b6801c81f7158c1a940f981f20e1c0b240f986aa3b0a078ce3f02510006000864481df00043da40e98002070a073c00109e9039600084cc81bb00042d840d780022d7206ac00103c9034e0008d40819f000456040cd8002317a065c00119a9031e000911a817f00045a040b78002258a056c0012679029e0009338811b000418b408b80023862042c0010c49020600085b480fb07c45334071807e16540388069055a01f400f85e70efe2bc46a889671e0a0a5416a8b6080fb000403085950abe2d7461d85ab0b4216a42d685c9165207cc0088b5280eb155c4124071855a305c10d8a0a80df11ac00a403f807e0182031c00100122d7201fc063007e177c260806f0c062c22037c229193901b68f6877f0c060a6a031c063034e023a031c0630b2a003e00084710c6a158c019800f19aa025c4ac83e303c626d2031c03f034e0ab4031827f0b9a274c9e04063855a18d401f81a70b2a00cc90c877f0da21b8c3b789b0807f069c503401580c628bc00a806d061d00560378a55000200fc00a82e100da18cc02a8a8900e20bb46038b7318ea32644ba85d304fe4094080811d018e4bfa038c0710c660204144807d00e9020617084710ac6025c14683e880fb000423882ef23ea2b5470a882b105901d63eb8de724d6123c5a940718c660c740348ad505120bbc935842480df01bc52a803f002a00140368449054e0da40dd817b0bdd01be0008015007e18cc6a08c45086201b65448603007e0054036806f05ea001406f843f00e201d46338c390aaa2adc5b1407580e201d4104807c80eb01c43018a65188a155455b8a0480e325cc206895a80db00fc036843f000a01ba036c00100da2a2401f801500de18cc06f807116c628145b2892316aa174c662811d082a))) (q (q (ReplayFast.packedGroup 6 0xbc027804d1686280400480df124600b4502820916a101360178009005a060a004c02f0012011c502804f0f090026017804f00120d1400280630bea00442248001124627f450089ff141e0134030871f02be050403a4009805e00240898005089200044918a0100e2047459b8f9c80c700bc0048113000a112400080631f8201c60278b6a80c700bc0048113000a1124000804f068a0cc4504917b140205ac7e14009805e248c0028449009e18cc238894b00c606ac230808d1f9e4cc40cd8071080e2efc004407187fe38fc7338bd516d9018e01780050bda17d4224806300e601c406189b680e700bc002844908e22cdc2fa80111296248c027877317aa2e6404b4063805e00142248471166e17d4008894b1246013c1a28072809f00bc0028633009e11cc05180a5124611244a580210bea004459b831d00c601ce0398097812e22e2010c02f08e6023401080ea814b00bc0238a050862028e017804f141601b417a80a3156a12ac5008aaf082a18cc01680d315522c345ac86050bb20a1c88040a3805e00b45028a01009e0bd45ac8a0b01460a643d08f031709028e017802d0c66013c0698a0b03fa27da036c02f0c66003c065404f814a00bc05380a300da281c2af8c0b009e098a036c06d013f027c01740a7805e029c2188a05013f011c237809e814f27fc2de8a0f141228044ed85570c06105465e86670002281203ac5bd141e01d44ed40a3814602964ff802f01be248c0168a051402261c0d080fe81470524051805713fd027e0178113023e03ec04f40a393fe054c507409d9d6e05e47e14097805e27fc31980570032281c18e89fc80e70524503407180b22822008c169005e168498f82a70c2e0b9c01780110b424c7c1538b3702b6001421f866d0c6633c43618071100a04b435b8bd5012e47f4039409782b6185c30a927502c202ec1fc8e83017d004601785a1263e0a9c30680110146027404b40a38226027a008c02f0c66004204fc1050d6d027601786170b424c7c04f82a71296027204fc02f06a20a9c5c480a3074e2d2a04ec68302da2b2a04bc1970d0502461b78406811b252c6884009830200243de4087805e176c2958981171e1e1a038c07112e225fa038c47d00e101fe01785db011a0594073407188f225aa035c99514662a2c54d8f23140d017e05c9168805f01c403f80a5005e021c02f8129000201fc0358cd90121021e04380f3005e000403f806b021206bc0484087826a01fc07140619a46134202ac6030b7a10542e88646805f0154017811080ab01c4035807f020608c4081858b0b1a4bc2017c02f00fe01c404b808704fe04c403085bf0442015406740618b7e03449678060810f04c403885bf00fe021c06280938ba61e72043c131012e01c403f81db04420aec055408182060202042c0f502c901fe2a5806080db10c4502402f80da01fc2ab802f026601ac2de821d01e5013e8bc804e80ff00bc043405f803e00be0308071013a021416580f900fe002c0178b11018900be07c809d0836017c01785bb15b6024c042805f005e153416580f90c0e1d8204ec05f005e153404282cb01f2181c03f800b014e28b43c48761022d024e08b89770155021604282c903f6017c017879900c1021607c807f0016017c0178071010a105c04f806780ce28aa042c05f01f200bc04280610b76153462c408580be01c4163827d01f200bc2dd914b00c212ac1498adb03a202d43ad80aa80ff03e408480f300fe11e45a787a10e6211641d3820c80ff018478e8977022d017e07c806100d2017c038807f075216fc3028c8c807f0ea40a5803f25a1020620a842a80ff02ac0918151022d015609a80c50262331a026c0190859008e0118fc880973adc0bd8fc2804705b47e0917b00aa3f0a000c0010046011c03f8110808f110c002402380020412008cd1f191201ea000c63508e2128407b9145000218d406c82fd016202bc0b1400181ee19cc8a28023000200442208b371a5201340e740118022035c00580470f8610a4025855f013a4b5400d82f30109012e260819e8023122c0084001a28a11c431a8957005a252c0008d110079000601684710ce6255c4a58b37085218d417785f50bda2b540408da7019a098406e85af00023bea023c1e10096157c04e402381ee19cc00591450c6a118417e8c1504ee095412c80470046255c2fa85ed005a020625f8e590445008e07b914508c20abc005863505fa09dc0ca926b1d92035c12c825508e22f8408a83d31b4204fc01185dd010214ec27e855f09b20216049806b00323ca40bc90d0810314444b78e0b22f23bfc26081368047002c13b825904aa49ac07780850102145c1488539027a070401184e300b204da042c00b04ee035c12c8199010a12b470d80d5033f14ec09bc13720ad02160cc800b04ee096496a856509aa438479c817b21a900f617f808501b208dc01e419980b2130425c813c832f01545ca4191834226ea0c7c47b05a60a5a0c3c44d038a17e20c1c40d140901561bd805482f70de402a417986fa01520b8c38300a905b61c0805482d70d5c02a416588a2108a0b0c45107810056236801482bf11a400a415b8c1600520aac60b02d5054e2a9858e82a316f454240dd8b5a03720a5c4b1075225820a4c52500a905162e7879c82870e74127805480630e94018413f82be) (ReplayFast.packedGroup 6 0x1c828407982f23c52035c00b11ca0512016c02d163e01e2010c5bd0b7e0082000c00100d50396000830a805f0adc01740e3828e00ba06fc0010841037619f802e81b30ecc01740998002026206bc3cd005d03560008a4881a717f401740d180022c92067c001175103360008b82818f000448b40c592ae00ba061c14f005d02fe0008452817b000457140bb800219e205cc00117bd02de0008dbe816b302c01740b380021b02058c001159902be0008982815748bc01740a99a0e00ba053c445005d029621f802e8147110c017409f8be200ba04dc631005d025e2ed802e81230004519408f80022042046c001145502160008a2881070004591407f8002262203ec00105b501ee0008b2a80f30004598407780022fb203ac001146d01ce295802e80e314bc017406f800228c2036c0011469019e298802e80c717ec01740618002277a02fc0011421013e000889a809700041544043800215542a58bc6800b00144c64039800228b201bc2d3006b00044fc402d800223f44684025805e11c431884a10336000416d8ba912f1008600289a2803300dc0f04011933e2ef401785eb09ae02da005ca6f14fa283c0858a7d133a283c20a800b1536154c1a6801d0a2a00bc54d8553219a48b402b8a5f088a00441ad8a0e802300040f0822902ea09d4825400b800200bc20a899d1476283c2df800b14be157c03489f502ea155c0088667219a18443bb8cc701ee0c7c362875905962214550808308222892008c60701f22bc2005c515005e283c2aa834d003a1054866831f003211144618c5080132c04017400594c2001453780011456312c532400594de27fc002802f000228ac16985bf0c0618c4533823514d24afc19e82b521ea1c8450a8dbd00662942002c067000300bc012800b000a17d40088009004218cc18e8a510002046a004c035004a0004004898d00722982010c02500022994016802f00160a9c0218105004a299c2a98001001218cc069806d142a00846064043805e00940058a670aa60a9c00e800114ca00243198f8b142a0ccc0c8898d01a600b62068a50800300bc000802d004a0c3c5284001805e001400585f5002218cc6cc802f000a002c2fa801101e20002010c07d00110006017800b03c200b40008025054e002400e89e514ce0754010403d803a02cc53940258012009401e8101006900f62c6858b25e2002201ac02f00160a9c00e4025805e002c1538009004a040400e4025804a00bc00580050bea00442a4811900120fb403788e4804b08c40044021829200bc0168005001617d47d9813b020e2eea005c00b007a04140178043007a002c089803500120074025802d0042000c0278fc900be13b47e18fcb1c760094092811d1f35017e4cb87c11519013e017803d009600b400e80430016044c01a800507360e3c7e1804f1f9615b405d81270415012e021803d0016044c01a80090036008c75b80471f86012c0b583f2809f02e402f81271f8e10cc7cd4021806a0082023c09b02e23f02021c04714c1006e5c4807b00f23f04058801b00860dac7e14047806a29dc01e801d001202a43d0802f0c6629f493f92be807b00bc06f8047007a01362188a72807b00bc06f8431005e011c004803d21be299201ac02f19ae10c4017803519ae002c004804d133a29bc02b8156809b00bc01e80350aa6180c026804714e63364532404d805e180c01e80350aa64c8428c833119ae002c0048113003a013402b8f2d1f82134c4c28993013e0d12026c02f003a002c089803d0c662fa41998f9a806b00bc198800b0012265454d8a670c06040c0268a8b008e29d400e8cd911f6152433f803514390136017800900160cc44ca8a6702062a6c3018491011e29d45868cd8807b000400588a9001100860b981f6801f11e407c400b805e002c31982ff004209ec007802f008e3baa007c021009e0922005c02f009e0014026800b089200bc0268633001e01840be803c80c300bc031804d0c660bec03880f700c200bc0278021009a002c31982fb05960024765817680c300bc31982fb009a018c038810d009e0084007806104820d1407c82c3080e02f403f853480c300bc02680050c660bec0318071021a0184095804f0042002c17f800f02de08ac12e820700e617ac06380e5080d01ce10a8b7d011e0d142418149064101c60c0814d02b20f9a031c02f0c660bfc0268271009e0bec00287970f8601dc0c08837058a0f9a026c02f0c660bec17f825722ea0134017804f0042018c1a2863305fe49ac17d91a3000a101c224913517aa4512026c02f009e008403183450c660bfc93582fb008e089c241804c80c700bc31982fb05fe008402791a300c644f40388bbf228a007c7a04071805e011c00f802f0c660a22031c02f066200bc31982ff24d6013c0484061805e005c31982fb021e0c140a6404f805e335c31982fb000a013c30680f905860b1403080bd0bd614c403183e718b602140744063805e001403080df0c660bfc05e838f05f6064c327802d009e03e4336860d19ae008401e81f9030210145ea816080c300bc027802d003d013e017863305f649a417f4021805e18cc17d82ff04ae01b401080df19ae064c59b926b1fd2442c0c6801c804300bc027802102fd013e017863300da0bfc6f3804701a6133a026c1e1209a40bc1da90a68013)) (q (ReplayFast.packedGroup 6 0x23431587a10da23bb403f8069000f0c3c04240058022000c000800b17460b4c00282eb07621bba002c2d304fe180c0958519198e08842a98005000e2e4c0c482d30ba618ac6a287a10f46086463986d10dbe11fc35792ff01920a8a003c2d303724afc02d81b50f421e8c36886df0eae4bfc151803b01c207640d686a101da270a002c55305a609fc9c4862f054223543d087a300b606d40c286d10eae4bfc01d80e103b206b4350919d237a04840768c708007002c00189510016000c1698603000214644ff8005140e1fe400340059746002c00182d3000201cc50492bf057a1e82001c035011a002c301827f0006004c6704003811a16f400585d300061834058800900e9000e00586030006085403f808f011a00040118519001e0014048832f001a01b4038830e800b000401180cb00ce001412440138a9601d2007c07f01960212003d12d141201c402b4005800201cc0338069018607e40f383c6800716fc03083250e9900060038003000a002c00081d1002607442e98951011a003c03740138c064cdc2a5807501be0112007c0f908f23e7c4744007801602c400081d1000a1d3400586cf21ea2bea001c00b000a000c003846f0b7e00040e8860305a61d340219128800f000c2378005003e002a001c013002203642e285a70b42169404d80050b7e002c00081d10006001c01980ad050a152411786bb18b6003c4d682cb019e059c1de88df004d001e06c85c50146005c00c400381b2168404d808b000e032c62d81811d4e000c00e401981361d3436790f516f6458200bc0d90b46180c05780cd018a1d3405f86d70db226cc3918095010215247b180bc8027004400081d1000a1d3436c809b01b216840f08d990b7e002c3018add0c21003e06c85a30b4e0b240df802518220072002cba30016174c00280091415001e06c85a101850006007800b000e00045d185d31a8a15cc3ce400f81a2002c00380750ba600262a5879c800f002c3018005002e0234058807504fe152c670807f0072054407c4005806e002a000c0050022000406c85a3012e002c4ff803514120cf49bb801b0f42314c3a58a070be630ac02b800913f900160058603000a003c05880190026154c010841502a203e44aa800680430b4c046401385a60242007c00f00220004051809b002600cc01e401380220004007846f000a16fc06c85c50146026c0058b0d1039003e2df80110002036404b806a800b000404d8011014602ac00880a31e7500060058001000a003c2df827f0026314c034801f05a6010c04684a70c061e3c02a8038803f16fc2e988e50f39004e0078005042a002c54b822100ea174c13f85bf104a1b7c5fd860304421d1c3d08029167a00ac315400f92ce004c0078b590126002a009c00f0002002c301802d05a601ec68d8a0b00260894041400f940a001400585d30002035c4b381f91d361e7459e800f0059001600585d30002001400f896700fa00b4731879c800b27c42df80010016088400f806100ea4c3c02f4001800a002c4c98a65140a040c3018eed18ba1b3c2a485530a9643d400080b500ee4ddc6684005800a008400580310082002c110854b13310106005802100fe00c6081805d21be00e2010c0210016004401882670132282c14c8431081a1d543d080a713b63c0c0208a0716662d12020c4ab16ae1e6418f81fb02862fac1a880dd19e629da01ec07d218d00c6010800b141600a630180c0804b014c7374003809e000a011c09f000500760518030803709ac4ed40118096000a003c2d300fd000e94d8007000600745028011014e00f2008c01d003600440038a0500de09240118a8b0aa608845494023897201cc071855f00d20b04011808704d22cbc0f78028803b0074218402381c636c4043401d804a000c053801d0016063c0114025811a00942188003014e0072012c03500723b44005401b8006006c0538025008200e4046803526c60072020c007003600940208003014e00740d284950e7e43d43f6800a807b00f45324025800e006c01280418006299450280a700790096001801b014e002c23d80238072007453080a11401006e0038249000e00442188a05151a0164005806f07160cf44a881d713d5004600380030022001c0268005000e10542188a050316264a008c0a70226041405c8fa4800f000c051801d0006028c003811300363e6c008811d0072005e169800a8023006c00180a30022029404d8187000e044c7df801701664d7a00dc0030146001c0824017800e082a008c0030146001c08280030146001c08980a50036000c0518007022600447df80a5019e0dbc04e40118006001c0518113014a0044011801b1d6e011c00180a3000e004408980a500360272008c91f05a6031c07281390119001e2388003014602944a5800301463444052801d004a004400380030146029404d819d00c605740c38501133e101a003c0250006028c00e8d11014a001c008c0d51e1e04bc0448171213e004484b40078006028c052806316422f542c4801700a20124003840706da10040208087090642aa031c003014603f200cc2d30071001e00180a3014a2f544cf9135080d000e85d888b015201c427c90ad000602ec06d80788007222c05484f9215a13ec001809700c6186c038851901a613a484280791c96391c3e180191ef6) (q (ReplayFast.packedGroup 2 0x180c002808d04fe174c00480b700c2019c2ab8ce100fe1e740588c07000d002600585d304fe0234301800303a2000400480910aa633843ce807f011a008c28c80b10c1a01d4007806501f1002613f808d0c06008c03380730ac201b400482cb0162055405680750a96338403f800f005e00fc00a40098ba6) (ReplayFast.packedGroup 0 0x16000401a8fb70f422e8c15e40019746000c00080230016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30554 : (runProg 6 (evenMask 217) (s30554,get4 s30554 0) p30554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h44 h46 h55 h56 h64 h77 h80 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s30554 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R (R Z7253 u28 28) u44 44),(R u1 Z4 1)⟩,⟨Z1044,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z5662 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3124,Z6422,Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4430 u106 106),Z7667,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5166 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2420,(R (R Z5770 u106 106) u117 117),Z2420,Z2420⟩,⟨Z3425,(R Z6650 u55 55),Z3425,Z3425⟩⟩,⟨⟨Z456,Z4666,Z456,Z456⟩,⟨Z1659,(R Z5288 u117 117),Z1659,Z1659⟩,⟨Z2649,Z5976,Z2649,Z2649⟩,⟨Z3641,(R Z6814 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4899 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u40 Z1830 40),(R (R Z5402 u90 90) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z2938 57),Z6164,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3860,Z7003,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7409 u80 80),(R u65 Z27 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6484,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4486,(R (R Z7740 u28 28) u55 55),(R u7 Z306 7)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5796 u107 107),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3488,Z6714,Z3488,Z3488⟩⟩,⟨⟨Z515,(R (R Z4751 u20 20) u84 84),Z515,Z515⟩,⟨Z1713,(R Z5340 u90 90),Z1713,Z1713⟩,⟨(R u56 Z2672 56),Z6004,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3712,Z6856,Z3712,Z3712⟩⟩,⟨⟨Z771,(R Z4939 u90 90),Z771,Z771⟩,⟨(R Z1867 u104 104),(R Z5543 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2954 121),Z6224,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3882,(R Z7049 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4227,(R Z7472 u80 80),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2286,(R Z5723 u107 107),Z2286,Z2286⟩,⟨Z3323,(R Z6538 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z334,(R (R Z4555 u106 106) u107 107),Z7769,Z334⟩,⟨Z1484,Z5235,Z1484,Z1484⟩,⟨(R u121 Z2548 121),(R Z5827 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,(R Z6744 u44 44),Z3530,Z3530⟩⟩,⟨⟨Z581,Z4779,Z581,Z581⟩,⟨Z1754,(R (R Z5362 u90 90) u127 127),Z1754,Z1754⟩,⟨(R Z2740 u55 55),Z6032,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3759,Z6888,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R Z5019 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5600,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6334 u44 44) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4002,(R Z7129 u28 28),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4294 u90 90),(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u77 Z2334 77),(R Z5748 u117 117),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4607 u107 107) u117 117),(R Z7832 u55 55),(R u1 Z389 1)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5267 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2608,(R (R Z5871 u117 117) u127 127),Z2608,Z2608⟩,⟨Z3589,(R Z6785 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u77 Z635 77),(R Z4862 u106 106),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1790,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R Z6110 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z6916 u55 55),Z3806,Z3806⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5061 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),Z5625,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6380,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨(R Z4058 u90 90),(R Z7195 u80 80),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4123 u20 20) u84 84),(R Z7261 u44 44),(R u1 Z12 1)⟩,⟨Z1060,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1060,Z1060⟩,⟨(R u40 Z2041 40),(R Z5667 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6434 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z269,Z4439,(R (R Z7696 u28 28) u55 55),Z269⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5777 u106 106),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3437,Z6664,Z3437,Z3437⟩⟩,⟨⟨Z462,(R Z4679 u117 117),Z462,Z462⟩,⟨(R u1 Z1675 1),Z5296,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,Z5986,Z2657,Z2657⟩,⟨Z3647,Z6831,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4908 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1846,(R (R Z5413 u90 90) u117 117),Z1846,Z1846⟩,⟨(R u57 Z2942 57),Z6178,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3864,Z7016,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4162 u20 20) u84 84),(R Z7427 u80 80),(R (R u65 Z34 65) u69 69)⟩,⟨Z1105,(R (R Z5116 u20 20) u84 84),Z1105,Z1105⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5707 u127 127),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6495 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4494,(R Z7746 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5194 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2509 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6723,Z3498,Z3498⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4756 u20 20) u84 84),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1723,(R Z5345 u90 90),Z1723,Z1723⟩,⟨(R u56 Z2683 56),Z6008,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3718,(R Z6862 u55 55),Z3718,Z3718⟩⟩,⟨⟨Z780,(R Z4946 u90 90),Z780,Z780⟩,⟨Z1879,(R (R Z5555 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2958 121),(R Z6294 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3886,(R (R Z7078 u44 44) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4259 u90 90),(R Z7512 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z5728 u117 117),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3328,(R (R Z6554 u28 28) u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4567 u106 106),(R (R Z7793 u44 44) u55 55),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1495 u94 94),Z5245,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2566,(R Z5837 u127 127),Z2566,Z2566⟩,⟨Z3546,Z6750,Z3546,Z3546⟩⟩,⟨⟨Z588,(R (R Z4798 u90 90) u127 127),Z588,Z588⟩,⟨Z1761,(R Z5366 u90 90),Z1761,Z1761⟩,⟨Z2772,Z6058,Z2772,Z2772⟩,⟨Z3775,Z6892,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),Z5029,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1928 40),(R Z5607 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3020 57),(R Z6342 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4011 u106 106),(R Z7135 u28 28),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4311 u90 90) u127 127),(R Z7594 u28 28),(R Z162 u20 20)⟩,⟨(R u56 Z1191 56),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2377 126),(R (R Z5754 u106 106) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),Z4622,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5272 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z5939 u44 44),Z2613,Z2613⟩,⟨Z3595,(R Z6790 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z4868 u107 107),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R Z1813 u107 107),(R (R Z5385 u90 90) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6120,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3826,Z6965,Z3826,Z3826⟩⟩,⟨⟨Z917,(R (R Z5065 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1976 u104 104),Z5630,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3102,Z6394,Z3102,Z3102⟩,⟨Z4075,Z7208,Z4075,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4137 u20 20) u84 84),Z7272,(R u1 Z17 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5102 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5675 u107 107),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6442,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z290,(R Z4455 u117 117),(R Z7714 u44 44),Z290⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5176 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2454,(R (R Z5784 u106 106) u117 117),Z2454,Z2454⟩,⟨Z3455,(R Z6690 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4719 u117 117) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u65 Z1694 65),(R Z5302 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R Z5992 u28 28),Z2662,Z2662⟩,⟨Z3663,(R Z6840 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z4913 u20 20) u84 84),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1853,(R Z5511 u106 106),Z1853,Z1853⟩,⟨(R u57 Z2946 57),(R Z6194 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3874,Z7024,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7446 u28 28) u80 80),(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5120 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2204,(R Z5712 u106 106),Z2204,Z2204⟩,⟨(R u126 Z3302 126),Z6510,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4519 u107 107),(R Z7752 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5200 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u57 Z2518 57),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6734,Z3505,Z3505⟩⟩,⟨⟨Z551,(R (R Z4760 u20 20) u84 84),Z551,Z551⟩,⟨Z1732,(R (R Z5351 u90 90) u127 127),Z1732,Z1732⟩,⟨Z2706,Z6020,Z2706,Z2706⟩,⟨Z3735,Z6871,Z3735,Z3735⟩⟩,⟨⟨Z784,Z4973,Z784,Z784⟩,⟨Z1893,(R Z5576 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z6308 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3947,(R Z7091 u44 44),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u90 90),(R (R Z7527 u28 28) u44 44),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z5736,Z2295,Z2295⟩,⟨Z3341,(R (R Z6568 u28 28) u55 55),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4586 u106 106) u127 127),(R Z7802 u55 55),(R u7 Z342 7)⟩,⟨(R u27 Z1558 27),Z5250,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,(R Z5843 u117 117),Z2585,Z2585⟩,⟨Z3564,Z6756,Z3564,Z3564⟩⟩,⟨⟨(R Z595 u80 80),(R Z4840 u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1765,(R (R Z5372 u90 90) u127 127),Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z6075,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,(R Z6897 u44 44),Z3782,Z3782⟩⟩,⟨⟨Z864,(R Z5043 u117 117),Z864,Z864⟩,⟨(R Z1949 u46 46),(R Z5612 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3030 57),Z6358,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4022,Z7150,Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z185,(R Z4383 u106 106),Z7605,Z185⟩,⟨Z1222,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨(R u126 Z2390 126),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6622,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R Z4646 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1639,(R Z5277 u107 107),Z1639,Z1639⟩,⟨(R Z2634 u55 55),Z5960,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3615,Z6804,Z3615,Z3615⟩⟩,⟨⟨Z663,(R (R Z4875 u107 107) u127 127),Z663,Z663⟩,⟨(R Z1817 u107 107),(R Z5390 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6132 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨Z3833,Z6979,Z3833,Z3833⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5639 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3115,Z6404,Z3115,Z3115⟩,⟨(R Z4086 u107 107),Z7220,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4143 u20 20) u84 84),(R Z7287 u44 44),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5107 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z5685,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),Z6452,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4471,(R Z7734 u28 28),(R Z294 u69 69)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5181 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2486,(R Z5790 u107 107),Z2486,Z2486⟩,⟨Z3470,(R Z6708 u55 55),Z3470,Z3470⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4743,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u65 Z1701 65),(R Z5312 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z6000,Z2666,Z2666⟩,⟨Z3696,(R Z6846 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨(R u121 Z2950 121),Z6208,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3878,(R Z7035 u55 55),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7454 u80 80),(R u1 Z42 1)⟩,⟨Z1121,(R (R Z5125 u20 20) u84 84),Z1121,Z1121⟩,⟨(R Z2210 u44 44),(R Z5717 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R Z6530 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),(R Z4537 u117 117),(R (R Z7764 u28 28) u44 44),(R u71 Z330 71)⟩,⟨(R Z1469 u30 30),(R Z5206 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),Z5821,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z6739,Z3521,Z3521⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4764 u20 20) u84 84) u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1741,(R Z5355 u90 90),Z1741,Z1741⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6028 u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3741,(R Z6883 u55 55),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z823 1),(R Z5002 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z5589 u107 107),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6318 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7103 u44 44),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4279 u90 90) u107 107),(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z5742 u127 127),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3355,Z6580,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R Z4594 u107 107),(R Z7827 u44 44),(R u71 Z363 71)⟩,⟨(R u27 Z1572 27),Z5261,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2598,Z5855,Z2598,Z2598⟩,⟨Z3570,(R Z6779 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u77 Z628 77),(R Z4849 u106 106),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1779,(R (R Z5376 u90 90) u106 106),Z1779,Z1779⟩,⟨(R u62 Z2789 62),(R Z6098 u55 55),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3789,Z6905,Z3789,Z3789⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5053 u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1960,(R Z5617 u107 107),Z1960,Z1960⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6372,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,⟨Z4043,Z7156,Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4399,(R Z7627 u44 44),(R Z191 u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2404,(R (R Z5764 u106 106) u117 117),Z2404,Z2404⟩,⟨Z3417,(R Z6638 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z446,Z4651,Z446,Z446⟩,⟨(R Z1654 u94 94),(R (R Z5284 u107 107) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2645,Z5964,Z2645,Z2645⟩,⟨Z3620,Z6809,Z3620,Z3620⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4881,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1822,(R Z5395 u90 90),Z1822,Z1822⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6148,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨Z3840,(R Z6994 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2016 71),(R Z5652 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,(R Z6411 u28 28),Z3119,Z3119⟩,⟨Z4094,(R Z7244 u44 44),Z4094,Z4094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4119 u127 127),(R Z7255 u28 28),(R u1 Z5 1)⟩,⟨Z1046,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R Z5663 u106 106) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6424,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z247,(R Z4431 u106 106),(R (R Z7684 u44 44) u55 55),Z247⟩,⟨(R u57 Z1244 57),(R (R Z5167 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2423,(R Z5772 u106 106),Z2423,Z2423⟩,⟨Z3427,(R Z6652 u55 55),Z3427,Z3427⟩⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨(R u1 Z1663 1),Z5290,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z5978,Z2651,Z2651⟩,⟨Z3642,Z6815,Z3642,Z3642⟩⟩,⟨⟨Z705,(R Z4903 u127 127),Z705,Z705⟩,⟨(R u40 Z1831 40),(R (R Z5404 u90 90) u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2939 57),(R Z6166 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3861,(R Z7008 u55 55),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7413 u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),(R (R Z5113 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5701 u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),Z6486,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4487,(R Z7741 u28 28),(R u7 Z309 7)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z5798 u107 107) u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3489,(R Z6716 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1714,(R Z5341 u90 90),Z1714,Z1714⟩,⟨(R u56 Z2677 56),Z6005,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3713,Z6857,Z3713,Z3713⟩⟩,⟨⟨Z774,(R (R Z4942 u90 90) u106 106),Z774,Z774⟩,⟨(R Z1869 u104 104),(R Z5545 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2955 121),Z6226,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3883,Z7051,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R (R Z7483 u44 44) u80 80),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),(R (R Z5130 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2287,(R (R Z5724 u107 107) u127 127),Z2287,Z2287⟩,⟨Z3325,(R Z6542 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R Z4558 u106 106),Z7776,(R u7 Z335 7)⟩,⟨(R u77 Z1485 77),(R Z5237 u106 106),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2556 u117 117),(R Z5828 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3531,Z6746,Z3531,Z3531⟩⟩,⟨⟨Z582,(R Z4793 u90 90),Z582,Z582⟩,⟨Z1757,(R (R Z5363 u90 90) u106 106),Z1757,Z1757⟩,⟨(R Z2741 u55 55),Z6046,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3760,Z6889,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5020 u106 106) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5601,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6336 u44 44) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4006,(R Z7130 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4305 u90 90),(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u77 Z2336 77),(R (R Z5749 u117 117) u127 127),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3375,Z6593,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),(R Z4614 u107 107),(R (R Z7839 u44 44) u55 55),(R u1 Z396 1)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5268 u106 106) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2610,Z5874,Z2610,Z2610⟩,⟨Z3591,(R Z6786 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4864 u106 106) u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1791,(R (R Z5382 u90 90) u107 107),Z1791,Z1791⟩,⟨(R u126 Z2818 126),(R Z6112 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3808,(R Z6939 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5062 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),Z5626,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6386 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4059 u90 90),(R (R Z7198 u44 44) u80 80),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7265,(R u1 Z13 1)⟩,⟨(R Z1070 u69 69),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5668 u106 106) u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6436 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z270,Z4442,Z7698,Z270⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5172 u20 20) u84 84),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2451 u127 127),(R (R Z5778 u106 106) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3439,Z6666,Z3439,Z3439⟩⟩,⟨⟨Z464,(R Z4691 u127 127),Z464,Z464⟩,⟨Z1680,(R Z5297 u127 127),Z1680,Z1680⟩,⟨Z2658,Z5988,Z2658,Z2658⟩,⟨Z3649,Z6832,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4909 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1847,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1847,Z1847⟩,⟨(R u57 Z2943 57),Z6184,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3866,(R Z7018 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4166 u20 20) u84 84),(R Z7437 u80 80),Z35⟩,⟨Z1106,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1106,Z1106⟩,⟨(R Z2161 u46 46),(R (R Z5708 u106 106) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6500,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4510 u127 127),(R (R Z7747 u28 28) u55 55),(R u71 Z319 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5196 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2512 57),(R (R Z5806 u107 107) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6724,Z3500,Z3500⟩⟩,⟨⟨Z546,(R (R Z4757 u20 20) u84 84),Z546,Z546⟩,⟨Z1724,(R Z5346 u90 90),Z1724,Z1724⟩,⟨Z2694,(R Z6014 u44 44),Z2694,Z2694⟩,⟨Z3719,(R Z6865 u44 44),Z3719,Z3719⟩⟩,⟨⟨Z781,(R Z4950 u90 90),Z781,Z781⟩,⟨Z1883,(R (R Z5558 u107 107) u127 127),Z1883,Z1883⟩,⟨(R u121 Z2959 121),(R Z6296 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3895,(R Z7080 u80 80),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),(R Z7518 u44 44),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2291 u106 106) u107 107),Z5730,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3333,(R (R Z6555 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),(R Z4570 u106 106),(R Z7799 u44 44),(R u7 Z339 7)⟩,⟨Z1553,(R Z5246 u127 127),Z1553,Z1553⟩,⟨Z2576,(R Z5839 u117 117),Z2576,Z2576⟩,⟨Z3547,Z6751,Z3547,Z3547⟩⟩,⟨⟨Z592,(R Z4828 u106 106),Z592,Z592⟩,⟨(R Z1762 u106 106),(R Z5367 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6068,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3776,Z6893,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R Z5032 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z5608 u106 106) u107 107),Z1931,Z1931⟩,⟨(R u57 Z3021 57),(R (R Z6348 u55 55) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4014 u107 107),(R (R Z7136 u28 28) u55 55),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨Z163,Z4371,(R Z7595 u28 28),Z163⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2382 126),(R (R Z5756 u106 106) u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R Z6614 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),Z4623,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5273 u106 106) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2617,Z5954,Z2617,Z2617⟩,⟨Z3596,(R Z6791 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z4869 u107 107),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1814,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1814,Z1814⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6124,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3827,Z6973,Z3827,Z3827⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z5066 u20 20) u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1977,(R Z5631 u127 127),Z1977,Z1977⟩,⟨Z3105,(R Z6398 u55 55),Z3105,Z3105⟩,⟨Z4079,(R Z7211 u44 44),Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4138 u20 20) u84 84),(R Z7274 u44 44),(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5103 u20 20) u84 84),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u40 Z2052 40),(R (R Z5676 u107 107) u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3195 126),(R Z6446 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z291,Z4462,(R Z7727 u44 44),Z291⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u40 Z2463 40),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3456,(R Z6694 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4730 u127 127),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R Z5303 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z5994,Z2663,Z2663⟩,⟨Z3677,(R Z6841 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z4914 u20 20) u84 84),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1854,(R Z5512 u107 107),Z1854,Z1854⟩,⟨(R u57 Z2947 57),(R Z6196 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3875,(R Z7026 u55 55),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4182 u20 20) u84 84),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5121 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2207,(R (R Z5713 u106 106) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3303 126),(R Z6518 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4523,(R (R Z7753 u28 28) u55 55),(R u71 Z327 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5201 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2521 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z6735,Z3506,Z3506⟩⟩,⟨⟨Z557,(R (R Z4761 u20 20) u84 84),Z557,Z557⟩,⟨Z1734,(R Z5352 u90 90),Z1734,Z1734⟩,⟨(R (R Z2714 u84 84) u120 120),Z6022,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3737,(R Z6878 u44 44),Z3737,Z3737⟩⟩,⟨⟨Z811,(R Z4978 u127 127),Z811,Z811⟩,⟨Z1894,(R (R Z5583 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3967,Z7093,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4274 u90 90) u106 106),Z7544,(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2306,(R Z5737 u127 127),Z2306,Z2306⟩,⟨Z3351,Z6570,Z3351,Z3351⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4587 u106 106) u127 127),(R Z7813 u44 44),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u27 Z1560 27),(R Z5254 u117 117),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2586,(R Z5846 u127 127),Z2586,Z2586⟩,⟨Z3566,Z6757,Z3566,Z3566⟩⟩,⟨⟨Z596,Z4843,Z596,Z596⟩,⟨Z1767,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1767,Z1767⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6080,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3783,Z6898,Z3783,Z3783⟩⟩,⟨⟨Z873,(R Z5046 u127 127),Z873,Z873⟩,⟨Z1955,(R (R Z5613 u106 106) u117 117),Z1955,Z1955⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6362 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,⟨Z4023,Z7152,Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4386 u107 107),Z7612,(R Z188 u84 84)⟩,⟨(R Z1229 u84 84),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2394 126),(R Z5761 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z6624,Z3390,Z3390⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4647 u127 127),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1641,(R Z5280 u107 107),Z1641,Z1641⟩,⟨(R Z2635 u55 55),Z5961,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3616,Z6806,Z3616,Z3616⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),Z4876,(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨Z1818,(R Z5391 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2891 56),Z6136,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3835,(R Z6981 u55 55),Z3835,Z3835⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5071 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5642 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,Z6406,Z3116,Z3116⟩,⟨(R Z4087 u107 107),(R Z7223 u44 44),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4145 u20 20) u84 84),(R Z7288 u44 44),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z5108 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z6460,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4475 u106 106),(R (R Z7737 u28 28) u44 44),(R Z295 u69 69)⟩,⟨(R u27 Z1355 27),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2501 u104 104),(R (R Z5792 u107 107) u117 117),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3471,(R Z6709 u55 55),Z3471,Z3471⟩⟩,⟨⟨Z493,Z4745,Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5327 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2667 56),Z6001,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3707,(R (R Z6847 u28 28) u55 55),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4919 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1864,Z5521,Z1864,Z1864⟩,⟨(R u121 Z2951 121),Z6212,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3879,(R Z7043 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4199,(R Z7461 u80 80),(R u1 Z43 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2212 u44 44),(R Z5718 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,(R Z6532 u55 55),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R Z4539 u117 117),(R (R (R Z7765 u28 28) u44 44) u55 55),(R u71 Z331 71)⟩,⟨(R (R Z1470 u13 13) u30 30),Z5222,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u121 Z2541 121),(R Z5822 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z6740,Z3524,Z3524⟩⟩,⟨⟨Z575,(R (R Z4766 u20 20) u84 84),Z575,Z575⟩,⟨Z1744,(R Z5356 u90 90),Z1744,Z1744⟩,⟨(R (R Z2718 u84 84) u120 120),Z6029,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3756,Z6884,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),(R Z5008 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1919 u69 69),(R Z5594 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6322 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3983,Z7115,Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z5743 u117 117),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3357,(R Z6586 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z366 71),(R Z4595 u107 107),(R Z7828 u44 44),(R u71 Z366 71)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5262,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2599,(R Z5858 u117 117),Z2599,Z2599⟩,⟨Z3572,(R Z6780 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u77 Z629 77),Z4851,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1787,(R (R Z5377 u90 90) u106 106),Z1787,Z1787⟩,⟨(R u62 Z2790 62),(R Z6100 u55 55),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z6910,Z3801,Z3801⟩⟩,⟨⟨Z897,(R (R (R Z5057 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨Z1968,(R (R Z5621 u107 107) u117 117),Z1968,Z1968⟩,⟨(R u121 Z3046 121),Z6374,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4049 u20 20) u84 84),(R Z7167 u44 44),(R (R Z4049 u20 20) u84 84),(R (R Z4049 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4407 u117 117),Z7636,(R Z192 u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2407,(R Z5766 u106 106),Z2407,Z2407⟩,⟨Z3420,Z6642,Z3420,Z3420⟩⟩,⟨⟨Z450,Z4654,Z450,Z450⟩,⟨(R (R Z1655 u80 80) u94 94),Z5285,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2646,(R Z5970 u80 80),Z2646,Z2646⟩,⟨Z3627,Z6810,Z3627,Z3627⟩⟩,⟨⟨(R u77 Z683 77),(R Z4882 u127 127),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u40 Z1824 40),(R (R Z5396 u90 90) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2933 57),(R Z6154 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3854,(R (R Z6997 u28 28) u44 44),Z3854,Z3854⟩⟩,⟨⟨Z1023,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5655,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3120,(R Z6412 u28 28),Z3120,Z3120⟩,⟨Z4095,(R Z7248 u28 28),Z4095,Z4095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4121 u20 20) u84 84),(R (R Z7256 u28 28) u55 55),(R u1 Z6 1)⟩,⟨Z1049,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1049,Z1049⟩,⟨(R Z2024 u104 104),(R Z5664 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6426,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z267,(R Z4434 u107 107),(R (R Z7693 u28 28) u44 44),Z267⟩,⟨(R u57 Z1245 57),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5773 u106 106) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3430,(R Z6660 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z460,(R Z4670 u127 127),Z460,Z460⟩,⟨(R u1 Z1666 1),(R Z5291 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z5980,Z2652,Z2652⟩,⟨Z3644,Z6816,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4904 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1834,(R (R Z5407 u90 90) u127 127),Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R Z6168 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3862,Z7009,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7416 u80 80),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2145,(R Z5703 u117 117),Z2145,Z2145⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6492 u55 55),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4490,(R (R Z7744 u28 28) u44 44),(R u7 Z314 7)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5800 u107 107),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3491,Z6718,Z3491,Z3491⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4754 u20 20) u84 84),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1718,(R (R Z5342 u90 90) u106 106),Z1718,Z1718⟩,⟨(R u56 Z2678 56),Z6006,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3715,(R Z6859 u44 44),Z3715,Z3715⟩⟩,⟨⟨Z777,(R Z4944 u90 90),Z777,Z777⟩,⟨(R Z1870 u104 104),(R Z5551 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2956 121),Z6228,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3884,(R (R Z7072 u28 28) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4250 u127 127),(R (R Z7484 u44 44) u80 80),(R u65 Z64 65)⟩,⟨Z1129,(R (R Z5131 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2288,Z5725,Z2288,Z2288⟩,⟨Z3326,(R Z6548 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R Z4559 u106 106),(R Z7791 u44 44),(R u7 Z336 7)⟩,⟨(R u77 Z1487 77),Z5239,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2560,(R Z5833 u117 117),Z2560,Z2560⟩,⟨Z3534,(R Z6747 u55 55),Z3534,Z3534⟩⟩,⟨⟨Z586,(R (R Z4795 u90 90) u117 117),Z586,Z586⟩,⟨(R Z1759 u106 106),(R (R Z5364 u90 90) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2743 u55 55),Z6052,(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3762,Z6890,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R Z5023 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨Z3018,(R Z6338 u80 80),Z3018,Z3018⟩,⟨Z4007,(R (R Z7133 u28 28) u44 44),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4306 u90 90),(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u77 Z2339 77),(R Z5752 u127 127),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3376,(R Z6598 u55 55),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4618 u107 107) u127 127),(R Z7849 u44 44),(R u65 Z415 65)⟩,⟨Z1606,(R Z5269 u106 106),Z1606,Z1606⟩,⟨Z2611,Z5899,Z2611,Z2611⟩,⟨Z3593,(R Z6787 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4866 u106 106),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1794,(R (R Z5383 u90 90) u107 107),Z1794,Z1794⟩,⟨(R (R Z2821 u117 117) u120 120),Z6114,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3809,(R Z6961 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u104 104),Z5627,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6390,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨Z4067,(R Z7199 u80 80),Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7268 u44 44),(R u1 Z14 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5670 u106 106),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6438,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z287,Z4443,Z7699,Z287⟩,⟨(R u121 Z1279 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5779 u106 106) u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3451,(R Z6670 u55 55),Z3451,Z3451⟩⟩,⟨⟨Z467,(R Z4714 u117 117),Z467,Z467⟩,⟨(R u65 Z1689 65),(R Z5299 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z5990 u28 28),Z2660,Z2660⟩,⟨Z3651,Z6833,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1848,(R (R Z5417 u90 90) u127 127),Z1848,Z1848⟩,⟨(R u57 Z2944 57),Z6188,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3868,Z7020,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4170 u20 20) u84 84),(R (R Z7444 u28 28) u80 80),(R u1 Z36 1)⟩,⟨Z1108,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5709 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3234 u64 64),Z6502,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4511 u127 127),(R (R Z7750 u28 28) u44 44),(R u71 Z320 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5197 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u57 Z2515 57),(R (R Z5810 u107 107) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,Z6728,Z3501,Z3501⟩⟩,⟨⟨Z547,(R (R (R Z4758 u20 20) u84 84) u106 106),Z547,Z547⟩,⟨Z1726,(R (R Z5348 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2695,(R Z6016 u44 44),Z2695,Z2695⟩,⟨Z3722,Z6866,Z3722,Z3722⟩⟩,⟨⟨Z782,(R (R Z4951 u90 90) u127 127),Z782,Z782⟩,⟨Z1885,(R Z5565 u127 127),Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R Z6304 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7085 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4266 u90 90),(R Z7523 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2292 u106 106) u107 107),(R Z5731 u127 127),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3335,(R Z6558 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4575 u106 106) u117 117),Z7800,(R u7 Z340 7)⟩,⟨(R u27 Z1554 27),Z5247,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,Z5841,Z2581,Z2581⟩,⟨Z3550,Z6753,Z3550,Z3550⟩⟩,⟨⟨(R Z593 u80 80),Z4838,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1763 u106 106),(R (R Z5369 u90 90) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2777 62),Z6073,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z6894,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),(R Z5038 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1936 40),(R Z5609 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6350,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,⟨(R Z4015 u107 107),Z7138,(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4375,(R (R Z7596 u28 28) u55 55),(R Z164 u20 20)⟩,⟨(R Z1203 u20 20),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2384 126),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z6618,Z3385,Z3385⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4627,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5275 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z5956,Z2623,Z2623⟩,⟨Z3613,(R (R Z6792 u55 55) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z4872 u107 107) u117 117),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1815 u107 107),(R (R Z5388 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6126,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3829,Z6975,Z3829,Z3829⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5067 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5634 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3107,(R Z6400 u55 55),Z3107,Z3107⟩,⟨(R Z4082 u106 106),Z7213,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4139 u20 20) u84 84),Z7276,(R u65 Z19 65)⟩,⟨Z1076,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R Z5679 u107 107) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6448 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z292,(R Z4466 u127 127),(R (R Z7729 u44 44) u55 55),Z292⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5178 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5788 u106 106) u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3458,(R (R Z6698 u44 44) u55 55),Z3458,Z3458⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4733 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1698 65),(R Z5308 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z5996,Z2664,Z2664⟩,⟨Z3689,(R (R Z6844 u28 28) u44 44),Z3689,Z3689⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z4915 u20 20) u84 84),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1858,Z5513,Z1858,Z1858⟩,⟨(R u57 Z2948 57),Z6200,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3876,(R Z7031 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4183 u20 20) u84 84),(R (R Z7451 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z5122 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2208,(R Z5715 u106 106),Z2208,Z2208⟩,⟨(R u126 Z3306 126),(R Z6520 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4527,(R Z7757 u28 28),(R u71 Z328 71)⟩,⟨Z1447,(R Z5202 u90 90),Z1447,Z1447⟩,⟨(R u57 Z2524 57),Z5817,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3517,Z6737,Z3517,Z3517⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4762 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1735,(R (R Z5353 u90 90) u106 106),Z1735,Z1735⟩,⟨(R (R Z2715 u84 84) u120 120),Z6024,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3738,(R Z6879 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R Z4981 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,(R Z5586 u127 127),Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3974,(R Z7097 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4275 u90 90) u106 106),(R Z7561 u44 44),Z88⟩,⟨(R u71 Z1161 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2316 u46 46),(R Z5739 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,Z6574,Z3352,Z3352⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4590 u107 107),(R Z7817 u55 55),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u27 Z1566 27),(R Z5257 u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,(R (R Z5849 u117 117) u127 127),Z2587,Z2587⟩,⟨Z3568,(R Z6760 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R Z597 u80 80),(R Z4845 u117 117),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1770,(R (R Z5374 u90 90) u106 106),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6086 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3786,Z6899,Z3786,Z3786⟩⟩,⟨⟨Z882,(R Z5047 u117 117),Z882,Z882⟩,⟨Z1956,(R Z5615 u106 106),Z1956,Z1956⟩,⟨(R u57 Z3032 57),Z6368,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4030,(R Z7154 u44 44),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z189,(R Z4387 u107 107),(R Z7614 u44 44),Z189⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2401,(R Z5762 u106 106),Z2401,Z2401⟩,⟨Z3413,(R Z6626 u55 55),Z3413,Z3413⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4649,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1650,(R (R Z5281 u107 107) u117 117),Z1650,Z1650⟩,⟨Z2642,Z5962,Z2642,Z2642⟩,⟨Z3618,Z6807,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),Z4877,(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R u40 Z1819 40),(R Z5392 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6142,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨Z3837,Z6985,Z3837,Z3837⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),(R Z5648 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,Z6408,Z3117,Z3117⟩,⟨Z4091,(R Z7234 u44 44),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4146 u20 20) u84 84),(R (R Z7289 u44 44) u55 55),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5109 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z5693,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3202 126),Z6468,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4478 u107 107),(R Z7738 u28 28),(R Z296 u69 69)⟩,⟨(R u27 Z1358 27),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5794 u107 107),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3472,(R Z6710 u55 55),Z3472,Z3472⟩⟩,⟨⟨(R u27 Z503 27),Z4749,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u65 Z1704 65),(R Z5332 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6002,Z2668,Z2668⟩,⟨Z3708,Z6848,Z3708,Z3708⟩⟩,⟨⟨Z761,(R (R (R Z4920 u20 20) u84 84) u127 127),Z761,Z761⟩,⟨(R Z1865 u104 104),(R Z5531 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6218 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3880,Z7045,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R Z7466 u80 80),(R u1 Z44 1)⟩,⟨(R Z1124 u94 94),(R (R Z5127 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2213 u44 44),(R Z5719 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3319,(R Z6534 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R Z4551 u127 127),(R Z7766 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z5231 u117 117),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u121 Z2542 121),(R Z5824 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,Z6741,Z3527,Z3527⟩⟩,⟨⟨Z576,(R (R (R Z4767 u20 20) u84 84) u127 127),Z576,Z576⟩,⟨Z1750,(R (R Z5359 u90 90) u117 117),Z1750,Z1750⟩,⟨Z2729,Z6030,Z2729,Z2729⟩,⟨Z3757,(R Z6886 u80 80),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),(R Z5013 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5597 u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6324 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z3986 u90 90),Z7121,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4286 u90 90),Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u77 Z2330 77),Z5745,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3359,(R Z6588 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4599 u107 107),(R (R Z7829 u44 44) u55 55),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5264 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2602,(R (R Z5859 u117 117) u127 127),Z2602,Z2602⟩,⟨Z3574,(R Z6782 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u77 Z631 77),(R Z4858 u127 127),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1788,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2792 62),Z6102,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3803,Z6911,Z3803,Z3803⟩⟩,⟨⟨Z909,(R (R Z5059 u20 20) u84 84),Z909,Z909⟩,⟨Z1969,(R Z5623 u107 107),Z1969,Z1969⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6376,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z7168 u44 44),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4419 u127 127),Z7654,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1235,Z1235⟩,⟨Z2413,(R (R Z5767 u106 106) u127 127),Z2413,Z2413⟩,⟨Z3422,Z6644,Z3422,Z3422⟩⟩,⟨⟨Z452,(R Z4658 u117 117),Z452,Z452⟩,⟨(R (R Z1656 u80 80) u94 94),Z5286,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2647,(R Z5972 u80 80),Z2647,Z2647⟩,⟨Z3633,Z6811,Z3633,Z3633⟩⟩,⟨⟨(R u77 Z687 77),Z4887,(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R u40 Z1825 40),(R (R Z5399 u90 90) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2935 57),(R Z6156 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3858,(R Z6999 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z1032,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5656,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3121,Z6416,Z3121,Z3121⟩,⟨Z4099,(R Z7249 u28 28),Z4099,Z4099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4122 u20 20) u84 84),Z7258,(R u1 Z7 1)⟩,⟨Z1054,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1054,Z1054⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5665 u106 106),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6428,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z268,(R Z4435 u107 107),(R Z7695 u28 28),Z268⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5170 u20 20) u84 84),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2449 u107 107),(R (R Z5775 u106 106) u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3433,Z6662,Z3433,Z3433⟩⟩,⟨⟨Z461,(R Z4671 u127 127),Z461,Z461⟩,⟨(R u1 Z1672 1),(R Z5294 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z5984,Z2656,Z2656⟩,⟨Z3645,Z6821,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 Z1837 40),(R (R Z5411 u90 90) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z2941 57),(R Z6176 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3863,Z7014,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4161 u20 20) u84 84),(R (R Z7419 u44 44) u80 80),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5115 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5704 u117 117) u127 127),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3230,(R Z6494 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z315 7),Z4491,(R Z7745 u28 28),(R u7 Z315 7)⟩,⟨Z1439,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1439,Z1439⟩,⟨Z2507,(R (R Z5801 u107 107) u127 127),Z2507,Z2507⟩,⟨Z3495,Z6720,Z3495,Z3495⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4755 u20 20) u84 84),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1720,(R Z5344 u90 90),Z1720,Z1720⟩,⟨Z2680,Z6007,Z2680,Z2680⟩,⟨Z3716,Z6861,Z3716,Z3716⟩⟩,⟨⟨Z779,(R Z4945 u90 90),Z779,Z779⟩,⟨Z1871,(R Z5553 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6232 u55 55),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3885,(R Z7075 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4251 u127 127),Z7494,(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5727,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3327,(R (R Z6553 u28 28) u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z337 7),(R Z4562 u106 106),(R Z7792 u44 44),(R u7 Z337 7)⟩,⟨(R u77 Z1490 77),(R Z5243 u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2563,(R (R Z5834 u117 117) u127 127),Z2563,Z2563⟩,⟨Z3545,(R Z6749 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z587,(R Z4797 u90 90),Z587,Z587⟩,⟨(R Z1760 u106 106),(R Z5365 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2744,Z6056,Z2744,Z2744⟩,⟨Z3763,(R Z6891 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5025 u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1925 40),(R Z5604 u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3019 57),(R Z6340 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4010 u106 106),(R Z7134 u28 28),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨Z141,(R Z4307 u90 90),(R (R Z7593 u28 28) u44 44),Z141⟩,⟨Z1182,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1182,Z1182⟩,⟨Z2342,(R (R Z5753 u106 106) u107 107),Z2342,Z2342⟩,⟨Z3380,(R Z6600 u55 55),Z3380,Z3380⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4619 u107 107) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1614,(R Z5270 u106 106),Z1614,Z1614⟩,⟨Z2612,Z5911,Z2612,Z2612⟩,⟨Z3594,(R (R Z6789 u44 44) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z4867 u106 106) u127 127),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1797,(R (R Z5384 u90 90) u107 107),Z1797,Z1797⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6118,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3823,Z6964,Z3823,Z3823⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1975,(R Z5628 u117 117),Z1975,Z1975⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6392,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨Z4071,(R Z7200 u80 80),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4135 u20 20) u84 84),Z7270,(R u1 Z16 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5671 u106 106) u127 127),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 Z3181 62),Z6440,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z288,Z4447,Z7710,Z288⟩,⟨(R u121 Z1280 121),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5782 u106 106) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3454,(R Z6672 u55 55),Z3454,Z3454⟩⟩,⟨⟨Z477,(R (R Z4718 u117 117) u127 127),Z477,Z477⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z5991 u28 28),Z2661,Z2661⟩,⟨Z3661,(R Z6839 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1852,Z5509,Z1852,Z1852⟩,⟨(R u57 Z2945 57),Z6190,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3873,(R Z7021 u55 55),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4171 u20 20) u84 84),(R (R Z7445 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z1109,(R (R Z5119 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2200,(R Z5710 u106 106),Z2200,Z2200⟩,⟨(R (R Z3235 u55 55) u64 64),Z6506,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4515 u106 106),(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5198 u90 90) u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2516 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3503,Z6731,Z3503,Z3503⟩⟩,⟨⟨Z548,(R (R (R Z4759 u20 20) u84 84) u107 107),Z548,Z548⟩,⟨Z1729,(R Z5350 u90 90),Z1729,Z1729⟩,⟨Z2700,Z6018,Z2700,Z2700⟩,⟨Z3733,Z6867,Z3733,Z3733⟩⟩,⟨⟨Z783,Z4966,Z783,Z783⟩,⟨Z1888,(R Z5573 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6306 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3939 u107 107),Z7088,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4267 u90 90),(R Z7524 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2293 u107 107),(R Z5734 u117 117),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3337,(R Z6562 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4582 u106 106),Z7801,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1557,(R Z5249 u107 107),Z1557,Z1557⟩,⟨Z2582,(R Z5842 u127 127),Z2582,Z2582⟩,⟨Z3563,(R Z6754 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z594 u80 80),(R Z4839 u106 106),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1764 u106 106),(R Z5371 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2780 62),Z6074,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,Z6895,Z3780,Z3780⟩⟩,⟨⟨Z859,(R Z5041 u127 127),Z859,Z859⟩,⟨(R u40 Z1937 40),(R Z5610 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4019,Z7145,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4379,Z7598,(R Z166 u20 20)⟩,⟨Z1210,(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),Z1210,Z1210⟩,⟨(R u126 Z2388 126),(R (R Z5759 u106 106) u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6620,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R Z4635 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1637,(R (R Z5276 u106 106) u127 127),Z1637,Z1637⟩,⟨Z2629,Z5958,Z2629,Z2629⟩,⟨Z3614,Z6798,Z3614,Z3614⟩⟩,⟨⟨Z652,(R Z4874 u107 107),Z652,Z652⟩,⟨(R Z1816 u107 107),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6130 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3830,Z6976,Z3830,Z3830⟩⟩,⟨⟨Z956,(R (R Z5068 u20 20) u84 84),Z956,Z956⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5637 u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3114,Z6402,Z3114,Z3114⟩,⟨(R Z4083 u106 106),(R Z7217 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4142 u20 20) u84 84),(R Z7279 u44 44),(R u65 Z21 65)⟩,⟨Z1077,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5683 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6450,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z293,(R Z4467 u127 127),(R Z7733 u28 28),Z293⟩,⟨(R Z1312 u28 28),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2481,(R Z5789 u107 107),Z2481,Z2481⟩,⟨Z3469,Z6702,Z3469,Z3469⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4738,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1700 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z5998,Z2665,Z2665⟩,⟨Z3691,(R Z6845 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4916 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1859,Z5515,Z1859,Z1859⟩,⟨(R u121 Z2949 121),Z6206,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3877,(R Z7032 u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R (R Z7452 u28 28) u55 55) u80 80),(R u1 Z41 1)⟩,⟨Z1118,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨Z2209,(R (R Z5716 u106 106) u127 127),Z2209,Z2209⟩,⟨(R (R Z3315 u120 120) u127 127),Z6526,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4531,(R (R Z7763 u28 28) u44 44),(R u71 Z329 71)⟩,⟨Z1458,(R (R Z5204 u90 90) u117 117),Z1458,Z1458⟩,⟨(R u57 Z2525 57),(R Z5819 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3519,(R Z6738 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4763 u20 20) u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1736,(R (R Z5354 u90 90) u107 107),Z1736,Z1736⟩,⟨(R Z2716 u84 84),(R Z6026 u55 55),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3739,Z6881,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R Z4990 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,Z5587,Z1899,Z1899⟩,⟨Z2965,(R Z6316 u80 80),Z2965,Z2965⟩,⟨Z3975,Z7100,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4278 u90 90) u107 107),(R Z7566 u55 55),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2318 u13 13) u46 46),Z5741,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3353,Z6576,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),(R Z4591 u107 107),(R Z7822 u55 55),(R u71 Z361 71)⟩,⟨(R u27 Z1571 27),(R Z5258 u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2589,(R Z5852 u127 127),Z2589,Z2589⟩,⟨Z3569,Z6762,Z3569,Z3569⟩⟩,⟨⟨(R Z598 u80 80),(R Z4848 u127 127),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1773,(R (R Z5375 u90 90) u106 106),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6094,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3787,(R Z6900 u55 55),Z3787,Z3787⟩⟩,⟨⟨(R Z885 u20 20),(R Z5052 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,(R (R Z5616 u106 106) u127 127),Z1957,Z1957⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6370,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,⟨Z4042,Z7155,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4391,Z7616,(R Z190 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2402,(R Z5763 u106 106),Z2402,Z2402⟩,⟨Z3415,Z6632,Z3415,Z3415⟩⟩,⟨⟨Z440,Z4650,Z440,Z440⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5283 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2644,Z5963,Z2644,Z2644⟩,⟨Z3619,(R Z6808 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z4879 u117 117),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1821,(R (R Z5393 u90 90) u117 117),Z1821,Z1821⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6144,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3839,(R Z6992 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3118,(R Z6410 u28 28),Z3118,Z3118⟩,⟨Z4093,Z7241,Z4093,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4147 u20 20) u84 84),(R Z7404 u80 80),(R u65 Z26 65)⟩,⟨(R Z1098 u30 30),(R (R Z5110 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z5696,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6472,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4483,(R Z7739 u28 28),(R u7 Z304 7)⟩,⟨(R u27 Z1361 27),(R (R Z5185 u20 20) u84 84),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R Z2503 u80 80),(R (R Z5795 u107 107) u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3475,Z6713,Z3475,Z3475⟩⟩,⟨⟨(R u27 Z509 27),(R Z4750 u127 127),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1712,(R (R Z5339 u90 90) u127 127),Z1712,Z1712⟩,⟨(R u56 Z2671 56),Z6003,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3710,(R Z6852 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z770,(R Z4933 u117 117),Z770,Z770⟩,⟨(R Z1866 u104 104),(R Z5538 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6220 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3881,Z7046,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4219 u107 107),(R (R Z7470 u44 44) u80 80),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2285,(R (R Z5721 u107 107) u117 117),Z2285,Z2285⟩,⟨Z3321,(R Z6536 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4554 u106 106) u107 107),(R (R Z7768 u28 28) u55 55),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5234 u127 127),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u121 Z2547 121),Z5826,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z6742,Z3528,Z3528⟩⟩,⟨⟨Z580,Z4776,Z580,Z580⟩,⟨Z1751,(R Z5361 u90 90),Z1751,Z1751⟩,⟨Z2738,Z6031,Z2738,Z2738⟩,⟨Z3758,Z6887,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R Z5015 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5598 u106 106),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6328 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3995,(R Z7128 u28 28),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u90 90),(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2332,(R Z5746 u127 127),Z2332,Z2332⟩,⟨Z3372,Z6590,Z3372,Z3372⟩⟩,⟨⟨Z387,(R (R Z4606 u107 107) u117 117),Z7830,Z387⟩,⟨(R Z1603 u127 127),Z5266,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2607,(R Z5862 u127 127),Z2607,Z2607⟩,⟨Z3575,(R (R Z6783 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u77 Z632 77),(R Z4860 u106 106),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1789,(R (R Z5380 u90 90) u106 106),Z1789,Z1789⟩,⟨(R u126 Z2815 126),Z6104,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,(R Z6913 u44 44),Z3805,Z3805⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5060 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),(R (R Z5624 u107 107) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,Z6378,Z3071,Z3071⟩,⟨Z4055,(R (R Z7192 u28 28) u80 80),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4427,Z7657,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5165 u20 20) u84 84),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2418,(R Z5769 u106 106),Z2418,Z2418⟩,⟨Z3424,Z6646,Z3424,Z3424⟩⟩,⟨⟨Z453,(R Z4659 u117 117),Z453,Z453⟩,⟨(R (R Z1658 u80 80) u94 94),Z5287,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2648,Z5974,Z2648,Z2648⟩,⟨Z3635,Z6812,Z3635,Z3635⟩⟩,⟨⟨Z696,(R Z4888 u127 127),Z696,Z696⟩,⟨Z1828,(R Z5401 u90 90),Z1828,Z1828⟩,⟨(R u57 Z2936 57),Z6162,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3859,Z7002,Z3859,Z3859⟩⟩,⟨⟨Z1038,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1038,Z1038⟩,⟨(R u71 Z2021 71),Z5661,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3123,Z6418,Z3123,Z3123⟩,⟨(R Z4107 u117 117),(R Z7250 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30554 ok30554)
