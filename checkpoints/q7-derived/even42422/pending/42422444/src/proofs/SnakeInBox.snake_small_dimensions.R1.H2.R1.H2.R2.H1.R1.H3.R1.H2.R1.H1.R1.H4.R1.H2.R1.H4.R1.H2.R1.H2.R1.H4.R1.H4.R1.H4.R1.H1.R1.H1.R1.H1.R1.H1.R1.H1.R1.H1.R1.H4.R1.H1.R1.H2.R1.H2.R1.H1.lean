import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s17740 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7010429357724455305228) (lf 286725) (lf 286725)) (lf 12416508055) (lf 12986944727638820388896) (lf 3408249)) (node (node (lf 11879587985) (lf 1044916484390502420) (lf 11879587985) (lf 11879587985)) (lf 13624729795) (lf 136904835899593) (lf 123159530176596)) (node (lf 6375612447) (lf 51132458688525) (lf 2089207) (lf 1130484879725854732)) (node (lf 11544125602) (lf 6376071191) (lf 3195173) (lf 1130534359092019232))) (node (node (node (lf 2483134469) (lf 1044936278015803404) (lf 2483134469) (lf 2483134469)) (lf 4228210715) (lf 15504007363) (lf 3383707)) (node (node (lf 237589) (lf 8560081977201117233194) (lf 237589) (lf 237589)) (lf 15369609349) (lf 7315693645) (lf 116559775957036)) (node (lf 6509830173) (lf 7449731147) (lf 2105595) (lf 1130491477332590612)) (node (lf 8707655931444491223180) (lf 991321) (lf 3506485) (lf 1130534359494672422))) (node (node (node (lf 112711552868493) (lf 7305604288900155785236) (lf 112711552868493) (lf 112711552868493)) (lf 17114325151) (lf 61029942616135) (lf 8265042150715703230492)) (node (lf 1269787) (lf 126457663250626) (lf 139654017433774) (lf 119860189937736)) (node (lf 2886000675) (lf 12396644407632502259728) (lf 17249067201) (lf 138001058545686)) (node (lf 11879702695) (lf 52232909905947) (lf 3490125) (lf 138000521216048))) (node (node (node (lf 1695903) (lf 936849887495585812) (lf 1695903) (lf 1695903)) (lf 106115288670369) (lf 135805726941383) (lf 126454307012636)) (node (lf 18143888236557) (lf 15638077641) (lf 1859795) (lf 8265123246295321624660)) (node (lf 1026915284114751620) (lf 14698586323) (lf 3326217) (lf 1130512368456482842)) (node (lf 864788446912544912) (lf 6241820701) (lf 3408231) (lf 1130517869235929162)))) (node (node (node (node (lf 1161964990027153412) (lf 7969660049559096819724) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12013854871) (lf 141302345375905) (lf 3506553)) (node (node (lf 1204243) (lf 972878684648833046) (lf 1204243) (lf 1204243)) (lf 15235375299) (lf 136355080077512) (lf 1785946)) (node (lf 4228112407) (lf 15906480331) (lf 206716307161192) (lf 1130493675819008012)) (node (lf 26941055131661) (lf 6375923735) (lf 3227943) (lf 1130507971080994852))) (node (node (node (lf 11074183301) (lf 7305586274501646270484) (lf 11074183301) (lf 11074183301)) (lf 12953559213) (lf 59930430971941) (lf 112160655638556)) (node (node (lf 117108525670533) (lf 1044943977549987910) (lf 117108525670533) (lf 117108525670533)) (lf 1026937276696379524) (lf 15906676909) (lf 123156845821996)) (node (lf 123708011454623) (lf 14027448523) (lf 2105533) (lf 138001058529300)) (node (lf 1433647) (lf 8120967257) (lf 3277119) (lf 1130512369530224682))) (node (node (node (lf 918820095555379332) (lf 828750302298767380) (lf 918820095555379332) (lf 918820095555379332)) (lf 175926223028272) (lf 61029808365607) (lf 8265060165114212745244)) (node (lf 6107160603) (lf 5973286983) (lf 974931) (lf 139651399532616)) (node (lf 12013887651) (lf 123709085556881) (lf 3162371) (lf 1130517865746268182)) (node (lf 12819226795) (lf 120410684874907) (lf 3391829) (lf 138002669437008))) (node (node (node (lf 139277) (lf 7453340371076686266388) (lf 139277) (lf 139277)) (lf 7121298999747529801888) (lf 9076870068535266394310) (lf 126455380754476)) (node (lf 10478164982626875818004) (lf 1663051) (lf 2040053) (lf 125358553464916)) (node (lf 1324114368627269666) (lf 14698569875) (lf 3211535) (lf 1130534358689366042)) (node (lf 105564995944592) (lf 8523620447) (lf 3441003) (lf 138002668699728)))) (node (node (node (node (lf 1335443) (lf 7010456379322219577356) (lf 1335443) (lf 1335443)) (lf 855785096216887446) (lf 1153045214162190496) (lf 3375485)) (node (node (lf 12013707411) (lf 1044936279357980704) (lf 12013707411) (lf 12013707411)) (lf 15369674947) (lf 7449894955) (lf 1884262)) (node (lf 10805829783) (lf 1062963875027697804) (lf 136904835801273) (lf 138001058463756)) (node (lf 97318390292621) (lf 5973385289) (lf 3178801) (lf 1130496976098770982))) (node (node (node (lf 145140366835716) (lf 675621314274443284) (lf 145140366835716) (lf 145140366835716)) (lf 1564735) (lf 1603340847951945764) (lf 139648446742556)) (node (node (lf 1237015) (lf 7969930297422576746566) (lf 1237015) (lf 1237015)) (lf 12027736546106405347394) (lf 7449927759) (lf 116561118134336)) (node (lf 123708011454609) (lf 16040714443) (lf 69826438225983) (lf 1130517865612050452)) (node (lf 7449485359) (lf 136903762026697) (lf 3522881) (lf 138000118562858))) (node (node (node (lf 253969) (lf 8560009907512451268628) (lf 253969) (lf 253969)) (lf 106115691389105) (lf 108203214782563847118798918) (lf 9371864809538799108124)) (node (lf 120407060603027) (lf 7047159881) (lf 2007251) (lf 8265123241897275113548)) (node (lf 6778363941) (lf 941365585509941392) (lf 3293443) (lf 1130534358420930582)) (node (lf 16040583343) (lf 6510321755) (lf 3162463) (lf 1130514569895690302))) (node (node (node (lf 401425) (lf 7674737328758622568468) (lf 401425) (lf 401425)) (lf 9445602264933327044768) (lf 1908841) (lf 119859653066816)) (node (lf 103914654638221) (lf 120410416455883) (lf 8523817079) (lf 123159932829786)) (node (lf 11745419427) (lf 12544200349672429731860) (lf 3326223) (lf 1130500274231050272)) (node (lf 2523156) (lf 105785658228184424664121374) (lf 3285391) (lf 5534689831825006821388)))) (node (node (node (node (lf 1089541) (lf 7969759128750899150860) (lf 1089541) (lf 1089541)) (lf 1107989974287171734) (lf 843875) (lf 3473789)) (node (node (lf 14161207443) (lf 8560081973902582349860) (lf 14161207443) (lf 14161207443)) (lf 15369674953) (lf 1941613) (lf 109962706092076)) (node (lf 12819095703) (lf 6376005711) (lf 2089211) (lf 1130517865075179532)) (node (lf 130304007577765) (lf 8120967257) (lf 3375413) (lf 1130512369261789222))) (node (node (node (lf 9887797112474236461060) (lf 6272586620770541846548) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11732696719620923834398) (lf 15638241445) (lf 8043555121041219354652)) (node (node (lf 729111) (lf 8560262142076933308496) (lf 729111) (lf 729111)) (lf 113263121064130) (lf 140203773452463) (lf 8265060189303468556360)) (node (lf 1008911880453062800) (lf 53331750395977) (lf 9445881521099734106302) (lf 1130493676490096662)) (node (lf 4228243495) (lf 136354006204616) (lf 3293511) (lf 1130507971886301232))) (node (node (node (lf 1302673) (lf 7305658332095684329492) (lf 1302673) (lf 1302673)) (lf 141300197744817) (lf 128108608413863) (lf 8486484144393913319452)) (node (lf 119857237680274) (lf 119311039013063) (lf 2023603) (lf 123158993305676)) (node (lf 94569074278532) (lf 1728595) (lf 3383707) (lf 1130496975293464602)) (node (lf 1369129474381430800) (lf 6510321749) (lf 3514795) (lf 1130514570432561222))) (node (node (node (lf 5436219409) (lf 8560199058696801173524) (lf 5436219409) (lf 5436219409)) (lf 1630403) (lf 1621353597059760200) (lf 116561923440716)) (node (lf 846764701413179532) (lf 119860459299010) (lf 974951) (lf 139653010145376)) (node (lf 1400875) (lf 14295916693) (lf 3490077) (lf 1130514567882424352)) (node (lf 12416606375) (lf 53332690018385) (lf 3359091) (lf 6124985642184786214924))))) (node (node (node (node (node (lf 548869) (lf 7305577262904345001996) (lf 548869) (lf 548869)) (lf 16577405095) (lf 141302345441489) (lf 3424633)) (node (node (lf 14027071633) (lf 828750302432985110) (lf 14027071633) (lf 14027071633)) (lf 14161600707) (lf 136355080093924) (lf 1736788)) (node (lf 2080595991) (lf 12249124504285601153036) (lf 2023655) (lf 1130485979237498892)) (node (lf 11678343330) (lf 6376022087) (lf 3309861) (lf 1130496975964553252))) (node (node (node (lf 10000375941) (lf 5682272796012252938260) (lf 10000375941) (lf 10000375941)) (lf 21072691242) (lf 15504007331) (lf 3408255)) (node (node (lf 696341) (lf 972878685991010346) (lf 696341) (lf 696341)) (lf 15369674885) (lf 7315693613) (lf 9150539918246993887276)) (node (lf 6510092321) (lf 6375989319) (lf 2056429) (lf 1130494775867523092)) (node (lf 8707709976289488486540) (lf 66526426865737) (lf 3522869) (lf 1130500274902138922))) (node (node (node (lf 95118293049477) (lf 7453178241490100633620) (lf 95118293049477) (lf 95118293049477)) (lf 1144019871287591070) (lf 61029942616103) (lf 109961632350236)) (node (lf 1946378259) (lf 1646665) (lf 1144045712428351662) (lf 125357748158536)) (node (lf 11208532131) (lf 123709085573325) (lf 17249018081) (lf 1130507970141470742)) (node (lf 12819243183) (lf 52232909840411) (lf 3178833) (lf 1130534360165761072))) (node (node (node (lf 1695919) (lf 972878684514615316) (lf 1695919) (lf 1695919)) (lf 141300197695665) (lf 135805726941351) (lf 136349911810076)) (node (lf 15944730714125) (lf 15638143177) (lf 1859763) (lf 119860995244116)) (node (lf 125355869642884) (lf 14295916739) (lf 3178765) (lf 1130514567479771162)) (node (lf 105564995961004) (lf 6241755165) (lf 3457383) (lf 138002266046538)))) (node (node (node (node (lf 1204357) (lf 666609716973174796) (lf 1204357) (lf 1204357)) (lf 12819161239) (lf 140752589619408) (lf 3539321)) (node (node (lf 1812127763) (lf 1044936278686892054) (lf 1812127763) (lf 1812127763)) (lf 14295834819) (lf 7449976907) (lf 139652607492186)) (node (lf 6375596055) (lf 13758980237) (lf 206716307161176) (lf 1130494775330652172)) (node (lf 24741897609229) (lf 7986733079) (lf 3260711) (lf 1130514568150859812))) (node (node (node (lf 1220741) (lf 7453160227091591118868) (lf 1220741) (lf 1220741)) (lf 12953559197) (lf 1603340847951945826) (lf 116558702215196)) (node (node (lf 85771907383428) (lf 972891881070067792) (lf 85771907383428) (lf 85771907383428)) (lf 1630279) (lf 15906480301) (lf 125355869110316)) (node (lf 106113677893777) (lf 14027448519) (lf 2007229) (lf 1130507970007253012)) (node (lf 3288719403) (lf 8120901705) (lf 3350935) (lf 1130514568553513002))) (node (node (node (lf 918828891648401540) (lf 7010483405318030360596) (lf 918828891648401540) (lf 918828891648401540)) (lf 175926223028256) (lf 65428391780423) (lf 8486421093999130017820)) (node (lf 6107127827) (lf 7047028807) (lf 811091) (lf 8043735291414593568844)) (node (lf 15235113123) (lf 123709085524113) (lf 3187075) (lf 1130522263792844822)) (node (lf 16040452267) (lf 137453652033738) (lf 3490133) (lf 16845832286))) (node (node (node (lf 2214731789) (lf 855765299369590804) (lf 2214731789) (lf 2214731789)) (lf 9445602264933595545776) (lf 9076870068535266394278) (lf 1409068)) (node (lf 88521223397517) (lf 50032947060803) (lf 2007269) (lf 126458065109076)) (node (lf 161635054706722) (lf 981901281160872082) (lf 3244303) (lf 1130493677161185312)) (node (lf 1466531) (lf 6510338079) (lf 3457387) (lf 1130531063778312272)))) (node (node (node (node (lf 1597587) (lf 7010483400919983849484) (lf 1597587) (lf 1597587)) (lf 1107989974287270054) (lf 1859683) (lf 3391869)) (node (node (lf 14161191059) (lf 7969759141945038684196) (lf 14161191059) (lf 14161191059)) (lf 14295867593) (lf 7449698347) (lf 2031736)) (node (lf 12819112095) (lf 1695823) (lf 9445854497302812360920) (lf 1130507969470382092)) (node (lf 130304007577771) (lf 8120901717) (lf 3211569) (lf 1130500274633703462))) (node (node (node (lf 1155085) (lf 8559964871516177481748) (lf 1155085) (lf 1155085)) (lf 8523358271) (lf 15638241507) (lf 7084324429206577840156)) (node (node (lf 10604437650) (lf 8560226107782356140102) (lf 10604437650) (lf 10604437650)) (lf 127007083520195) (lf 8523735119) (lf 9371927879724791709760)) (node (lf 864779649745649808) (lf 16040714439) (lf 1720444884563640382) (lf 137998642167828)) (node (lf 3154468903) (lf 136904298930377) (lf 3547567) (lf 1130531061228175402))) (node (node (node (lf 385055) (lf 6272631656766815633428) (lf 385055) (lf 385055)) (lf 106115691389089) (lf 131407277777123) (lf 8043735265026314502172)) (node (lf 86871888846994) (lf 14027399367) (lf 2056439) (lf 8486484170782192386124)) (node (lf 10773348923200854310916) (lf 1008921229322190992) (lf 3318163) (lf 1130491477735243802)) (node (lf 1450033) (lf 6241869909) (lf 3277151) (lf 1130517868430622782))) (node (node (node (lf 663569) (lf 891794096388620308) (lf 663569) (lf 663569)) (lf 9445602263833815416992) (lf 66527500755045) (lf 1572928)) (node (lf 846764701413228692) (lf 981897982156300482) (lf 8121147495) (lf 126458467762266)) (node (lf 15503515811) (lf 1531272257522515988) (lf 3195163) (lf 138001058627616)) (node (lf 20669825044) (lf 1843297) (lf 3309935) (lf 5682263784414951669772)))) (node (node (node (node (lf 106501) (lf 8560054939110678544396) (lf 106501) (lf 106501)) (lf 1107989973884518550) (lf 15504023779) (lf 3506557)) (node (node (lf 12013756563) (lf 972878685588357156) (lf 12013756563) (lf 12013756563)) (lf 14295834757) (lf 893029) (lf 9150485875051465343020)) (node (lf 855771900802187414) (lf 7449747535) (lf 2056411) (lf 137998105296908)) (node (lf 130304007577741) (lf 794713) (lf 3391797) (lf 1130514568285077542))) (node (node (node (lf 9887797121270329483268) (lf 6493947549655459119124) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953575599) (lf 15906676901) (lf 105563585773596)) (node (node (lf 270357) (lf 8781695132953935151192) (lf 270357) (lf 270357)) (lf 1035941177416278210) (lf 139654017630414) (lf 112163608428616)) (node (lf 1335331) (lf 101553310987325458780586000) (lf 1153061709118619838) (lf 1130494776001740822)) (node (lf 7449468967) (lf 136354476007624) (lf 3342663) (lf 1130512369932877872))) (node (node (node (lf 1433745) (lf 6494019607249497178132) (lf 1433745) (lf 1433745)) (lf 106115557171377) (lf 131407143526599) (lf 119857237147676)) (node (lf 119857371898002) (lf 128107132035271) (lf 2056419) (lf 125358016593996)) (node (lf 125355869642914) (lf 696403) (lf 3178761) (lf 1130500273828397082)) (node (lf 1369129474381414416) (lf 6510321741) (lf 3391845) (lf 1130517868967493702))) (node (node (node (lf 10805715085) (lf 936830092662407188) (lf 10805715085) (lf 10805715085)) (lf 1663171) (lf 1621361843598311496) (lf 119860458373196)) (node (lf 1302559) (lf 119860593516738) (lf 17114800375) (lf 136354743648356)) (node (lf 368683) (lf 14564368533) (lf 3522845) (lf 1130517866417356832)) (node (lf 12819308711) (lf 53332690018337) (lf 3473779) (lf 6272559594774731063308))))) (node (node (node (node (node (lf 548883) (lf 7453151215494289850380) (lf 548883) (lf 548883)) (lf 12819259559) (lf 123709622460577) (lf 3449251)) (node (node (lf 14027202705) (lf 7969714098252183502870) (lf 14027202705) (lf 14027202705)) (lf 15235342531) (lf 128108541542600) (lf 139652204838996)) (node (lf 4228112411) (lf 14027432139) (lf 2039929) (lf 1130488178260787212)) (node (lf 1417261) (lf 6376022039) (lf 3162407) (lf 1130500274499485732))) (node (node (node (lf 11074117765) (lf 828744804740546580) (lf 11074117765) (lf 11074117765)) (lf 21072691226) (lf 1876069) (lf 3539327)) (node (node (lf 5704491029) (lf 972878686393663536) (lf 5704491029) (lf 5704491029)) (lf 954875284611940484) (lf 7315497005) (lf 9371900847131911159852)) (node (lf 87046201075363972919820304) (lf 7449731143) (lf 2056381) (lf 1130496974890811412)) (node (lf 8707709974640019669132) (lf 8120901717) (lf 3359035) (lf 138001058709546))) (node (node (node (lf 112711552966797) (lf 693635712783958036) (lf 112711552966797) (lf 112711552966797)) (lf 1581121) (lf 57731273252903) (lf 7822338307344378200092)) (node (lf 50029725442067) (lf 57729796874311) (lf 1144045712428351662) (lf 126457259802696)) (node (lf 11476967587) (lf 123709085573321) (lf 17249018049) (lf 1130512368188047382)) (node (lf 16040468655) (lf 12765570287955625001034) (lf 3244369) (lf 138001461477438))) (node (node (node (lf 113261375897744) (lf 1044936278552674324) (lf 113261375897744) (lf 113261375897744)) (lf 141300197695649) (lf 131407143297191) (lf 139648446742556)) (node (lf 18143888187405) (lf 128107668971721) (lf 1728691) (lf 123159530176596)) (node (lf 1368103) (lf 14295916691) (lf 3195149) (lf 1130517866014703642)) (node (lf 97318457409680) (lf 6510338139) (lf 3309929) (lf 1130531063375659082)))) (node (node (node (node (lf 1335429) (lf 8559955859918876213260) (lf 1335429) (lf 1335429)) (lf 16577454231) (lf 140752589619360) (lf 3187075)) (node (node (lf 5570256915) (lf 8560262110191096102934) (lf 5570256915) (lf 5570256915)) (lf 15369576643) (lf 7449976875) (lf 1835104)) (node (lf 6375858207) (lf 15906513101) (lf 206716307046488) (lf 1130496974353940492)) (node (lf 26941055082509) (lf 1777753) (lf 3309863) (lf 137999715909668))) (node (node (node (lf 1351813) (lf 7674521155976508391444) (lf 1351813) (lf 1351813)) (lf 12684992669) (lf 13134568226422340206628) (lf 123155772080156)) (node (node (lf 954848892909928580) (lf 1044949475108126800) (lf 954848892909928580) (lf 954848892909928580)) (lf 5302198343) (lf 1957999) (lf 139649520484396)) (node (lf 123705863938193) (lf 16040730831) (lf 1941693) (lf 1130512368053829652)) (node (lf 3288719399) (lf 123709622493385) (lf 3408193) (lf 1130517867088445482))) (node (node (node (lf 918828892453732493) (lf 7674566191972782178324) (lf 918828892453732493) (lf 918828892453732493)) (lf 106115691421881) (lf 65428391780391) (lf 112160655638556)) (node (lf 10404368998033204142098) (lf 5973352521) (lf 203417570787410) (lf 8265096220299510841420)) (node (lf 8338730055520019054755) (lf 1008921229322191048) (lf 3195139) (lf 137998776385558)) (node (lf 12819226791) (lf 137453652033690) (lf 3539285) (lf 138004682702958))) (node (node (node (lf 3288473613) (lf 8560145015501272629268) (lf 3288473613) (lf 3288473613)) (lf 9445602264933595545760) (lf 9076843046387410583718) (lf 139649520484396)) (node (lf 86322065875085) (lf 6107537483) (lf 2007253) (lf 136353669906516)) (node (lf 161635054764071) (lf 1744981) (lf 3260687) (lf 1130494776672829472)) (node (lf 1466515) (lf 69825498701855) (lf 3162479) (lf 1130534362313244752)))) (node (node (node (node (lf 1597603) (lf 7969732107153134878732) (lf 1597603) (lf 1597603)) (lf 1107989974287270038) (lf 6913040483) (lf 3416479)) (node (node (lf 10403111059) (lf 8560054952304818077732) (lf 10403111059) (lf 10403111059)) (lf 15369609417) (lf 1630363545496207434) (lf 2080894)) (node (lf 10671579287) (lf 5436465227) (lf 9445854497302812360888) (lf 1130512367516958732)) (node (lf 95119232770189) (lf 729173) (lf 3309873) (lf 138001058676774))) (node (node (node (lf 42334217805837) (lf 6051225691885624573972) (lf 42334217805837) (lf 42334217805837)) (lf 69823350956063) (lf 15906676963) (lf 7527046286976412385308)) (node (node (lf 188437) (lf 8560262136579375169606) (lf 188437) (lf 188437)) (lf 127007486189767) (lf 13503584176538181550126) (lf 139650862661696)) (node (lf 1008911880453079196) (lf 1071971074416656582) (lf 1720444884563509310) (lf 1130534358286712852)) (node (lf 4228243499) (lf 1117015867454554312) (lf 3162439) (lf 1130534359763107882))) (node (node (node (lf 647199) (lf 6493992585651732906004) (lf 647199) (lf 647199)) (lf 141300197744825) (lf 135805726957799) (lf 8265096193911231774748)) (node (lf 981871590655615122) (lf 14564270279) (lf 2023651) (lf 119860458373196)) (node (lf 125905692565667) (lf 1008921229322158224) (lf 3350935) (lf 1130493676758532122)) (node (lf 11215908654132681342992) (lf 6241869901) (lf 3318163) (lf 138001460740158))) (node (node (node (lf 3288604689) (lf 8560181044298291658772) (lf 3288604689) (lf 3288604689)) (lf 1597507) (lf 66527500755017) (lf 116561655005256)) (node (lf 846764701413228684) (lf 113263389532354) (lf 991351) (lf 9371981937213971415130)) (node (lf 15503581351) (lf 1531274456747122708) (lf 3293467) (lf 1130507970812559392)) (node (lf 20669825044) (lf 53332690051153) (lf 3342703) (lf 5903624713299868942348)))) (node (node (node (node (lf 172037) (lf 7969786150348663422988) (lf 172037) (lf 172037)) (lf 16711688377) (lf 15369789635) (lf 3539325)) (node (node (lf 14161240211) (lf 972878685722574886) (lf 14161240211) (lf 14161240211)) (lf 15369576581) (lf 893005) (lf 8043699245025388494892)) (node (lf 1318945) (lf 5302214727) (lf 893021) (lf 1130534357749841932)) (node (lf 6936768500368374268044) (lf 8120901705) (lf 3424565) (lf 1130517866820010022))) (node (node (node (lf 9887797121271134814221) (lf 828747003763834900) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 17114341567) (lf 9003074085041039229092) (lf 7527172387765978988572)) (node (lf 729109) (lf 126457260597442) (lf 139654017630382) (lf 9150503904843137646664)) (node (lf 2617548835) (lf 12396576851988690042896) (lf 17249067257) (lf 1130496975025029142)) (node (lf 7449600047) (lf 1117015867454554312) (lf 3195211) (lf 1130514568956166192))) (node (node (node (lf 1695889) (lf 7305676346494193844244) (lf 1695889) (lf 1695889)) (lf 106115557171361) (lf 131407143526567) (lf 9150566931048665137180)) (node (lf 1286173) (lf 128107668906183) (lf 2056403) (lf 126457528238156)) (node (lf 1026915284114751620) (lf 6107603027) (lf 3227913) (lf 138001058578458)) (node (lf 106114751783085) (lf 6510321693) (lf 3457381) (lf 138001997611078))) (node (node (node (lf 11879456909) (lf 8560226080294565445652) (lf 11879456909) (lf 11879456909)) (lf 1728707) (lf 136904835916005) (lf 123158993305676)) (node (lf 2214846491) (lf 1679437) (lf 2040055) (lf 9372063008604333998182)) (node (lf 95669055742114) (lf 1098997070630109332) (lf 3178785) (lf 1130522264463933472)) (node (lf 12819308695) (lf 53332689952801) (lf 3252619) (lf 6493920523659648335884))))) (node (node (node (node (node (lf 548899) (lf 7674512144379207122956) (lf 548899) (lf 548899)) (lf 12819259543) (lf 141302345441441) (lf 3473785)) (node (node (lf 936845490254913676) (lf 8560009908611962896406) (lf 936845490254913676) (lf 936845490254913676)) (lf 14161633475) (lf 136355080093896) (lf 123159932829786)) (node (lf 6375596059) (lf 114912724082829) (lf 1693419988264484952) (lf 1130491476795719692)) (node (lf 26941055131685) (lf 7986733127) (lf 3211559) (lf 138001058660388))) (node (node (node (lf 1155205) (lf 7010438369321756573716) (lf 1155205) (lf 1155205)) (lf 21072527386) (lf 57731139264549) (lf 94568469331996)) (node (node (lf 117108525670547) (lf 936857586492899398) (lf 117108525670547) (lf 117108525670547)) (lf 1026932878649868420) (lf 15906676941) (lf 119858310889516)) (node (lf 123705863954589) (lf 7449862223) (lf 2105581) (lf 1130500273425743892)) (node (lf 8707709976289488437388) (lf 6510288969) (lf 3391803) (lf 1130507971483648042))) (node (node (node (lf 774704907479523460) (lf 8559982885914686996500) (lf 774704907479523460) (lf 774704907479523460)) (lf 35738356162593) (lf 61029808365639) (lf 8043699236229295472668)) (node (lf 6107144219) (lf 5436416071) (lf 974947) (lf 136352864600136)) (node (lf 11476983971) (lf 123709085556937) (lf 17248821441) (lf 1130514567211335702)) (node (lf 11745452199) (lf 12765570287955625000986) (lf 3342673) (lf 138002266783818))) (node (node (node (lf 1187857) (lf 7305766418486741418004) (lf 1187857) (lf 1187857)) (lf 141300197630113) (lf 135805189808295) (lf 119858310889516)) (node (lf 51129505521677) (lf 1044953874766045382) (lf 9224480056518695862450) (lf 9150593983432754987092)) (node (lf 161631296610338) (lf 14698569923) (lf 3162383) (lf 137999044821018)) (node (lf 105564995960976) (lf 69825498701915) (lf 3391851) (lf 1130534361910591562)))) (node (node (node (node (lf 1597573) (lf 8781316788803793485836) (lf 1597573) (lf 1597573)) (lf 16577257623) (lf 140752589553824) (lf 3219847)) (node (node (lf 10403094675) (lf 7010483408616565243930) (lf 10403094675) (lf 10403094675)) (lf 15369609411) (lf 7449894987) (lf 1867876)) (node (lf 10805829787) (lf 14027432077) (lf 141303956300009) (lf 1130500272888872972)) (node (lf 97318390292645) (lf 6510288981) (lf 3326247) (lf 1130534359360454692))) (node (node (node (lf 139269) (lf 7969669061156398088212) (lf 139269) (lf 139269)) (lf 105565801250972) (lf 1603340847750594596) (lf 1277980)) (node (node (lf 116558232961156) (lf 1044953873154637912) (lf 116558232961156) (lf 116558232961156)) (lf 6912811079) (lf 8523735143) (lf 112163071557696)) (node (lf 123708011454621) (lf 13893198023) (lf 1153058959936815292) (lf 1130514567077117972)) (node (lf 4228259887) (lf 136904298930389) (lf 3440961) (lf 1130522265135022122))) (node (node (node (lf 918828892453707908) (lf 7969714097152671875092) (lf 918828892453707908) (lf 918828892453707908)) (lf 106115691421873) (lf 61029808136231) (lf 9150503880653881835548)) (node (lf 120407194837147) (lf 7047094345) (lf 2023669) (lf 116561923440716)) (node (lf 1351717) (lf 8265082710607389065360) (lf 3252619) (lf 1130531059885998102)) (node (lf 16040452263) (lf 137453651968154) (lf 3359067) (lf 1130512370872401982))) (node (node (node (lf 270353) (lf 7453376399873705295892) (lf 270353) (lf 270353)) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 112163071557696)) (node (lf 88521223348365) (lf 12175256455500821782594) (lf 2023543) (lf 139652204838996)) (node (lf 1324114368627269666) (lf 1531274456747122770) (lf 3293455) (lf 1130496975696117792)) (node (lf 2523172) (lf 8523604059) (lf 3244399) (lf 138004682096734)))) (node (node (node (node (lf 106663500726404) (lf 8560027917512914272268) (lf 106663500726404) (lf 106663500726404)) (lf 1107986675349635222) (lf 827491) (lf 3441021)) (node (node (lf 12013723795) (lf 7969786163542802956324) (lf 12013723795) (lf 12013723795)) (lf 13758963845) (lf 1630362445313294378) (lf 7822284272944942678060)) (node (lf 12819095707) (lf 5436465223) (lf 9445854497302812229816) (lf 1130514566540247052)) (node (lf 97318390243469) (lf 6510288969) (lf 3326257) (lf 1130507971215212582))) (node (node (node (lf 9887652997286160605188) (lf 6125012668180596998164) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8523341871) (lf 15906709733) (lf 7822194192156302082076)) (node (node (lf 270359) (lf 8781623065464292442182) (lf 270359) (lf 270359)) (lf 127007486173379) (lf 140203773452495) (lf 8043699260418551283784)) (node (lf 1008911880453079184) (lf 1712209) (lf 1153061709118619886) (lf 1130491477466808342)) (node (lf 7449468971) (lf 136354476007636) (lf 3227975) (lf 138001058758704))) (node (node (node (lf 1216014783430770704) (lf 6494001592850987663380) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106115691323553) (lf 131407277777063) (lf 116558702215196)) (node (lf 119857371906203) (lf 15638012103) (lf 2023635) (lf 9371927886321861476428)) (node (lf 125905692565637) (lf 1008921229187940496) (lf 3514795) (lf 1130494776270176282)) (node (lf 1369121227842879504) (lf 6241869853) (lf 3490145) (lf 1130534361105285182))) (node (node (node (lf 5436088337) (lf 909808494898135060) (lf 5436088337) (lf 5436088337)) (lf 5033746499) (lf 66527500738633) (lf 1638472)) (node (lf 846763051944411276) (lf 119860593524939) (lf 1040503) (lf 139652607492186)) (node (lf 126455515504802) (lf 14564368595) (lf 3440925) (lf 1130512368859136032)) (node (lf 12819308723) (lf 53332690051105) (lf 3482023) (lf 6051198665889813790732)))) (node (node (node (node (lf 303109) (lf 8560081960708442816524) (lf 303109) (lf 303109)) (lf 16644571321) (lf 15369789603) (lf 3359103)) (node (node (lf 1220629) (lf 7969786166841337839658) (lf 1220629) (lf 1220629)) (lf 15369674957) (lf 892973) (lf 112161729380396)) (node (lf 4362346525) (lf 6375989323) (lf 25502253148) (lf 1130485979774369812)) (node (lf 8707709976289488486564) (lf 729161) (lf 3473717) (lf 137999850127398))) (node (node (node (lf 95118293082253) (lf 7010456383720266088468) (lf 95118293082253) (lf 95118293082253)) (lf 17114325167) (lf 1892455) (lf 8043681221830785957916)) (node (lf 729121) (lf 126457663258823) (lf 131407076245678) (lf 9150539933640156676168)) (node (lf 2885984291) (lf 12396644407632502292496) (lf 17249067233) (lf 1130500273559961622)) (node (lf 11879702699) (lf 52233044189211) (lf 3457357) (lf 1130517867491098672))) (node (node (node (lf 1433759) (lf 7969759133148945661972) (lf 1433759) (lf 1433759)) (lf 106115557105825) (lf 127008828350631) (lf 9371927859933582409756)) (node (lf 18143888236565) (lf 14564335817) (lf 2056371) (lf 139651667968076)) (node (lf 125355399856260) (lf 745555) (lf 3293449) (lf 1130507970409906202)) (node (lf 106114751766673) (lf 6241820749) (lf 3539301) (lf 1130534361642156102))) (node (node (node (lf 14026940557) (lf 8560262109091584475156) (lf 14026940557) (lf 14026940557)) (lf 1859779) (lf 128108608659657) (lf 1671244)) (node (lf 2214846487) (lf 44535388921869) (lf 17114783975) (lf 1103463281961631756)) (node (lf 11678351531) (lf 6376071239) (lf 3211553) (lf 137999447474208)) (node (lf 16577454265) (lf 12986944728738600517664) (lf 3375481) (lf 828743704692031500))))))
set_option maxRecDepth 524288 in
private def p17740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25fe21f84ba8a6b13dc1f4853492fb06040bf801100be23ea48dc115123503b628d808f01da03624bdc0b7016a1c84075870092f30cb4260461f8c42187c47849778eb2124c3b14975865a01924b9c1ab035a1e424b8c7b107121ea24b7c277001125b60e8896b8a3213024b4c08f1259259e02e84c092b7256c3b749658ef203fc3a3478381f61dbc07e80ff0eb2246c39e47098f061c24386496384f60bea4b0c0b70e8d257e05b874492bb146c3d588d90f51256e05b873c924b06c449248f78392060c09d88f682df0504227816e92b317f42c449578e7a255605a87248f0706340c487828abb17f42ae4953848a0762473c1ef11ce08922d2c6210b4925460418405026d0c1e28d88d905ee1c5418387da929f0f0c3d84709830e1c224a6c4df09a624cc10b494b8f36113c3ec45658c1e1592486c90d03ad252628d87570ec6113c46c87609187133428f88c30bf115662ac8534808f0094023454f80ae15ac2a7858902d9251e097827291af1e6c490807111ad251607e80e100ae00e43c3c5670c1a158a2aac3290f0d154e2dd80570aaa15c22a5c5850b1a152c2a9855b0b7224024a1c56b00ad250602b85670ad6152c2a7855b0b6e24064808030927f17f42db493d8b1a17542dc492f8276060a491c1fd0f9524860a081688f0f146c49047118022060a356c1c903051aa607587708ccf1ef446c87ba8b2723643ee40218cce24e40b181fb00421e921f3c3270f6100860fd802104161ce2081c76111b21d8a010c7b701de199c0fd8939039a1464089824304161c443a08189036e0084081806d031209140db83e700ca0c4c48743e78a36146409887cb0d5a1a9c1f386a8804309143ae88fb1262002c00880dd02b21e1c0368021006e07542b2860f0b251ede0fd87b68f9b0ca4032466783f6199c08c81130e731d0405b87728ccf07343e6866701de14942908519048601941228273041603ac39c8185125e1edc0d889228b2b154c2ca492f8e82040c3ae49278206041c3a6490180060ac239cc143004a0562333c1cd0cce03bc29285210a321ce4121824503f6082c3e6827300ca03ac48087a50e821edc3ae81b70206248e1898071121d24063db8787030e1e9239cc1190226240439c80b70ed5240608981191202245e3b880b70e7d240607781cd0cce23e408980fb00c2061c0fd89010a3601d403c84930ef624843bc4901836e24042c8854b0ace1f2c1938056920306dc0eb48f983f61e923e6c5250a42146402c807b1201199e0a3818281df23e4077878f0f4204f433381850a4a148c28c87cd00a2014c07d89170f0224d43e1819f0392090c484c24511a91f363d087cd0f862424333892303221ed40d987ef120e249602b856b1217153c2c4891292131f343e1893500de1e023e6c0ef0f1e1e8409e86670a4a148c0e9819f0392242447b80750f0224cc3e648f7835a065602b856b0a9e16240b340ef9246199c0ca81970f6a1f0c0d580ef01f6044c3f78781120e01d402b856b0a9e162447c89130f411cd6493858481df248c47b87811216249409980ef0e6a1f3405a81fd0ea1249647b892481d703ac49848f7816e23da46ac1d511aa059a491c667127224d43c08923023224ba491c6671272070c28c8923048524ee30785729273149429181a3034e072449b490b8cce1494291851900b2016c12181df1216068c0d38937828a060a485c66700b2146402d824303be1f0c12281850a4a148403f807b0fda1e04139891703f61e840d6890a8b6b18342da4935822614640e182570485199e33387cc9263146c06b46678cce24c4499c5190226094c12149318f0207f4497c0b70ea124b608b88fa8ccf016c0b187b50cce070c3e181870f1e062438e8025008e07f43a8892901de24ae05b8780925302d439a49278c1a156a492c78104a61f32491c2510f99248618382f6923f154c2c646678a361464336866707de1fba2f3c6150bcd24762c680570aa615ba48dc51b1221058e0e4817e82b7056c006816292331cd405a8750922f03ec28d80fd01fe1da44888750922b014c489c14102cd23de47b87509223025406d490f83aa243602b85910c1a159a485c51b00f207542c8854b0ace015c18a8317120924263f789078a360c8c18f89058fbe23643f34903828605da480c273048523fe13c82bc91fb003c00a81588ab3187c2ac86118c22147a47dc51b01b523e60fd87cc91ef07f43e648e791ce169247ac3710b96142c2abc5570c1123ce06380e891e313c429a48e591ca1692477c6010b3718542cd48ed8a96170c19e48eb89fa13a42a2821d0a2d23a6091824a91cf18842cc48d183e2167628f88d10b39173e31085ce91cb18842ff48e3825e10422bbc57711c318142ce4357838e05f21a6c34d00ba0d5a46fc53d0a2923761ad836e91b7002c00982a491b30cbc14082fa91af075c46ac5850c1a1642469c2290a5d23463028616919f0cbc15c45d181260daa09cc60d0ba104d609c80590269233627484fb0a2d232e04088c984c2079a204c4090a5d0bce13d830506520bca463c22d0a5d2316115852e878b0f54176849d078a147c2e788c38c421842460c1cb02fd176e30084dd8c2a176a1a5c4dd09a212ac2974345868a0d2c03245338a6617fc45fc6210c3d22f627a83a10a151b961cc83930dc90d8e1b18365002d) (ReplayFast.packedGroup 6 0x25721c2c53101160f0c247848b019a0fc41ee838b070a230a35ac8d90fc512ce4cc87750fae1e9c3ea81110e86124c28d87d111b20e243e7413f805e26643d380610a36007c09f800904ea124c4c342478a42149408e802f00c2146402f84c1004209bc4cc84b3048e1ad40bd87b50f4e14c43d842479332091c0bd87a6896700bc4cc80610a32017c26080210d661484292811d04de009407d876d0a32243c35a84b313721f5a3b6c247005e1db405b87428f03159c02b47718aaa1f423b6c2010f891ace4e781af0f4d00be030805f0a32130401741658eb2040e0a0891c8163146c18f8323020500be01781190162036606c81bb037a1e5a06cc7a103721f5a058c0b1005e046407d805f01b21e843eb87ef120e015c2b585fd0b1205943da81830b2704ec0b34165804a08843b440d9816200bc08c802501b21e7c3ea876702ca08843d845758b261f8a0b2c0fb00c2017c28d8183002a04ec0a282fb0f1a1f8c00f8321123a015c21f844f0ace1f74306855081b302c401781110232149428d85190a42036413787710aea1df40b2876d0f2e1e6c3c985310d6505963c085210a4a0464088826f00be146c28c813b027a05940c187850a621dbc3d586b3848e0f0c3594781864e03ec0ca4575805e04640888327004a03ec2ba4771805e046408880d9064e009407d87710aeb1d5c3af87530eb6091c2ba40d9864e02c401280610a3603643ab878112c625da3c0c02501f6018402f8183136a005409d87050036015c48e8567087e113c30687610aa3156c2a840d9864e02c4017811101f6015c2b585fd0b120364497876c81b30c9c05880fb00ae1dc43be856d0be2174c2b3860d0ac600bc08c805f0f0224dc298890107861eac0bf89b5030a036438b493780be1e9c0bf89b5030a03643894901805e044407d806100b20fc41f983fb07fa24dc3d487af12021eb249bc02500be149428d8519136a03d4090865e8f030c9c05880fb00ae1dc43be856d0be2174c01781190a36136c2698519055611bc3c087970f3614c41e183f10dea1064245838707060fdc4614781864e03ec02b856b0bfa162402f844f0f02060c09d81688f03146c28c87a70f5614c41e186f48ee300bc08c80610a36258c39fc2210e0f124c3e8470384421dd2058c02f02220464012805f00de01c403487530eea1dc438389b504421dba017c02f01f6017c39d874d016224dc3c0873d0306005439087510376261448e807100d21c0c39f498580c210fc22782c10e89247648e81688f0300bc030805f0a32264c017877d09261d1a3bec0610ed7146c4b140b180be04ec0a081830e7900be26f84d301622614017876a8e97017c2604575837601c402b85670c1a16440ec402f80be02c405b89c5004a253401787528aa30aec1618030805f1df405b80b100c2017c28c894d005e06ec3c0402f811627343bc83c3063e02c407d8061125e16342ea856f0aa215d402b80cd00e201cc017874b071203743bd8777135e0b6409e82b904ea00224e6c51b11b20e243bb49c58faa25343bf49858462086a4c1c40512030b641aa477d816e02c402f84df09a61db44a6821a8ed702c44c1472180c2017c4b5416580be04ec0a0898481db0c3c02440d98036038401b402589be134c48d81170436018402f8519139a27144cc8165021e009405b876e804b05940878117123603ec28d89010efa02dc3ba80ed0e4206d400d808f00ae03642b380dd0c1a158c01b8185031600943b5490180d224024e7c1b503561ee2076c70701da1c82480c10f00c2017c28c806f00e61dec383855512021de2012c143004a05624e6c165021e272e05b877e9393018402f8519063a0c843ee87ef138f119426249c5864e130448349bf837a1ed2480c4930f011d3e12381d882cb246c3a68937022e1d0c0b2873b13321cf40da810f0e6e01bc07d80570ada17c42d4856b0bfa16dc2b3860d0ab61d3c3a885310472091c4e0873e8e9f018402f8519098a11944df843f0e8a1d3c165890093870ff41a049c181f6016402f8531047209140f349bf80c2017c28c84570989059608b891b09be134c0b2821a925f017c4898167125e1dba4dec327120d26ee2f885a88e0726d438149378a360c7c191874711b21d123c2c785126e1e8a0adc29f02b526e64dc8768935305144d449b984421ed24dbc111016516ee2d585ba936b06440bf49b3838a13024d8c78700ad26a60c781808e4f1c9c05a873e8efb02d44d4474b8efa1d2a394c0b50e5126be03780690ee21dac0238706935b00b40ac43c787a20d7c1f283c69357146408b81c30485269e02f89a6804b149428d800b0052009406c897b81b6043c07c42498466092247dc1bf03051e0626087808b4f18542d3471f8a4a146c06b88fb011e03e4019891b12f61c7c4d4c0bb0e6d269e02c81e6934b10e40af49a38102079a4d0c32b133f09e415c419785b60afa023c07d032e011a4cec9350eb5266e30185ae9333051c0e38182932f14244cac51f0c021854309477d817202fc39b474b8e9602dc3be499389821d4247ac35d074a0f4c47a45578aae172a4c8c4f10a1118160898935125a03ac008800b12720562301c6050c05263e2b78056931b1d7c48d874293171d044c4c91b0eb9172630a85c8930f0bec3e8498583061e9a4c1c4df09a6086a4c0c2510eb9)) (q (ReplayFast.packedGroup 6 0x79a224c3c30e0601c403487bd136a1c5a1dfc04707861f9c1df83c1137a041c3f080730aa211243d582210fa207340e1844d8f3624943de4449937a041c3f080730352015c2b785d50be61f9c0e48999037e1f443cd87bd0a6212d4486844d0892127c461455187861f8403980470fce26f408387070aa21eac0db80570ad617f42c4870d04421f44259c021041624d425980b70ef11c360db89130f3515464cc81830f36005409d814503761e2c02b801f0ace2474306843f0aa2252a383c3c30fc201cc02387e7137a041c19a82ab0e061eac0db80570ad617f42c48221011a244c3cd81fb0f8d1c0e02383c30fce26f4083899903061e6c09d81bb03290e2e038831d07151ad618a82770b7b0b1c15845739246249a262c43f0979122e03880690e1d0f9e0388323088a0e2a017c02f00ad0c1e4bf891c85ef24d43de40cb863201cc064c2c707ca0d02023c0c901960bdc023830703a20f9c3ea43078e9a0f9c3ea80b70efe24cc3e540478a360c1c02383c305ee12cc3e881d1016e1de449987c685ef032c06482f707ce248c3ea43e78a3208843d8899903960f9c0c1879f0fc604ec0a281b90f1a007c24589790fd1122e28c8073062a247402b843f0ad2131430783330a9a25bc3ee42f78786011c17b43fb83a2130217bc51b060e1f440fe87c6808f0f0c06485190442011c04589990396060c09d83e70fb20bdc19584c087cf072c0c180150a360cc417d42f78a321f643f0879b066601cc18c81b9098a091e21f891c808f08841e180c70192001428d8323048e011c19b8083065a0f9c3d5811b05ee01a400d806505fa00e40d489b0808f0c8c1e1851b060e1eac3f08999039601cc023424786460f0c28d8519048e0cdc19683e70f561dbc08d82f700de006c17e8945035213021f3c32d069f14640e584c0848f0c8c1e1851b048e0c1e1988962848f1de43d587e100de26640e5804783060b1c3cd814503721e2c02b801f005f15ac012c55d0061001628c805f00c20094002806900e600bc38287650aaa130449b402f805e017c030800500e6091c4b58069060e011c089834e805f0184017800500e6091c023811113321ea439e87b10f5a0e043d782d9133d0e162028354848f011c0898111005e26644808221048e1f52177c71b0aaa1fa209fc7d50fa61c4c1e1877082371ec438687ad078615543d54047800a01bc017804703f61dca023c00500de00bc4cc87030edd0016017802500c2017c28d8047000a1d8446c83e7126d0016023802f133203ec030805f000a0444089848b0236015c2b4856d0c1e17c42b985d3027e0f9c28d813f11b20bbc1a7c73f0e490bbe3d3895d0e7a1ec41c287b4827f1ea411087ce800b00bc4cc80050e42017c0308047091603bc0db88f8800b1c840178047023604fc4cc80fb00ae00140fd81190e7100162b685f10ba615a4307857301f6018402c851b0d6a033400287070ada17c42e985690c1e16f43d387a912ba1dbc3d887b505de14c417e83f107e60ff41fd87ad0f5e0b641a746b581f6146c35a87078e4a08843e788d90e0d1c9611087d68d6b1e9c3b787b10f6a14c409083f08ae315c402b413f808e00bc4cc813f02260234110808a89671d341e187468917122c0da81b70f9e0f9c3eb448b93321e9c3d483e70f8904fe09f848b13961d32245c13f0a360f0c24588d9091f25843bc448b808e257c3bb413f805e011c4cc808b02320884046411b80c2017c28d896b137a1f744e486b48187146c482408d8a361f3c3ea88d907861f42045c94f12b9011e24580470186023408e848e808f011c06187850e420094017899901f61c940458057023604fc077408b8186023401780fb0ad2183c2b980cd011612cc3a14725818600bc012811b03f61dcc05b80c300c2146c3a683c312c61d1a061c08d0e4200bc4cc81190f4e1f5c3be8706808f02340618047023a0444247c1130eda091e1c48742827f06dc4804047808e046401781fb0e71011e06e808d0f0a1c84123802f133203ec3d387d70eea06dc07080570e2615a4023860f0f12153409f408d80be091c118848b011a044426f84d311960852245c72100c2146c4b18936811b023401789990f0a03ec39087c500ae15b42f885d304421ed43d6876f09161ec429883fd07e1122e046802f13321e1407d87210f8a015c2b3860d0b86018428d87ad0ede0b1c3d883c307fa1eac19d83f785fa0bda076c2fd0675023601789990f0a03ec39087c500ae15b42f885d30ad2183c2b987a1126e261c3da87ab120e1dbc48b80ed0f6214c41e183f1019a123c24583f7011a0e1c46140ed805e266406e80df0e4a008c07649878e421e841108936930b016402f81e4926f00bc4cc8025125f25dc3b440ed80b203b248bc02f13321dbc01287590a4a1c3407a80e10f62146c28c85310786197a483c11112031cf41c487b08f8b06d44df47a180c2146c18282f68f0b1c8419283230fdd1db63ea81130efd1d060fd87ca896707ec3a04247848e12cc3dc81130232245a259c02f1332091c3d1802504421d6a1f3c519138d091e030805f0a321304123438b85962502123c02f133200841238025096626e4012802f048e00844cc86b30966018428d838b092608844b18762871703ec3b7875907ce044402b873d0f6215a42b6860f0be215cc2e983850712) (ReplayFast.packedGroup 6 0x18c10a88cb0e3d0f063a680b50e650e1e249873c8707015c476856681db01cc189803d0ed206f407689990eb2124424685930ece015c29885670ada18342f885c30ba603241f883f5070e0e0c46140ed807a1da4155851b09b6134c28c846f0eae113c3b383c1007a1da43ab844f055606f403983370626164c19a876700ae159c2b5860d0bfa170c2db80ec8197032c01e870b931a1d7c28d80050ccf036c04780b50e5504fe49880db011e199c03240cb8a32071406586f5027e130237ac03d000a01bc03480730ef61c640758764827f00f42c9833306620c4c09f81b501960714002851b0e161bd43b2891b01b61d24047870d816a1cc2385c03d000a146c383c7611236036c3a2808f0e0702d439646f5807a001428d83bf0ec6246c06d8747011e17ee05a872e827f032c09f89990bf5199e03e808101f117ee01e87590bd7246c39e851b000a036c0478954889316d42ad40cb865a032a09fc0cb027e071401e83310666199c2f585fb0b2606e4224413f80d201cc09f44498626071401e83bf0eca1124345c91b089517ae01e80050a361d842f587a88ccf00f4002851b0eae17ac3c845fb807a001428d87630f5617ae38880da8b270424086874d12361d9a2c2c5530d6915d628d85748ae7146c333403d807a146c34443f78a3614641fb45698a6212d22b1c0310a9b00040b344c580c6060c0bf813b030a2352259c97303661e4a1dfc0570ad617f42db8519077d113622687ed06561f7a24bc7ad06561ea2226c32d06661f6a225c3890e91112619687e8888f06fc03243fd80ae159c306855b0062000448e43f78a621a2a1e0c5310de90efe26286b485df25b422442eb83860efa13ac51b05f5075634884af0d29065e0e08064827f1c640b787ac819714644d9408b8a32022a062c05d00c60792045c1cf0981011e0d781b90f2500f628d8047007a022c46c87dd018a032c11087d50ae61fbc09f81b7064a050408dc44f1239032e034807305dd0316023803d0fde146c04588d90fba0c943d889990f3e06ec227811b01961f5408280c4823700f43d8808b00e2046c0df87c0818b031428d88d912821f72062c51b11b21f7416382f30fd1022e023803d0fde1f8c045807100d21f0438d80c502df06fc4da408b808e00f43f787e30642022c3ea80cb018904fe3a0879e8197001428c89990392058c3cf8183048606140dd813b048a059c2c685850baa18342b7859100ae075407e87c1126a1dfa045c047007a1fbc04589990189022e023803d0fde022c062c4930f61022e01e879f008e1fbc1908105037a015c04587c1037a023602b856b0bfa162448681850b260602045c5690c1e15342b3860d0ac600f40df89b502fe060c38d81850276006c259803705d60314004403d808e00140cb803d01160884046806f00d201cc09f81cd077e0082046c03d008e065c0458221089206dc4de81070a36015c2b3860d0ac6170c06580210f72023406487d302de04fa065c047137a00f40cb808b0442032c22440ed858e146c07640cb800a070417b8107036e031c06587d303f61f22065c1c100ae159c306857d0a36236400280cb07f903b62de827507ca03b417c416f83120ca41fb84b28117065c2238197000a0f040b7806f00e201a4039813f01160efe17b89350ef505be01e8047078211240db851b032e23644de810700ae15ac2fe8589077e112c22682f302dd11364de8107089206dc065c0570ace18342e180ca889711243cc89250f750efe02389bd020e00f41e08449036e015c2b585fd0b12146c0cb88d9000a0bdc22583ef020e06dc02b80c7077e1132225c16f0fb50efe2b3860d0afa00141df83fd8f9e112c49a83fd0eed113600285190f2e113412143bf8ade17542f981b7077d05be0db816f0f39112e28c87cf048624d412281250eed0f06110803c85ef0ca40428064807b011c01e82f713321e9c010820b126a256a17bc1970a360bdc1e08047007a11240cb80050a32046c22580d9036206ec1218793089b09443ca444b8a36060c00a82f905fa0bec194817f030a23644de810700ae159c306856309660c2c226444981de1f5a1e0c03d0a36065c46c83c10f4d111e28d82f6878325c439e81fd0f4900f60cb851b007a0bde03189628117122c2aa87be807b065c023851b023600f44cc808b05e60f041e189990f5a0b1c4de81070f8a015c2b785d50be6159c30685c30f6a14c425a8447089613342fd85f70bd60cf424e849682370014033807100d201cc08d806506521efc4da8718807b011c11880d90a36065c46c89bd020e015c2b3860d0ac60bdc298844902fe060c00a82fb05f20ca4063803c8967006c01d403d85fa061402b85670c1a158c28c803d089a0114332444d8e321c2c38a82c7089e2502224c531008e26f4083823101b2015c2b785d50be6022c3c883bf889e12d217bc51b0f6a05fc0c18185002a051417c878f05fa0c2c00f803b0e39065e1e18047137a041c3f38449032e1eac1df87d1039a070c17b844c877f0f0c3818197808e26f4083844903520f0c0df87bd00e226643cd87e703921f442988063077e12cc21f84431296065c3f244b380ae15bc2ea85f30969112602383c30fce26f408384490f5606dc38187d105ee015c2b585fd0b1212cc38642f780de01c417b87788e0708843d5455180ba))) (q (q (ReplayFast.packedGroup 6 0x144029803b007a001428d85190eae1d6c02a87590392090c0c18245002a131417d4055808e00f43ab851b00d223643b082e90042015402880530076136c26980b101de11bc4a4817b0cd2248449c854b0aaa0b1c3b240698076001428d806901b60044356851b00d2001406d800b0022246c023803b011a03bc12380c301d624e433581590e11030e010878309262592046c03b12360744045c94d1236008404580b702161dfa045c73702021d32034c04700420144029803b007a001428c87570eb601a40b181c903060614121813b121101a601e8763004200ec28c80690eb2074448a858d098212f42ea832d066610fc2dc87650d6a1d82010c03b011a032406180d90116008206cc0ed011a00ec06480cb0185032601d800500de01cc06482eb0895030e04680050a36036406d801305f6018c06140d9811a011c28d88d9007600f43ab87610eb606b405880ef064a113c47b8164811b00ec04680d912d200ec0fd8729007607ec01e898a81db001401d89350e3d036601d808d019707ec01e875c811b00ec26f84d3011a032448d844b1356094410b40c980e201bc01d803d133a1d4a046c03b000a146c26f84d30a3202340d482430192246c06d894d042e004412881830966256a064c03b000a14640d48243007a1d5c0d689810eb5023601d80050a36023406d80110d5a0324023803b019603bc1238325064212c44ae817b11ad032e064831312da00ea064c0470076023406181c903a2091c07785eb092624943cd40c3800a246c01d894d0e3d0236023803b046200f43ad87630eae0234189832105dd023601e803b00ae23dc2b5890b0eb1011e01d803d000a137c26985190386090c1288989042d00ee01e870b007600f4046804713320cd404585930a362364174803d000a032406185730ec201c406d801305f60be4189832905fa015c3ed85750ace0fdc30685c307ca0cfa064c51b000a032c06480db0896004c04782fb05f20c4c19482fd00ae159c30685c3027e0b1c19e40c9807a1d6c3b48071064a015c2b3860d0b8603243b540cb807a001448d875b0ed201c419280570ace18342e180c904ea004c05940c9807a1da4192875b00e20ca43b2876701920fda045c3310115011e01e85930a36023446c803d000a1c1c01d808d09be134c076804701620ba401e87690eb61d5c4a4832500e205943b5803d0ed20c94174894901961d5a058c3310ed50236058808d133201a428d800501b6023c48d83f5016202344cc80690a36001406d808f1236266417f408d807a164c01d80b101b2023428d800501b6023c48d83f50162036401d808d02de046c18f83210fdd046e4be851b000a036c047844b1236046c393416f85ee05ba046c03d0ed201a43ad87630eae0c842c9807101190c1e0c281d685ff0bfc4aa849312510bfe1c38750848f1ef43d184930f85046e0c2890c819700f403181830276164c48e40b18196022c226803b019602c448d80050a36036c04782ff0076032c08d80b112360014225851b01b6023c4b581cb0026011c4ab849105820fd40a08247063e0f02058c047007a1d5c01e834f0eb205043ad80710a32164c3b380b1060d046e065808b02350efe03f80f88237032c08d891b089a00ec225851b000a036c047896b03960efc1fa444d807a164a225c00500de01c4354848a877f0c74023851b000a036c047891b00ae15ac2fe85890bd6244c17fc73b016a1c8a08dc0cb007a1d8c045803b007a1d6c01e875712d6072c3ac8141063a06bc03885190b260c1a065c03b000a146c19980cb1236036c04784910076018c28d80050196036c0088183066a023c48d803d0b260cb408d8177087e115c17f4335939e1acc3d142ff891a1fac3f0838b0f7d046e28d80050076032c06d808f12360cb409f811b07e904fe386874882370c4c01d8047007a164c19686f500c60efa065c03d0b260cb437a83330626018c3ad87630eca1d840d783be807700f4002851b00761d7c333898c8077032c002851b007604fc4cc81c10236258c034413f8196137c26980ed027d0bde28d800501b6023c48d849312ad05be28d800501b6023c48d8918827f00f428c87690ece14c434a411b8a4a146c09f4069807a24ba01dc0050a36018c01d80691332046c2268497092605bc3ec832b0fc1046e03180cb1332046c48d800509be134c10a82ff05ee112c3f442ff80c6232c4ad82ff0926123a17fc92b0ea1046e01e80050eca1da417b897680d300f401d80630196001428d80690236246c06d8011011e060c17f816f91b20bdc3ed411b8eca0cac3b040698076018c01e800500d20bdc3b2868b0fd101a601e85930196036426f84d300d203b648d821a80d30c4c031803d0ed21d5c4bb816f03061c1409d8069023500ee03180cb007a001428d80ed0b2616dc4cc87c50076246c06d8011011e05dc2c2843f13321f1401e859300e60cdc189833508b20ad42fd80570ade17542f98919092615a42ba45fb8a321ed43d887b30a620b3c36445b7807a03b42c980cb01b2018c002851b0076246c06d8011011e060c17f858591b21246381874485ff255c48c849307e900ee039831300c600f428d87610ed223644bb8763135205bc0bf87550e0a061402b801f05fe1e1c01d448d80e60c4c2c283f58bf61d1a076c4df09a6032c076891b000a) (ReplayFast.packedGroup 6 0x9ec00b4765845216c23b1c53d0e851cf627a873c8ec30044009818300c60bea3afc09f03e11d7606082268eb7004c00780ae8eb3028c47a4757813e030407b46218a7e1882111c8e504451d560f888ef1321052e0a5814502dd1d4e04183548ea3053c306850c8d8b12bc36246eb895e1baa390c7210c0116c627485b08bb31764285474f855e11423a6c663014a1bb23a5c2710c0226423a4c23311cd187613886010c391d1e0df81e68e8b016c02c81830022034a3a1c4fb02351d06278856c8e7f2654286473d873215b219dc0730675105623984148e7701e40ec470f87b21c3a247c49b0c3d123603b848e80eb01d424645d589361752385c0950e150e3e1ec838e87970f2c181473984f60bd239bc44f0e191cd6097840e8bfb028c2fe4733875e030a0b5c44902d51ca627282168e1b1124386464787a6191a37ec49d09361b6a323c3e107be191a373c4f909ea13dc37e44698a06106c23442d18e520b42334c36101d5161e1eb88f2897b108c00b4357828e0d5a25dc4bb00c612f2175c2eb0b0d0e6e1ca839b07421b9a20ac4f3082a19a42844707889e1c1a2e1c0bb11090dbe1e9835d06dd10de21b84888803170c2004403880614ba398c30506a103c6078852e89bf02dc3fa426384c6137a392c5110e491cbe2ab850c8e5b13d4285460f8c1e1422395c2610a2d1ca616482c7059622e2393c1b31241096e12d85168e4b0b0c24442d185a20b3416788b485a322c416888b28e47106c0b747218b3607d206ac0cb01a91c7e11988f08e3b183c2864449800e000422441c989f60722064c4fd043a032238dc4a90a5d1c661a781ee8e2b1c5438bc0b70176209238ac849016a220a312c43d0c4916ce11685b28e27106c236470f81460e3a386c54b02d11c2e08a80b28e1304f4383c1bb02d10cee19d80250b891c16030805d026d1c0e0e3819303c91bd6085898e85130a2427345798af21432359c22d01ea03e404780da8d5b0cc414482f48d5315d4207468b8a7e046a334c60109ba10aa310c4ff027d132e2a388d2885f18841b984cb085e199e1a781f08c4317341fb81f28c3f105c21545fb899217ea2fac501047a17d230ec4f10a0d186e11684ab008a068a30cc28d053a005a30bc027009d03262a280c887ff170c1ff4615868e1042309c3df0ad9183e300859b03e1167e0f883f70c16142a1a7c34f0b3d16762ce81ee8c1b176c3004605882e10b22fec35b072a0dc22fdc3710bf307c42fbc3f70b9917d62a0811a88a7114c27345f384d20d3c21540e38bea17cc42580e3102517d62fa888e8b5316a41b745f5907e039440845f381be038440045f1838e051c0bb45ed8382240a2f5c027009516962d28222829305240a584e6801304f4004451584f214520f0c08104c207822f2c11300c90c26184852e8bc703ac17945dd849616b42edc59b03dd176630f85fe8baf176c28445d5882e10ba2e9c02d0989172e40480b90fe1171e041807b100d00a601480ae8b870f3c13945c1805a26922dfc02d002d16f629f813e8b6f1084140c50309cd07a6197828083c707a402d81e28b5f23842d745b3808a03e2136c23104d90e3e1ad838f06e116c62a2852e8b57023c069428185020aea2d4c3cd04e5168e1e883fe8b270d84076458d8a8e102a2c4c41f002d1616278850a811713ac0454583883e107400b458186c2032a2bdc4d7019515e64cd824a8aeb04b409380648ae70e4c2b6456f932a141a2b6c9950a1509b608e826c8ad70c84226456980f601922b3c00b02b1155613c82d505711526013804888930ac422480308a770cb425f4539822a0254069453781a6035c04e80ca8a530794031835088c3156c018445b810a0792142c45b08c2139a141c2850506139a133c27d0549097e133825f0a5d147e39a81668a2f02140f3451585ae0aea289c11900c9137e12d852e89a707140f244cd8386268a262c27d055112ce106820709cd12c619582b8892f10e4288848884ab0954297430f86660afa0d0c33300c906760d0852d033909fe0ff84e680ff01fc187804a84fb09fc13e84e685bb14f4466421985ba0afa108c21109b20862248c93d05610f9e0d683e6891f0c644e1448d835e1d3a245c3170b7909c630a8270889b18343c040098c1a0022225c60d0bd910f62d985b087ef16cc2d143f58b6615ea1e7c5d90bad0f362ec85ca879717642e043c18bb215e21c3c5f70bc50df62fb85be869f17dc2ee42398c4208e219fc5ab0be90cd62d585c685ff17542f942f98baa179217bc5d50b050bbe2f885d285d7183c2c042758c3a147a139c61b0a3d09c6309851e84d3186428f42478c2e147a11cc5f9099900262a48008839313a446f416f89d610f20b2c5190a7104fe28c85368237146429d40ef89d2144a076c4ed06f903ae28d83cc81b3146c1e740cb8a360f2a064c4e90a29030e274851681630a04467408d8a7e14ba045c4a70a5d01b6041835080d309c4294826880af069403e81e680ab0634036890e80a7015c2b685f10b5208e2028c0610e95011e2b68056807b021401dc32b00c900860e281e6800b00ec01080050a3207340fd824313321494290803d008e09cc075893900a219ac302870880a3008401d87b7008f03b401ec03b0196008601d80050a3601a4010891b01b6004c17d80630115008603480470042)) (q (ReplayFast.packedGroup 6 0x15f42b281390112006c01c8037094a10343348873071a0ebc179886f063e0352044c0dd048a01ac00483f309da047402a80fd024a15f409c857f0aca24ec161800500661eac2a3801b059200e401b840d0cd20ebc17980b701c6081c08c80e10166022406640e3894a03f4418882b0646035206ec24500d600241f984ed00aa03f4092857d0586268401987ab0cd2037417980e301c20ab422682370bea197a070c2cb11020f0c43c40dd848a01ac00483f301fa04942bf85650afa001408e80330f56151c276840d0cd20e341d782f301ba21ac43b801b063a00dc226818500d10376122806b01fa04942be800506461134179824500d603f4092857d027215fc2b2801b007200dc0c284a500d221a406ac3c3060219743a083f080d306a40d781b9036a01a4073885706ae216a034c11d08b601a202ac2c313420014035824507e6210400d82cb108e21140808323024a15fc2be8565089a00dc0c28553040e20fc0dc81b5106e0d5c41c4009823a151c206876d00120b0c06a89a100aa038400280e509da0ddc06e88410596211c2a98207823202cc0fe820b040e083411d800b00261e5c1a18433054d03fe08080ff1061037606e80d6896322041c4887481af045c06b84978196083e182869a81ab151c08e803480ab04742a3803500aa0394070871680ab151c08e840d09da1db400483af06f60b0c4d080550e16037407280d5041e10de05b8828841f0b2c0f9c0b71065038e43382cb10d90356392829f05861f5c34d853680ab038400282c301ca00cc08e8245108a038c420810106460b2c42380d501ce20ec02a84971069039e21b826281ab06bc0dc81b5107620dc41c80850e06098a004c547023a002401ac37b0819002607284ed000a1ce4076838d075a0ebc00484cb006a0a7c34c81f30d8500d607287c3006900263b6873901da0eb41c6806b01ca038427686c70012039c18680e501c203742a987d70d360352073c30d0932039400280e701c2002c00982a7086a154c04d84e709de15b2004c30d000a1c2c2f188430fae02cc00580130112025c15384b1087610d4420883509ce09dc004820f106d1f5e02c806106a11ce608e854706ee1032363c6c70d7b0ebc475469b86521ce201ac69b006a1af23b6c11d0a8e103a38bc7170e1620f22a9c0b7104507660d581d8800f154c15880071239131e3b680ca885b1f5c263842c8faf183428445fb814a0f842fd45a387ca168a3eac09f01d909ee016827a8fa7127433f47d1821e034a3e7c4590a291f2623085ac8bef07c42fb838e8f8f08c408d47c580e200c23e1c4f50b3d1896312879e89230c9409e849088c3169c11243c7818e0f1a004c01f001211823e0c5c911b91efe0a4818288cb11943c7473b83621cea39ac5470e691d0e29e87428f4f12a43d347bd837a2702248c44f09221c1a123c3d5048d1e1629f840e8bfb1e142fe40ad8056236c056474389f604fc0e887428f77236c05747b9875a10323dbc4ff097205923dac02b0549161e2c385778aee07c23d9c0a10b3d0bc617880ca8b5f16bc3cf47b190c602d444447af834e06940ee81828f5b016c4b3441d82de1074152435d87a60d72231c46309cd1eae115812f01f11ea6281846c8e7b0f6c39e47a7883e05540b7414b8296060a3d2c7a5113e20740c588968f4b1e940c3818d10311e9640a818911251bb6119822481a3034437647a3837e05fa2b3c0110acd170e2e1884f016e20ba2e1c0b50b851e860e681768f3f08cc125479d86d203ac0688016819f033c075479b89ae1dda3ccc5030f22139a1d3c3db074d1e5e10b87958132139a121c05b00b2090a3c9c8a51136061c451479183d61e4203fc02700fd1e460f680168f1f073c0bb453389e214ca3c6c363002e029c076478b808a0c42057c02b015d0246048809309cd1e2608982428e33034407546b38aea019401f86b28ddb0da407546138726184a343c36705e90e561ca86868d7f0e543764687873e1afa1fac15107e911de23b86768c2b140c23544bd8dc60f5436743498a860ecc30a434386920d0c03241f382a207ca216c7190859108621084bc8bb313c42ec45d58e32175219ec079067919f633e83d50d0d1aae24f849b0d551e1e0a886058e3218122d7c5af03e110be0a8842e8f0b028c2fc402381e603d401180ae8a6714cc28543a786720e9a3c1c3df0db11e063be802701ed1dfe1ed86ce8da30e943b9457389ea15ca366c6d10d991df607980f700f6012a370c00d002a0a92366c6cd07b60f4436546cd8d9a0f54370428189d6106c140477b8b9a0fdc0f7472f8e5e0dca34fc29f0e71100624e849f0d3d0e9e1d384008ef305cc3bbc46d08d60ccc15c42898a7a0a221fac60d132109d61fa82748c5b140c211c42309cd07ce0f985d48c3f0f8c31645d78936175c30f4775894609c21b8c0a306e1177608e85dc86bb0d742d446d187a60f7c1ec86d08ee7028c2fd4771871a0b9a3b7c38910151d3e1578475073a142c303838708a1195620c84af0e9d16260b782a10b1110060918400851313ec09f4287850e0a221e5c419095e1252139c3cb04e519261a786490c8a0f6c32a464987ba0f8c366434f87be0f641f0864883e70d3c0f9476d8652102a2fdc5fb0b3d1dae47785068ed30ca417a47678a02046a1ffc3e907fd1c86390850a84f7) (ReplayFast.packedGroup 6 0x6d42b88335131e0bfc48f8333101e10fc160880d08b205b43fc42c1859e0d041f484b4857f1f3c40642b185ae203212dc54d0f890886085880a820f02542aa85ca812b096c083880f03961fec0e88801012a08843f94107812a1fcc12d81070ffa070c40081bf0c25041e2b2807110160c9c08381b504b6018c00982b11006113c2a742b185820ae421f82c307f9041e04a87f3020e202a12dc25b058a200212dc0950fe600440c186128433117c23384e68417171c26f41b5841606a400881830ff606d42df420f88ba118a105c7f903661fec0d4871083fb04340fe88008373042c0838478836f02cc3f84015802a0b0418082bd101e06e43fc82d7028e1fec0db81430fee202c039880d003e08640dec10b021a082a0dcc13b05ae20340b4c443037605a42c78335067e0ac20c7c483006a2032088c1c50bea079a087c31b037a250a082c801020304243f8810508e503ee00380b2817f06fc0c74077838a25d203ac493041d017e02f810d020220043fa82510999017e1638073064a06dc226855b00be01d422787f90bda1fdc00f803080eb06dc1928073058e250202fc073058e10fc4a04047830e2432003c05f000e201c023880300c20b342c4405f800e201c2be8007100e01cc02f810f0ff203ec1e183fc80bf10fc023880300c20afc05f804705aa200a023c007100e043c3fc83170ede1fc408c81111002202c3fa81b900ee0b1c023837f10121c3422282e31019011e08787f90ede1fc408c88010372001c40381110fea01dc16383170e1a113c407876f0fe2043c3fc811900c2017c21f8445098620343b18486800f0cf418f87f102221fd4037880b021e1fe40dc8007101a03ec03087010dfe011c05f880f0ffe15544018323089a164412d80750ff9096e17287d700c201641aa805f04b6134c2558402863f001c406806100b202fc05b82e5061f0e143fa418f831e116a003c00700de1fd408887f110160e24401806100b2260c05f4007863e043c3fc80fb061e200c22282cb000e0f0e0dc833d87862002187c10f0ff20c7c07d833d008e203c1e188010372153c21f830e8787044c08c85970fe90cf616c80be863f202c1918803063e20142c580be84330b3c10c410f87d6043a177c45902ed043e0878047101d043e3f8810f08ca1dbc401410f8b2e051c3fd87f5021e044c3f982211001086618c802e808f011c05fc8090b9602fc08887f4808f011c10c87f4808f13bc19e880d016e1fc43ff851100de03ec08c8801037a045402382ef101614c4171880b0fe603ec03083bb07720fcc33483f10786258c402421989de0cf4406805f0222044c3f8880b10021ffc10c807100e61ff43958806843306f429880fb00c215c419f8389096a200c21f8218867b178c3fa81110b960cf43ff45e3817e1ffc19e880889df0c9c405433d86420cf43fc85e309dd0c86192831b0642200c40388050b170b64058433d888603ec2c587f102221fd4037833d05860b2c16788031342201a2c5c1bb01f602dc3fa8113101620040b6854f0b1601c44dd87bd0ff9178e05b87f50ffe016402f862300e2178a311c113100206f44058531064e043c3f980fb0ae20cfc25a843f0be2184e11087fa8bdf0b941c245e391921ff22e0c1430b810fb60c781e4856306ec189832b065e12d44058807100a0b3c03982b107da0d022dfc423100105ae165844502d508061008597816e1fc20ebc1ab030e075a04bc0970f2916262aa88088aff108c3fc457d8632202a2b2c7ff04021fe22a9c27d0b7d13be10087f088f31fc4239c70b0fe508d611a834088ab171c163801f08a5094612887fe88a701cc018407980f20d02225c109086f1fc41f5c2010ffd08d6163848b046a0fac405442383f61ffa107c20f10090e0e03c81bb019b0b1c066433d8886108a162c1fd0ffd0ac618a83fc84e702c4402420b9002082c3f84235836201e418b857107060cd41a083db04ee12741394025886e1cec21b8441058a06c403c831703ae009415885b9127e0be417f85c508f211ec25a833d06820f6c3ba8623128608d41f688f0804b06c403c843703ae11041628317004a17142f78943067a0d0425a849f07b60fac27b82350ab100960018079058a009221bc441058a06c403c83170b22165c2258335096a0d041f4880a88671154229442d8142028c31b442383760ff2180c33305810bce04d80d2855b130423442a789ea184a11bc0a111a1089e0c5818910a9083625588c6840f129c2c441d9893a0f8c13841398a3213fc2114125834a111c0d3408d8a320232024c1a500fa0122070c4a301c103fe097840c81fb140c10d40ef82f6089a073c4ed118d039627680e38426085c08c8797016503860a8842c81bb12a40b740d780e2076206ac08f012603aa066c3250e6d022608d84ba80d7072c0c140698816020c20640558a860ebc07740358d261a3c2398690801304742a38035001100e611580f4801302ec08e85470012103a01bc87d058e21d2004c547001200cc3d5811d006e10341d68642806f047401987ab0012151c1f984ed00721c2c20683af06ee03fc02a82cb00361c2c161800500d60914092857f0afa159401b8185016e20c419180d7089a209c034883280ab1c2c16189a1086d00e616189a1023a01ac01987ab0012151c12283f309da015407e81250afe)))) (q (q (q (ReplayFast.packedGroup 6 0xafa00cc1430aa5005610c8002800f03ec3f888010212000c033805d0b9602dc3fa85c70aaa200c16381468007001c00c8015100600f400187f9035a01c413c89430062005440182bd087e0092018c03d00061fe416181b6804b006401e80030ff206b4038854e803303ec2e580fb0fe20c4c00a880310160c6440382d9016e0c3a00ac015000f025400380b304421fc200ac03d00061fe40d68071002a203c22783250a9d005600a8807007a000c3fc810707ce202a00ac2ab007a000c3fc8007070606ac40780150ff6072c032401580061fe401e8383101e0aac0d580151002074400c82210a261fc200cc0030ff2050418b803d035a01c40ca401580061fe40a08317007a06b403881010329000e01e80710006073c0e3880f0ff6011c403801510060b1c01280310076203200ac00300c61f3c00a8047100e20341678676802b000c0e7880f007a011c40381c70ff6073440081a900e20b0c01887f705860c6c03880150286025400c8017051a057a018c01f0062157c2ca81d6808f000c0e387fb039e01d4407403b8b821fda00ac44b005d000e0038003100e1f34402803b002a200a01dc003100e001c01d40159016000c403803d002a0b2c16481071012203c0de81b100e215ac2c88007040206c44a98950802b0c740018807007a01c400a8107101e06c40de8941005e10fc00f89030fed005601e800700ca0cb44078441036206e41c54003800e000c0328015058a0bba00ac80d059e005440182b50ced005621f8313059e00f40388007004a203c198880b100a1ad42dc893f0b2a171403c848d07e61fd409b824501ae076c3fd818506ad000e01e80151006011c21f8457101e06c402f807100a60064001801f09161fdc2dc843902861654183815c80bf0c5c16380710ab615842da83350469011e01e800702ee011c032401588b2005201ec7fd00de203402f8077100e00f43fc81c108b205b201ec077100e01cc3fe805f007a001c3ff80cd088e02fc18983330fee202c407813d0e1206ec48f8105123903363ff8077100e01cc3fe803d000e1fec0d9872712b2247c06680650626263c405810583fa1bd43f840cd80e607140e1880f1002041408740bf859a1ff203bc7fd000e01bc406805f0656111c3fd82db020e203c249827280bf01bc406805f017e03341708351061a01da066c06f101a02fc02f80cd100a0b8439840cd80de02fc083880f03ce06fc16040bf900e017c00381970ff2200c05f880f038a019205fc1bb00e6033203bc7010dfe02fa02fc03d10061c0437f8077100e017c26980210662201435a85bb0ac2014c00f87f7033202fa02fc313100600f403b880700e60b1c2a5844900c61c0437f880f0e0e1fe4405805f0ff61c0c0f380bf84c61ffa03bc06f007a018c4068701020e145c194880f03ca202c402822900ee007c3fb82e1087206642d8848880ef145c15d87f900ee1fdc05f82c080ef1c241758277030a1c0409e849102a60b0c212848909261d940c987fa80a70b1c229403d807a008440780770ff2113c401843f022223fa01ec0770ff210fc037880d007a134c0f2880f00c6113c28a8802807b01bc4068053007a0b5c401411180de0ac201ec05300de01dc3fc81dd007a10fc227880f02d204440c74169900e0b0c0c2806f101a109408684390fed014e03780770ff2077421f880d090e014c401844f101e044612887630975043609e801f08a6054c17b855e80a701bc21f80770ff200f4403800703d201940298333101d014e4058805062a01cc12281bb04a22004298810d00a500f60038107101e113c01e880280ef10fc037880d038217b42f88077100e145c0f28229034a12a4242818f05ca23aa03bc43f0be21fec0038077101e070403281691006017c4054077822212ea037c06f087e01dc3fc825b05de05a60e0816d036901de0378007088611144078803038a0682037c077101e001c0b587f9037605a4032806f0386200407d87f10b960424190854e82d705ac0038197056e0bbe1778802856f0c4c04a82b7056a202c17c801902e6005a17cc1c1000e00f440382cf00e6114c2af856105f20cd423d83410a0a0fcc1fc83bb101105ae003816b0ff207041778803007a05b440342ef90160aee1c4843682d701dc40781bb02d201bc15d8803064a05aa15dc0fb0b9609e416a82ba82d306ec189806f02d6200c0b481410ff626a409e87f682d70b2c3864077800e0714032800700ee201c19888050666200c35a85b9123e0c4c03981c502d61fe41f587f10ffe232c26f42cd837e0fb20d5c8030ff206b4039831310160b1c0dc8147931e113448f855b0ac5011e40580730626050c0a387f70ff606ac0de8046858b0ccc197880f100a05dc0a382c189261fea0b6c80b063201cc2f687f7003e005440682cf0062158419a827906820fe40b68808802b0054177425b800e065c10cc08104031fd410087fe836f06b42ae895904b5041e40681070fea025400380b7036d041e10c810710110866041832d0bdd041e04a8007071a02cc2e5406f80de03ee04a80fa80df01bc3fa80710ffa01cc40380070ffe09844a885ca80ef021403b4095820e200c04a876f0fe106d619588068137026c04e8218820f02543f8801310160e04404810702db0b5415e4107820e202c04a87f10626042c195880700e6) (ReplayFast.packedGroup 6 0x5cc0e1840102ea05f437280050f32005c04c80910d9a026c1ac856702de14b43c08617058a00f40f081b2839700d423881cb0f4e07e4104c291000a0c1a0fcc03508e2140c2758505076a001412a875b04f209f438981f9041200f212ac505076a0e6c2388035039612a4002841b01ba055c3d3850309d6005c3c887990122070c04c803d043e08a416282650a5d072e01a841b0a0611c40e5825511fa0ab6002877702e60c1a12ac41b0a0611c40b7852303cb0a8c14887790591072e01a841b0a0611c40e588fd0eee05cc4d641cb874214141dd80350836140c275847102de148c25382ef04aa072c13c827d03f21c4a0e5c03508e2106c0b785230932140c15687770396018c02e835703f2009c0f2828106b206ca12ac471083605bc25388db0f760c3c234805104a90c3e238841b02de129c46d87bb04f20ab40308255816600f2126c24d04a90c1e20d82a305910ab620d85030eee0ae40ba82ac86031d0401741b38e821e942d486a4817b00d42828471060202f41838471083603740ab87a70602140c27581b3069a0d5414f828f0106005c1de839b000a024404b85c2817b11c401a8301017a0c1e14a83530f5a0b4c234430186560cb423440bd88e20d342538723083600b40ac82190f5a02f2017c685005e18c217fc3d707c61b4a177c2ef07b21dfa177c2ef0d010be627184d505ef085c10a81cf0f410bce280824102350a2e145878c85df0f643c142eb87aa194a172c173043223040a642db89da146c1b084e6859313b41b18798858b17442e14237872619d2015c02b01d907361ef86d0827b0ba42c04075865601d201ac68f0a0a073409e80348233046404b413d917a18042cd85ff074213d411b8683075a04f211cc3ef0e3d04f62cf82c5027908de1ad80a30e5a18042e48372827b07bc2138238806b141401a8505039a1a3c09e83a10d1a0f7427a80a1046e10a4390413d8d1e1a34317813d010e1a0c16486950732025421482da859314642a082c909320b6e39e82930cfd04f634683990ce622f40918609079e168c34482db027a1a0a16dc0870d190b663c2868b04820d1209ec4ed0a360d84087829b051604f400b42d7846614ca160c50308d61ea415a84c0857f0b0415f863e859b011407a4203874a080a00ac547025e00520a4c14903010b2627688c4858b0d643ea40898112059200cc62109fe0062160c3d707c61ada15fc3d50c790aee15d83e307ba1ae215dc64107b618f215bc59301da0d94159c97b01ed071611f81c4849f08b4127405780ae067a0d0c4e109ca0682158c6a90aea0efc03240878e1e155c04342ab89ea265a154c07d00990a0e075868701b109fe2bd85bc84ef0f842fe4275896220ca139c53701b109ae1ef85fc80d308d403484d7098d096e2d484c90ad909462558764849f12ac02281a4848b13ec1d78235803216f2113c53f081908860408746843305cc30a4097812e02ca105c5470456251a101c0a30b3d080627584a9099507f625480e683d308b402284ab034d076e1bd80ae83af02743be41cf883e050c0b741cd8d2611dc34741cb85520a942538722837706ec32b41c79332068a0e1c51b0385071629f87b68387139c0dec36906ce005a04dc2b30136005a0ddc64707c61b3a0dcc6450c9e191c2b941b7893a193200cc53f0d16103400c840a811b02341dd4189831219341ee86d8836b045c17941b380b201841aa41b18c1a141a0d7c227000106b63c8827e835708b433141a98a021a2a0d0c07508dd06763b581f0833311fc3914195893a1b3a0c9c5ad0f8e23a20c7c7c90495062e050863a82d713d430740a5814a05aa05fc3e104ea02fa0c4c3db0c3d061e42880b5110d05b60f68618819b03342c2416b8aee02fa0b4c14f0e91059e35680ca82bf037c3cf415d8466176200cc083003104f6008813c8277138409d40ff8a8e03fa0a9c5050dcd01de29f8076822b0454488414783da1e5a0a0c2290f5d04fe27a874e827b002c3ce413b86ce1e6a09bc49f0f0d04461d08394821f07ac316407b80f61522084c24f04b214ba083c4d70e5104161d785430815040e0b9814c82030ebc07640fb8956039a06bc4eb0e3500661968018819b266c3cf406980d20d4420540bf814a0f8407440bd865a0d5205cc06b033902563068584810f0e643964079846614d203bc4ff096e04fa03ac283057101ce27f811a80e308b4079400f8026003c055406f8146028432b4007800e207c40b81871035017e050866280a7149c296826a808f1bc41f486f6807b1ec405c80bd104900ee26b84e5042900c60d98102805f0f8405285f906e90096255878a803f138c26a8212803307442f24015845609ba003c0071142062c44c4007831a062444a4003871221ea000c0fb0fe2137c00180810ffa00040d78801035a15fa000c0010afa0062000c0010ff2108c003400180021fdc09e851f00021fdc00f80fb0fe2000c02e85cb016e1fd42e3805300290006000891f000603ec3f880670dea202a000c00301f61fc405b87f50b8e00942ad802d02ce025409d8001002e014c13c8802804b03ec3f8800300ce088422640158aaa200a003c801000e1fe400a801981f61fc41058002802b03ec3f881090006019c226855b00ba025438086ff066e005404387ff03f2080c00c87f7003e11540178803059e)) (q (ReplayFast.packedGroup 6 0x3c0e041e585761cfa00ec401005e096c00e417182e20b1c36782470dc505c61b786d503ca1a9a02bc5f102e2015a02dc14100b6060a0f9c1f30d61018604b870b00c20bd406c42c98a2e0f24012414d89ce05341b140598686013e11f868a809b013c026800b00b10b16162867c858f1b3c25286a0858b0f441ed867a8583126c37d42bf8e8612fa15ac3af05b901a61dc806880b3016406942b3835e214a0f9c6ef03e60b5a156c3a10d7d012e159804b00b2036a0f9c6eb0ddd0126024819e8187150c06140b7912202dc44541b9837221fa0c3c187017607ca13ec49b0d1d007630e86848037007400d800084a70214294400980122242089c113115a0b1c454404784a6011a13dc6c50d91011e37c83ef008d094e1f28046848705cc07242418a0208d201ec03d097908de15f84f50486090411b865507ae1942121c3d507c6197c32a865884830bfc32542378dae1adc32a86d2844308841f183d50c71088631a83d70d3908660e585010b7a09cc19882f50506004c06942178a0216f210ac5b708421e620a2c1e90c3600940a2827b01a21d820afc6ed02be07c20bbc51d02ed081e1ce86ba840b16cc0fcc1e90442093a0f2c4a507be096a0f0c49d0c69075e14782068263136409841cd8a8e238a049c3790125072e29f82f2838f069c47d81a48383160417a80610b5619a2098c4e5026203aa0ddc4e704fa0de43da41b9816a22320dac3b7115d00e609787ab011e00e2048c52309ce02440eb403d87a600f20d9c0770a7e188425c86a882fb127436a41778c8e05dc1f183d70d9505de32382eb037105b628d80d682cf0e64346402f805e08da0acc22d095207a40d38043083903c626a80f082871aec1f18642826704cc32683d50cb504ce1f183d70da904c60da868a82270b3c16588a680f7009c3d54035800a0142017c3e10431007e00f8035053200d401785190a02007c03d841b08e20792078c4e102ce16f2043c22d01ad00b62f880f0803f00bc00f8087005a01ec0a78177046208fc11e86730a02177416c402d88e200d428284eb005e007c0bb823d005a021c20d823f048201dc0a187a70a021464099816d03860a543598131029e044c2ce83a50329044e0988112826711c420d84a90f4e01942758133040a09f40e1826705f60d0c02083108287140428c88fd02b21e440a1821f01c505de01785010d16021a016c02d003d04c632381ba822716743bd803b91ba065200fc02f0a02146401a84eb0a0a00ec03d8295003e08c411e823f048219cc0898345043e0a741468791026210d427380e30f4200441b587850b7a047425f824b066203642d680c108c104c601a802f00f611c414a8255053a0a343c887d30a0205bc17b84e10e1603ac341835d039a19ea089c7d3013b0bbc2b98682803f00ec0178501003e149c044401f807600bc28080350a0a11c40b7841f013a087c043801f0a7e044a04ec5f5005d00ee2388035005e140428c84eb08361c8c06e84990a5a129c01d829d051a1e643c882e50c3206f4048809d0f02095409841658bea087a098c1310376051e27a856c8263191c12d403b806a11c439184a70836037401786e1026208fc01d413388361c4c13c8776826300d42388723094e1b84293841b01ba00bc3db803b82fa11c401a841b01ba1c8c01d84a70a0a0ee408887bb10be028c34141198a020222089c78f02c9026624e86dc80ff0a4418340518a8e2312017c035005e05dc01780350836140c238829905220ab201ec3df0da900ee0bd866a805f00bc03d8035052a1f4c12a81b2805f095401d8035005e126414a81b2805f00bc01a803b09d611c40288505007a087c2a3807f012b0014265407f805a140c0ac81cf0e260b4c16a840a807b00bc01a803b005a01fc30c8159000a00d404a828d0f22106c281805109d61e640488099042a00f408984070a5e132c11682430265025601a828d000a00d420d850309d61e6404880990e2901fe146802d0f22106c28184eb08e2073c1098217000a046201dc02f03c2053c04a402f806a106c281805109d6141423887230932148c253803b043e071c14e828d0f321e44049807f028e094c0948131012e03f40b98175037a0d14032802f056a1dc20a3c1f905be0b02049c093015d01fe20d80dd0f5604bc03f82c0807700d42388723094e14b4291849908360374281805109d6070414e828d0f321e440e581c30c3217440a3809d013205d43c0803b005e0e340fc81130f120d142c6402f805e0c0427886470f6618aa160c7230a4e103a0e0c035094e07840e0425587261a0a11bc67907c618aa10cc3df0c5107e639185270819071e0e381e1846e0e8c34141cb8a0605cc10c82c103a2084a0e3c03508e21c8c25381c1893206ce33f86950d060f7c3a0405180a200d403d8299010d05de14c807a810f1a340438682812b025434a405b80b61522078c1770382067a05ec68d07b21a0a04dc49f0cd501ee33b84750d21014601a81cb053200d4275841b017a072c14e828d0f2214141db800508e20b9c15a807b0a0611ac281805107f6025c07e407b806a13ac0e5829d08360a343728505076e00143cc8791052a140c0b980170386024404c809b095200f410f8229058a098413281c701e201ea04dc035017a072c28283b708e20b9c14a8503083613ac14e828d0f22) (ReplayFast.packedGroup 6 0x4a02dc21703521e1411f853a80af015c14c802f803e054c28486070c060e1c02d8153005e017424e82470ded017624e82470d821954379405b800e141400f805700b60dec1bb800901a2033c0598487043e219405a888a80b70e842828007003e012a02bc3a100b500b625481850586109417182e1043e226c455810d113a015c016405b800e07cc0a98202809b0e84003801f0a0a0ee4025402f8dbe1aec32a86dc8027100401e873e80130e84004801f03120024009801f0432040a004c009005e026427987b3036d012e243821f115d004e00482990012004c017801f02a6265c1ce8142805f0a6424e82068027002414c80130dbe004c004801f0a1a18042f3802f0e8204cc36e813d079500be0098099083212bc09f86ba8027007c286860100260764332401382a6007c2868607070e12743a083e3028619543304009803e14140098009005e0654155402f805e1922004c013072614140258009028d012e1a7802f843205da011c7c10c01004e0098153003e001c284860b087a18042d3859b0dde1ac40af865680270e4c009800702a6007c28486010b4e1bbc3588657019a1bb406f8754801f0024007401382a6007c28486010b9200bc46e40098a3a02b2003c007001208ac009841b08fe0a740cc850301ba008c0b1807b00770a34275879101221862011c523051a140c20d822b09d61e643c8809301221e04025861900c205cc10d4013800e0a6400480070046004c3728009004600ec003805b002608ac12c816d003e0132009c4a909d603fc02884db0025016e0048023007608ec11884a90456001c0cf817902960b8c07f86e5003e088c286403b8076150408c403b8012008c25480710dca008c00484a900e20bbc00f850d0c02172401d404d8a1a18042e482ef02fa1cfa011c1590012007c282804d0a0a04bc15681530456141c30085a700b600f406880230182080c07786a0809b0e6c177804388021cfa01dc153007615ba004c007053200243728009003e003c3248773032900261d0800705320022009c2e301b900262a380430452001406b4007874217d4004822b000e141402e809500260a8c148804d032201f400880a880fb070400b80dd00f6121a026c4a903ba069407e84870295004e2828009012a0174003801f069a0314009807d0bd5004e4c2804d01b60044005801301530eec3c6404d8f4608ac07b80050152029c2c1804c818b031414880f8809b0524026409589d60394254809481cb002400382530e690176004801f00ba0394177873f00ba002407282ef01590396254807189d600d202ec401003e017400385050012094c2a3812f07721042004c007001201c40ef854901ca03f62548229034a140c27582a305221e444cc80050211039603884a90452001c0ef8549034a07743708182815b1b440ca40718086002420d80070f4601ec1044009800e141400484a90452077c0ee84870a9201c2004c1590a0a00241a68401003e079424380ac8013039407e81530802001c154801f0a0a0314243800904ae02040948197042214e433481330add002600f800881fb151c003826104a6103a07cc2f50b0103960038505008612a411481dd05a6121c038c14b0349016e20082ce8087100400f800f805e1cfa003c4eb000e106c281800f0456016c254819f034e010c035829113321e4403880f9000a039207cc265000a07f2038c50305b600140728503049a06ec07e811500e101ae28186e1054a09e44cc806b08dd016e003814d000e10040078503003e13ac02d805d85de1cfa02dc8db0456082c0978015004607dc057892d01f2009c133400f800e106c00784a90452067c0d3854900b60a444cc85f50a0601743d682b908dd016e370805a801f001c007814d800a106c2758053029301ec03f410382661cfa007c5f5001d01ee0f5810280a7140c1ab817f1182052403181a0801f1b8430b81810425001e282807b000e08ac00784a9034e010c14884a90456121c3d381b90f1a151c1dd400f82b2001c282807b001e0d3400f804d890e12ec14883bb057a22ec168827a801f08ac2a3820b002a07dc0ff81fb02c6121c0dc852309d60a8c21a814c800f141400384a904520b2c0cf40078bea100403d8153001e007c2828487000e04cc30e8694800f007c1b080eb0a720134131805302c6001c3d98626801f003c0acc541047a0462007c505090e100400f800f069a0794056c3bb11fe0b42007c505090e01ec00f84eb02a602b4296852504ba05bc30b84e109aa05240038159001e03ac29c8186815b007c0a985070c0e0e1c20080ad0a0a121c2a3807b0372148c00f84eb06c203ac148804d086a0a8c0d6826f0fa200440c080070cd506e6275816f09b614ba0acc221132e1ecc0f040ad82a608dc4cb407b8a0a02b403d848702b101ee03d80ad0456007c28283bd090e236c05781b90e161e02169c487004e1072167c1530add0b2e24387a700b5098e17c816e80f713ac46d80ad0456082c0978015004607dc0ff80af125a01ec13340ad8dc202b4254822900b6067a056c01f0a0a1b840c08617015a121c00383b9085a21fa109c5050772007c3d2842d0eaa19b2084c10904c6084a163c1bd0e310aee1ed874a84b71a341ed867e82fb06541b7817c838312a420f8583008605020c4c1890e7d00260048820801f))) (q (q (ReplayFast.packedGroup 6 0xf2406985390e8a0a04008800b0002009c219828504e900063558161000218cc05f8696800700e40178035001a013c31084b90a7e01cc03b85f50a36013407580c1022e01941a1805b0f0a04742b4874d000601ec11781630022002c04581610cc6000405286a2800700e4026853f009e188425c807301d6045c1a180770f0a15a4017800d0e9a019403382fd026200d427f843f07e6146c03d85390e8a009c0058281050a083c26282c30006006c439882910ba216418c810b0061006e18b801b0675000e438800310590136006804f0032005e02683b900720da40278347052e1e144db8016809b00340b24039843200be02781b3005e139424b402f809e06cc0178039009e06cc01a8621097214fc039807709fe146c141806b022e14ac1584039809e00642c0800d0366188425c853f00e6036408b8345077100d602780d503b6006200bc04d020d003628d804f09fe188403b84e9048a00641d984b90396019402d80350ad200e40988219002e017426285d30019017602784ff00ee00d401c853f0432072c13984e90bea146c1178308806b013c00c805d0c42115c28881cb0a3613a427f84b90f0a0d0c0788097048a00d406587690eb61c5202ec04f0a7e188425c81cb0f0a0d0c0788019076613a403984ff0a3607240fb81fb00ea11b202dc081010a1e12027c04f00b61e14038805c809f016c3c28063044e146c0e585010352014c02780f1068a0ee4276836105b612cc0fb871480e30ca4196827e80c7016c11380d503b5016e08e82170a02013c25f833101b203040d485f50462063c339404b853e001a015c02b0429003600680b8808b182c21e824b04621d9a012c22d008a0094127400f8d1e1a4c007801f0d2500e6027857480530b54058401788fa005a012c0f702f21d7200bc4a709fa13a428d829508360a8402584e70386073c09d401589d60054002820c802b00942d9822d059a023c00a824f053e00a200ac0250b6608b4166808f002e00942d9822d059a023c00a81e900b607a40df822d004a0b3401c8521002a13ac16487be8073148401285b3045a0b3404784eb09ae1354150803903ae143c14a828f0f32121a02dc9a701b500e601285b3045a0b340478017851e005a012c28f004a08b425484eb007200142044039808a12a41888025007200540388144807304b4093822d0952258c06880170249009600a8705004a0a3c01c4025804a020c04840398072005438280d105f500e600a801703f1005601c843903d20a7c00a84a909d6018a01cc04509521e9c0a0828f045a016c01c85b3011e0b3201cc4eb095200e430d8063800a097a01cc12b008a0a3c02d803902ae1e9c254814b00c6024416382fa8123009414a8354808308cc02280410b5a166c2d381f10eae0892020c79f049204740e982cd03d203040b44027895614fc268852b099e03ac2de811b022e0744013834300821d143c280810345000600082b2811b146429e81fc8113189403c4087829e176a03fc07703960714032401782ae055400b407d82a2175203dc7d101d501d603a840e80e3018c2a8406b850e1da2034c7050ea5018627e80c280bb0afc144405b8f4e005c0ab81d680b3146c128405789d2146429e820c80a700bc3c2404989fa0122026c1730379012e14782a10f2101262a1873280870fa427b83ff04da156201fc1510cd500ae27281eb03da00ac076828b015500ee251866a800300040d7818d10b500d627e84e909c21394071402f8396140402c402785e2019200ac045045a16cc00a80f480430c3401a4015811e02ba009c17b0b4900262fa8008801f03843354009803e1a5400380090dfa1a3415d867e8013004c4c886010b4e166c004800f025e151c11481f1013e1eac07980c1044a08c400a819b000a039a007c9910c020084341800f0cfd008600386fd0db61d2c1ef86e8801f0f7c0074013800e1bf433f874b07c618ba007c4a104e10026004800f003e0384336400f8012007c1fa866a80131a3c003c0070012141400782a305221e44281841b043e0014121807e801f002420d801309520664003801f004208b41d0800e80431b8428181c7004e01ac1528049033e09e401f81e7004205d4237402d845a05b2009c013053200240a68012803b13ac28d8361021e01fa009c3a10012007400f802d00260bba016c01f00850076004802d03320a74003801f0742141410f852d08fe140c20d88af05aa1ea40b9803b003900b600f8007001214141d0804309d6087c01e851b00a6078c1dc87930cd5004e28686010b92180c0b880770a1a18042d381a9050608c40608224801300bc14c804b0a0a001c009801f00120134116802f005a087c0da404d805e0a6402b404b80261b92017c0090a0a00bc025804d05460a4411684a909d6121c3d3808d0f19012e1d0805700260024200802f0a02007c15182910f22012c068858305b5015e00984010139012e162873e8027004c14c8505055a001c00480570a3214fc043801f080206a402d8231023a15e4358873f07be1aba009c05700260e34120401380ae140429f80890462015c00f850d0c0600240098061000e146429f808708021414243821f009601741bd857901762192030c361042e06a402d80cb047e0cc42ba405d8cde091c33840138012015c28c853f010e007c28280690222) (ReplayFast.packedGroup 5 0xac348400f801a0122005c0010d2a0fbc004867300021a541d0815c800314fc009800b00021ee43414001801a002c008869309ea00043ac8688801700043448677002a1a4c27a800b0d060f4c1d180230a15002e00a869309ea19dc00086890a7e14641ce850b0c02180c2cd800b0932091c33f84ab094e003a005c69301ce002c007401580021a2400682b5002a1a0a009c0010d120034009867700420ad416e81c90d060e34202847106be0f4c14481b3095a1a4427c82af083211442f085c906e1008633b811d0a7e0024339869309ea0eac022850a8027047429f800d001219cc0088693008a22f2008c3b305b900360048673001a1a0c008866b0146008434a81f10466004c2cc402180021a2400ac3d30bf90046010822d001a1a0c00486730a86028c008827d002a19fc02b80410d29005605183df11a1004600a802d0fa600f4468400d8022008427e802f002a0032017c011004213f402a84710d1e09f420b802f0cfe00c41b0868907aa17ca018c68f09fa01542388101013e199c247402f8d1e105c13e8543045a10ac1a585df02020fdc3af40218012087a008c009043e0044347803f007613f402a84710c09004627e829f001b015423e8691075e120433b839f055e0034082823500da0cb419581d5116d00361d785430819002600680350d2600841c680310d0613d400f85070c02169c0ce81b1013e053c004829f004a0042010c0350d2613d400681cd005e00c434184ed0742007c283860109ba00840048005029e0144218843b0d1d00d647583af00621a0a006c00d002d00c601880350d2600bc2a3822b025e09ac33f83490cee0e4405185fd07a61a2428d8059011619ac217868e806b0db412a80350bf618ba01ac4f5005e151c115801f0bea1a543a582a707a619fc344851b0116175c347403184ee18ba017c27d000a080404d40278c5e047c01385af0b0e1a540008688804f1a3400b84fd0c5e047c00b85af03e21a542cd801b8a7a064a00bc62f0d26028400f801680330ea438e401782d61a4a008c03f0d1d003631786bd04ee1a0a005c1ef029e012a001c40500d1000628d853f0bea013c27f862100ee006403984b9095a0e34118800d006a00bc0988039000213b41b083ad0cd2160416d869f08660a1409c8677022e0ba4182830b0612104c0328785045e016c08e80b9029e000c01b801f058212542f488e103e9000e001801f00bd000e1178003014206aa001c57903150006017806f009e003400c8001002e03aa000c0030bea14fc027801f00320e340398231005e00e4029811d0af2072c03b8621097215a403f805b04e604c401a851b0182)) (q (ReplayFast.packedGroup 4 0x3c3398123074e022437e8401011a1a52007c00104b61a342fa800f0d2900461af80010d1a0f9400183c50cfd003e2a2822b043a010c24c80e7080100361c6800d0cee000c00482990dfa1a3c2c986890002096c33f859d04d200fc1be800f0c5e08b415b803305da0c0a007c00300120a6437e800104b61a3430885cf078d003600083970d19001e001800d0002096c00f873f0a1a1bf43008087000d000e00480030d26007c006850d0c02166c2d381ef029e0a7c347803f004a005a006c00102cd000e00480010d1a13f4001814f03de16642cd88bf001a19cc03c801b0d290036006815a80070024000829f0d1e000c0648471001a04dc335400d843a17d41288059008e1f2a001c009053e1a3c339800b040a000c317400b80fa19aa004c001017a17f43414001800218bc0048673000702840134001800617341fb80010d06028c0f8400380061a4c00680010d0601841ad838d01460dca001c0010d06028c00f83a506b61cba000c00b0cee003c34980010d2a002433983ab0b0a17fc45f800304721a22001c00d0012003c349801f001619dc1d5801100261224001811300521602001c003016e1c2c3344013803e1d440254011915e122400e84868017003c34984ed075a002c344851b06c20a4c2c9829b05321bf4053868f082a) (ReplayFast.packedGroup 3 0x2862f00021a340908003013e07c4001809f00021a342d083cd000e0e3c34140078006027c002862f00021a341ee85a1078203a40608669018e1a22002c001000a096c001809f0fa62342002c003013e000434681f10b3222fc0038693000a151429e867300f21a52002c003013e000434680050bee1a0a002c00501f60a7c005868e800f000c04f80010d1a007c00c40038012000434680030cfe001c34980110d12164c1d88677069a0ce4006862f024202844268135043a2182006c0070d26002400886890b260ec433b851b001a000c33f80010d1a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17740 : (runProg 6 (evenMask 217) (s17740,get4 s17740 0) p17740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5112 u20 20) u56 56) u84 84) u93 93) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s17740 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6892,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1375 91),(R Z2480 u64 64),Z3859⟩,⟨⟨(R u71 Z368 71),(R Z7170 u111 111),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1698 65),Z2706,(R (R Z5150 u20 20) u84 84)⟩,⟨(R u7 Z714 7),Z1933,(R u121 (R u91 Z3057 91) 121),Z6032⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u43 Z2196 43),Z3489,Z6348⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6999 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1461 29),(R u121 Z2547 121),Z3881⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z7641,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R u98 Z1757 98),(R u62 Z2789 62),(R (R Z5274 u56 56) u120 120)⟩,⟨(R u12 Z771 12),(R u7 Z1993 7),(R u126 Z3195 126),Z6112⟩,⟨Z1125,(R u43 (R u12 Z2252 12) 43),Z3569,Z6448⟩⟩,⟨⟨⟨Z289,Z7061,Z289,Z289⟩,(R u91 Z1598 91),Z2619,Z4995⟩,⟨Z599,(R (R Z1817 u67 67) u107 107),(R (R Z2875 u117 117) u120 120),(R (R Z5684 u56 56) u120 120)⟩,⟨(R u1 Z823 1),(R Z2055 u56 56),(R u126 Z3294 126),(R Z6196 u28 28)⟩,⟨(R u71 Z1161 71),Z2308,Z3677,(R Z6524 u111 111)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7132 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1649,Z2656,(R (R Z5048 u56 56) u120 120)⟩,⟨Z654,(R u98 Z1856 98),(R u121 Z2961 121),Z5761⟩,⟨(R Z915 u90 90),(R u121 Z2115 121),Z3359,Z6268⟩,⟨(R Z1229 u84 84),(R u62 Z2367 62),Z3786,Z6656⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6897,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u91 Z1381 91),Z2500,Z3863⟩,⟨⟨Z387,(R Z7253 u28 28),Z387,Z387⟩,(R u65 Z1704 65),(R (R Z2718 u84 84) u120 120),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u7 Z722 7),(R u98 Z1956 98),(R (R (R Z3093 u28 28) u58 58) u64 64),Z6048⟩,⟨Z1079,(R u43 Z2207 43),Z3501,Z6368⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7046,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1541 126),Z2573,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z484,(R Z7752 u28 28),Z484,Z484⟩,(R u98 Z1762 98),(R u126 Z2816 126),(R (R Z5295 u56 56) u120 120)⟩,⟨Z794,(R u71 Z2007 71),(R u126 Z3203 126),(R Z6132 u28 28)⟩,⟨Z1129,(R u12 Z2261 12),Z3610,Z6468⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7072 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2626,Z5005⟩,⟨(R u29 Z615 29),(R u4 Z1827 4),(R u57 Z2940 57),(R (R Z5706 u56 56) u120 120)⟩,⟨(R u65 Z854 65),Z2071,Z3317,Z6216⟩,⟨(R u71 Z1169 71),Z2339,Z3708,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z7139,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,Z1653,Z2660,(R (R Z5068 u20 20) u84 84)⟩,⟨(R Z675 u30 30),Z1871,(R u126 (R u121 Z2992 121) 126),(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 Z2128 121),Z3384,Z6292⟩,⟨(R (R Z1234 u84 84) u120 120),(R u43 Z2407 43),Z3805,(R Z6680 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1388 91),(R Z2506 u110 110),Z3873⟩,⟨⟨(R u65 Z421 65),(R Z7451 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u98 Z1746 98),(R u53 Z2732 53),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u71 Z736 71),(R Z1974 u110 110),Z3117,(R Z6064 u28 28)⟩,⟨Z1105,(R u43 Z2244 43),Z3545,Z6404⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u20 20),(R Z7050 u111 111),(R (R u4 (R Z164 u3 3) 4) u20 20),(R (R u4 (R Z164 u3 3) 4) u20 20)⟩,Z1553,(R (R Z2586 u34 34) u58 58),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨Z493,Z7823,Z493,Z493⟩,(R Z1788 u3 3),(R u53 Z2837 53),(R (R Z5614 u56 56) u120 120)⟩,⟨Z804,(R u71 Z2019 71),Z3231,Z6152⟩,⟨(R u7 Z1139 7),Z2282,Z3619,(R Z6484 u111 111)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7080,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1637,Z2634,Z5011⟩,⟨Z632,(R u4 Z1838 4),(R u121 Z2952 121),Z5725⟩,⟨(R u26 Z882 26),(R Z2079 u120 120),Z3325,Z6232⟩,⟨(R u71 Z1175 71),(R u62 Z2351 62),Z3750,Z6580⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z7153,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,Z1657,Z2666,(R (R Z5119 u20 20) u84 84)⟩,⟨Z692,Z1899,(R u57 Z3019 57),(R (R Z5820 u56 56) u120 120)⟩,⟨(R u91 Z954 91),(R Z2159 u58 58),Z3390,Z6308⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2425,Z3823,Z6884⟩⟩⟩,⟨⟨⟨⟨Z35,Z6978,Z35,Z35⟩,(R u91 Z1392 91),(R u57 (R u53 Z2518 53) 57),Z3877⟩,⟨⟨(R u65 Z428 65),Z7520,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u98 Z1752 98),Z2772,(R (R Z5255 u56 56) u120 120)⟩,⟨(R u71 Z748 71),(R u7 Z1986 7),(R u126 (R u121 Z3151 121) 126),Z6084⟩,⟨Z1115,(R u43 Z2248 43),Z3563,Z6424⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7056,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1578 u27 27),(R u98 Z2602 98),Z4929⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z7844,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,(R (R Z1813 u67 67) u107 107),Z2869,Z5656⟩,⟨(R Z810 u76 76),Z2041,Z3259,Z6180⟩,⟨(R u7 Z1146 7),(R (R Z2292 u76 76) u107 107),Z3649,Z6500⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7100,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1641,Z2649,Z5031⟩,⟨(R (R Z650 u69 69) u93 93),Z1849,(R u121 Z2957 121),(R (R Z5735 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),Z2083,Z3341,Z6248⟩,⟨(R (R Z1207 u20 20) u56 56),(R u62 Z2360 62),Z3763,Z6632⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7161,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2689 u20 20) u56 56),(R (R Z5138 u20 20) u84 84)⟩,⟨(R Z704 u110 110),(R (R Z1922 u69 69) u117 117),(R u57 (R u43 Z3032 43) 57),(R (R Z5851 u56 56) u120 120)⟩,⟨Z1023,(R u98 Z2171 98),Z3456,Z6328⟩,⟨(R u91 Z1369 91),Z2459,Z3833,Z6888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6894,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1376 91),Z2497,Z3860⟩,⟨⟨(R u71 Z369 71),(R Z7192 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1700 65),(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u7 Z716 7),(R Z1949 u34 34),(R u121 (R u91 Z3059 91) 121),Z6036⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u43 Z2200 43),Z3495,Z6356⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7037,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R u121 Z2548 121),Z3882⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z7648 u28 28),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R u98 Z1758 98),(R u62 Z2790 62),Z5275⟩,⟨(R u12 Z777 12),(R u7 Z1995 7),(R u126 Z3197 126),Z6120⟩,⟨Z1126,Z2256,Z3570,Z6452⟩⟩,⟨⟨⟨Z290,Z7062,Z290,Z290⟩,(R Z1603 u93 93),Z2620,(R (R Z4999 u56 56) u120 120)⟩,⟨(R u29 Z605 29),Z1818,(R Z2876 u120 120),(R (R Z5695 u56 56) u120 120)⟩,⟨(R u65 Z840 65),Z2058,(R u126 Z3302 126),Z6200⟩,⟨(R u71 Z1163 71),Z2310,Z3689,Z6532⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7133 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1650,Z2657,(R (R Z5054 u56 56) u120 120)⟩,⟨Z657,(R u98 Z1858 98),(R u121 Z2962 121),(R (R Z5765 u56 56) u120 120)⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2117 121),Z3372,Z6272⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 Z2368 62),Z3789,(R Z6664 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6898 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1384 91),(R (R Z2501 u110 110) u111 111),Z3864⟩,⟨⟨(R u1 Z398 1),(R Z7255 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u98 Z1740 98),(R u53 Z2722 53),(R (R Z5171 u20 20) u84 84)⟩,⟨(R u7 Z723 7),(R u98 Z1957 98),(R (R (R Z3094 u28 28) u58 58) u64 64),Z6052⟩,⟨Z1082,(R u43 Z2208 43),Z3503,Z6380⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z7047,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u126 Z1542 126),(R (R Z2581 u34 34) u58 58),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7759 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1765,(R u126 Z2818 126),(R (R Z5300 u56 56) u120 120)⟩,⟨Z798,(R u71 Z2010 71),(R u126 Z3206 126),Z6136⟩,⟨(R u7 Z1132 7),(R u12 Z2262 12),Z3613,Z6472⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7073,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2630,Z5007⟩,⟨(R u29 Z618 29),(R u4 Z1828 4),(R u57 Z2945 57),Z5709⟩,⟨(R u65 Z856 65),Z2074,Z3318,Z6220⟩,⟨(R u71 Z1171 71),(R (R Z2342 u110 110) u111 111),Z3713,(R (R Z6560 u28 28) u111 111)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7142 u111 111),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1654,Z2661,(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z680,Z1876,(R u126 (R u121 Z2996 121) 126),(R (R Z5780 u56 56) u120 120)⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R Z2131 u107 107),Z3385,Z6296⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u43 Z2408 43),Z3806,Z6684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1389 91),Z2507,Z3874⟩,⟨⟨(R u65 Z422 65),Z7508,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u98 Z1749 98),(R u53 Z2735 53),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u71 Z739 71),Z1977,Z3118,Z6068⟩,⟨Z1106,(R u43 Z2245 43),Z3546,Z6408⟩⟩,⟨⟨⟨Z247,Z7051,Z247,Z247⟩,(R u29 Z1557 29),(R u98 Z2589 98),Z4924⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7825,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1794,(R u53 Z2839 53),Z5631⟩,⟨(R Z805 u76 76),(R u71 Z2022 71),(R (R Z3233 u61 61) u64 64),(R Z6160 u111 111)⟩,⟨(R u7 Z1141 7),Z2285,Z3620,Z6488⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7083,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1638,Z2640,Z5013⟩,⟨(R (R Z646 u69 69) u93 93),(R u98 Z1845 98),(R u121 Z2954 121),Z5727⟩,⟨(R Z887 u20 20),(R Z2080 u120 120),Z3326,Z6236⟩,⟨Z1182,(R u62 Z2354 62),Z3754,Z6584⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R Z7155 u111 111),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,Z1658,Z2668,(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R Z701 u110 110),(R Z1919 u69 69),(R u57 Z3020 57),(R (R Z5829 u56 56) u120 120)⟩,⟨(R u91 Z958 91),(R (R Z2160 u34 34) u58 58),Z3443,(R Z6312 u28 28)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2454,Z3824,Z6885⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6980,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u91 Z1393 91),(R u121 Z2535 121),Z3878⟩,⟨⟨(R u65 Z430 65),(R Z7527 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u98 Z1753 98),(R u62 (R u53 Z2777 53) 62),Z5256⟩,⟨(R Z754 u111 111),(R u7 Z1987 7),(R u126 (R u121 Z3156 121) 126),(R Z6092 u111 111)⟩,⟨Z1118,(R u43 (R u12 Z2249 12) 43),Z3564,Z6428⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1584 91),(R u98 Z2605 98),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z7851,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,(R Z1814 u67 67),(R (R Z2872 u117 117) u120 120),(R (R Z5660 u56 56) u120 120)⟩,⟨Z811,Z2052,(R Z3260 u111 111),Z6184⟩,⟨(R u7 Z1148 7),(R (R Z2293 u76 76) u107 107),Z3651,Z6508⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7107,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1643,Z2651,(R (R Z5033 u56 56) u120 120)⟩,⟨(R (R Z651 u69 69) u93 93),Z1850,(R u121 Z2958 121),(R (R Z5740 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u57 (R u43 Z2086 43) 57),Z3351,Z6252⟩,⟨(R (R Z1208 u20 20) u56 56),(R u62 Z2362 62),Z3776,Z6636⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7164 u111 111),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2691 u20 20) u56 56),(R (R Z5140 u20 20) u84 84)⟩,⟨Z705,(R (R Z1923 u69 69) u117 117),(R u121 Z3045 121),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u98 Z2177 98),Z3458,Z6332⟩,⟨(R u91 Z1372 91),Z2461,Z3839,Z6889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6895,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1378 91),Z2498,Z3861⟩,⟨⟨(R u71 Z370 71),Z7198,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1701 65),(R (R Z2715 u84 84) u120 120),(R (R Z5156 u20 20) u84 84)⟩,⟨(R u7 Z719 7),(R u98 Z1951 98),Z3071,Z6040⟩,⟨Z1076,(R u43 Z2202 43),Z3498,Z6360⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7043 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z2560,Z3886⟩,⟨⟨(R u26 Z459 26),(R Z7693 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u98 Z1760 98),(R u62 Z2792 62),Z5276⟩,⟨Z782,(R u7 Z1996 7),(R u126 Z3199 126),Z6124⟩,⟨Z1127,(R u12 Z2258 12),Z3589,(R Z6456 u28 28)⟩⟩,⟨⟨⟨Z293,(R Z7065 u111 111),Z293,Z293⟩,Z1606,Z2623,Z5002⟩,⟨Z606,Z1824,(R Z2877 u117 117),(R (R Z5699 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z2061,(R u126 Z3303 126),Z6208⟩,⟨(R u71 Z1165 71),(R Z2316 u61 61),Z3691,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7135 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1651,Z2658,(R (R Z5055 u56 56) u120 120)⟩,⟨Z663,Z1861,(R u121 Z2963 121),(R (R Z5771 u56 56) u120 120)⟩,⟨Z917,(R u121 Z2119 121),Z3373,Z6276⟩,⟨(R (R Z1231 u84 84) u120 120),(R u43 Z2402 43),Z3799,Z6668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6899,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1386 91),(R (R Z2503 u110 110) u111 111),Z3866⟩,⟨⟨(R u1 Z405 1),Z7288,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u98 Z1741 98),(R u53 Z2723 53),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u7 Z725 7),(R u98 Z1962 98),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6056⟩,⟨Z1088,Z2242,Z3505,(R Z6392 u111 111)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7048,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u126 Z1546 126),(R Z2582 u58 58),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R Z488 u76 76),(R Z7761 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u43 Z1770 43),Z2825,(R (R Z5311 u56 56) u120 120)⟩,⟨Z799,(R u71 Z2013 71),(R u126 Z3208 126),Z6144⟩,⟨(R u7 Z1135 7),Z2279,Z3615,Z6476⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7077,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1633,Z2631,(R (R Z5009 u56 56) u120 120)⟩,⟨(R Z621 u5 5),(R u4 Z1836 4),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5710⟩,⟨Z859,(R Z2077 u120 120),Z3319,(R Z6224 u111 111)⟩,⟨(R u71 Z1172 71),(R (R Z2344 u110 110) u111 111),Z3715,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7143,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1655,Z2663,(R (R Z5072 u20 20) u84 84)⟩,⟨Z683,(R u53 Z1879 53),(R u126 (R u121 Z2997 121) 126),(R (R Z5786 u56 56) u120 120)⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z2136,Z3386,Z6300⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2411,Z3818,Z6688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6955,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1390 91),(R u57 Z2509 57),Z3875⟩,⟨⟨(R u65 Z424 65),Z7510,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u98 Z1750 98),(R (R u53 Z2740 53) u61 61),(R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u71 Z742 71),(R u7 Z1981 7),Z3119,Z6076⟩,⟨Z1108,(R u43 (R u12 Z2246 12) 43),Z3550,(R Z6412 u28 28)⟩⟩,⟨⟨⟨Z267,Z7054,Z267,Z267⟩,Z1563,(R u98 Z2592 98),Z4926⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z7828,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,Z1797,(R Z2850 u56 56),(R (R Z5651 u56 56) u120 120)⟩,⟨(R Z807 u76 76),(R Z2024 u111 111),(R (R Z3234 u61 61) u64 64),Z6168⟩,⟨(R u7 Z1143 7),(R Z2289 u107 107),Z3642,Z6492⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7084,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1639,Z2644,Z5014⟩,⟨(R Z647 u69 69),(R u98 Z1846 98),(R u121 Z2955 121),(R (R Z5729 u56 56) u120 120)⟩,⟨Z897,(R Z2081 u120 120),Z3328,Z6240⟩,⟨(R Z1203 u20 20),(R u62 Z2356 62),Z3756,(R Z6592 u111 111)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7156,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1659,Z2674,(R (R Z5128 u20 20) u84 84)⟩,⟨(R Z702 u110 110),(R (R Z1920 u69 69) u117 117),(R u57 (R u43 Z3021 43) 57),Z5831⟩,⟨(R u91 Z961 91),(R (R Z2162 u34 34) u58 58),Z3447,Z6316⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2456,Z3825,Z6886⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6988,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u91 Z1427 91),(R u121 Z2541 121),Z3879⟩,⟨⟨(R u65 Z431 65),(R Z7593 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u98 Z1754 98),(R u62 (R u53 Z2780 53) 62),Z5260⟩,⟨Z758,(R u7 Z1990 7),(R u62 Z3191 62),Z6100⟩,⟨Z1123,(R u43 Z2250 43),Z3566,Z6432⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z7058 u28 28),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u91 Z1586 91),Z2608,Z4991⟩,⟨(R u12 (R u4 Z561 4) 12),(R (R Z1815 u67 67) u107 107),(R (R Z2873 u117 117) u120 120),Z5661⟩,⟨(R u1 Z814 1),(R Z2053 u56 56),(R u126 Z3291 126),Z6188⟩,⟨(R u7 Z1149 7),(R Z2294 u76 76),Z3663,Z6512⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7111,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1644,Z2652,Z5034⟩,⟨Z652,Z1852,(R u121 Z2959 121),(R (R Z5744 u56 56) u120 120)⟩,⟨(R Z913 u84 84),(R u57 Z2089 57),Z3353,(R Z6256 u28 28)⟩,⟨Z1210,(R u62 Z2364 62),Z3780,(R Z6644 u111 111)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7165,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u98 (R u65 Z1694 65) 98),Z2694,(R (R Z5141 u20 20) u84 84)⟩,⟨(R u7 Z707 7),Z1924,(R u121 (R u91 Z3048 91) 121),Z5868⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2185 u110 110),Z3469,Z6336⟩,⟨(R u91 Z1373 91),Z2463,Z3854,Z6890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6896,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1379 91),Z2499,Z3862⟩,⟨⟨(R Z386 u68 68),Z7200,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u65 Z1703 65),(R (R Z2717 u84 84) u120 120),(R (R Z5165 u20 20) u84 84)⟩,⟨(R u7 Z720 7),Z1954,(R (R Z3092 u58 58) u64 64),Z6044⟩,⟨Z1077,(R u43 Z2206 43),Z3500,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z7044,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z2564,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z473,(R Z7749 u28 28),Z473,Z473⟩,(R u98 Z1761 98),(R u126 Z2815 126),(R (R Z5289 u56 56) u120 120)⟩,⟨Z788,(R u7 Z1997 7),(R u126 Z3201 126),Z6128⟩,⟨Z1128,(R u12 Z2260 12),Z3591,Z6460⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7066,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1614,Z2625,Z5004⟩,⟨(R u29 Z609 29),(R u4 Z1825 4),(R u57 Z2939 57),(R (R Z5705 u56 56) u120 120)⟩,⟨(R u65 Z849 65),Z2067,(R u126 Z3306 126),Z6212⟩,⟨(R u71 Z1167 71),(R Z2318 u61 61),Z3696,(R Z6548 u28 28)⟩⟩,⟨⟨⟨Z334,Z7138,Z334,Z334⟩,Z1652,Z2659,(R (R Z5065 u20 20) u84 84)⟩,⟨Z667,(R Z1869 u68 68),(R u121 Z2964 121),Z5772⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u121 Z2126 121),Z3382,(R Z6284 u111 111)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2404,Z3803,Z6672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6900,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1387 91),(R (R Z2504 u110 110) u111 111),Z3868⟩,⟨⟨(R u65 Z418 65),Z7298,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u98 Z1744 98),(R u53 Z2731 53),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u71 Z733 71),(R u98 Z1963 98),Z3102,Z6060⟩,⟨Z1103,(R u43 Z2243 43),Z3506,Z6400⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),Z7049,(R u12 (R u4 Z152 4) 12),(R u12 (R u4 Z152 4) 12)⟩,(R (R Z1547 u90 90) u93 93),(R (R Z2585 u34 34) u58 58),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7764 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u43 Z1773 43),(R u53 Z2836 53),(R (R Z5605 u56 56) u120 120)⟩,⟨Z800,(R u71 Z2016 71),(R u126 (R Z3210 u110 110) 126),Z6148⟩,⟨(R u7 Z1137 7),Z2280,Z3616,Z6480⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7078,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1634,Z2632,Z5010⟩,⟨Z629,(R u4 Z1837 4),(R u121 Z2949 121),(R (R Z5714 u56 56) u120 120)⟩,⟨Z864,Z2078,Z3322,Z6228⟩,⟨(R u71 Z1174 71),(R (R Z2345 u110 110) u111 111),Z3733,Z6576⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z7152,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,Z1656,Z2665,(R (R Z5116 u20 20) u84 84)⟩,⟨Z689,(R Z1893 u5 5),Z3018,(R (R Z5787 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z2157 u34 34) u58 58),Z3388,Z6304⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u43 Z2413 43),Z3821,(R Z6708 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6957,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u91 Z1391 91),(R u57 (R u53 Z2512 53) 57),Z3876⟩,⟨⟨(R u65 Z427 65),Z7518,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u98 Z1751 98),(R (R u53 Z2744 53) u61 61),Z5237⟩,⟨(R u71 Z745 71),(R u7 Z1984 7),Z3120,Z6080⟩,⟨Z1114,(R u43 Z2247 43),Z3551,Z6416⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7055,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u29 Z1568 29),(R u98 Z2598 98),Z4927⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z7829,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,Z1803,Z2868,Z5655⟩,⟨(R Z809 u76 76),Z2030,(R Z3258 u111 111),Z6176⟩,⟨(R u7 Z1145 7),(R (R Z2291 u76 76) u107 107),Z3645,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7096,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1640,Z2646,(R (R Z5018 u56 56) u120 120)⟩,⟨(R (R Z649 u69 69) u93 93),(R u98 Z1847 98),(R u121 Z2956 121),Z5731⟩,⟨Z909,(R Z2082 u120 120),Z3337,Z6244⟩,⟨(R (R Z1205 u20 20) u56 56),(R u62 Z2358 62),Z3762,Z6600⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7160 u111 111),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1672 1),Z2680,(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R Z703 u110 110),(R (R Z1921 u69 69) u117 117),(R u57 (R u43 Z3030 43) 57),(R (R Z5836 u56 56) u120 120)⟩,⟨(R (R Z966 u67 67) u84 84),(R u98 Z2164 98),Z3454,Z6324⟩,⟨(R u91 Z1368 91),Z2458,Z3830,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6990,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2542 121),Z3880⟩,⟨⟨Z440,Z7639,Z440,Z440⟩,(R u98 Z1755 98),(R u62 (R u53 Z2781 53) 62),(R (R Z5265 u56 56) u120 120)⟩,⟨(R u12 Z770 12),(R u7 Z1992 7),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6104⟩,⟨Z1124,(R u43 (R u12 Z2251 12) 43),Z3568,(R Z6440 u111 111)⟩⟩,⟨⟨⟨Z287,Z7059,Z287,Z287⟩,(R u91 Z1597 91),Z2613,Z4994⟩,⟨(R u12 (R u4 Z564 4) 12),(R (R Z1816 u67 67) u107 107),(R (R Z2874 u117 117) u120 120),Z5670⟩,⟨(R u1 Z817 1),(R Z2054 u56 56),(R u126 Z3293 126),Z6192⟩,⟨(R u71 Z1158 71),Z2299,Z3675,Z6516⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7114,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1646,Z2655,Z5035⟩,⟨Z653,(R u98 Z1855 98),(R u121 Z2960 121),(R (R Z5751 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R u57 (R u43 Z2095 43) 57),Z3357,Z6260⟩,⟨Z1222,(R u62 Z2365 62),Z3783,Z6652⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7168,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u98 (R u65 Z1695 65) 98),Z2695,(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u7 Z710 7),Z1928,(R u121 Z3055 121),Z6030⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u43 Z2194 43),Z3470,(R Z6340 u111 111)⟩,⟨(R u91 Z1374 91),(R Z2477 u64 64),Z3858,(R Z6891 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17740 ok17740)
