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
private def s37640 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 109961632866332) (lf 7674584212968361459744) (lf 155659)) (node (lf 90068884478223274941366282) (lf 10469687324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8486457149184428113996) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1103509463195516966) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 139646432870411) (lf 7674638259462424887334) (lf 1433739)) (node (lf 106114751766673) (lf 8412697176895033917484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1117015860944044118) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1103512766159634536) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 116557292945492) (lf 7969930299621600002122) (lf 50031738740763)) (node (lf 140200686117039) (lf 1117012562409111604) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454623) (lf 774704901707366428) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276696379524) (lf 1144040757645852730) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 131407143297191) (lf 1130500273828397082) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 1044916484390502420) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 1144000076319801372) (lf 936849888300892192) (lf 1335435)) (node (lf 11068262641749675245580) (lf 94561892728876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 184724396580942) (lf 119860458373196) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 1103486374122078256) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 119852807700491) (lf 8781695105466144456742) (lf 1543675923)) (node (lf 1387172460461588500) (lf 9372062976718496792620) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123159866671304) (lf 9371954915616207143002) (lf 123159866671304) (lf 123159866671304)) (node (lf 1941693) (lf 8559955859918876213260) (lf 1941693) (lf 1941693))) (node (node (lf 51129505521691) (lf 123154631229526) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691323553) (lf 105558888153146) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589553824) (lf 1130488178797658132) (lf 140752589553824) (lf 140752589553824)) (node (lf 3309867) (lf 6493974571253223391252) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1008892084880834588) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 12885606464) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 138001058627616) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539301) (lf 828752501456273430) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106507) (lf 11543085067) (lf 7305658340891777351716) (lf 106507)) (node (lf 8707709976289488486564) (lf 981879282807029804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 981901273039814740) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 138001461477438) (lf 8523817079) (lf 8523817079))) (node (node (lf 3556941843) (lf 105562176667712) (lf 101166881685552) (lf 3556941843)) (node (lf 1107989974287270054) (lf 112163608428596) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120410684874907) (lf 136354475212896) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067257) (lf 7010501415318493364236) (lf 17249067257) (lf 17249067257))) (node (node (lf 103914654638221) (lf 1117012563415990362) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1117004865827602490) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1130517865612050452) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211583) (lf 7674593213570546450452) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 864776896133988380) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 981896882375311436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261412394) (lf 1130496975964553252) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375481) (lf 855785094336987158) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112711552868493) (lf 9060401204) (lf 8560081973902582349860) (lf 112711552868493)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 14564368595) (lf 125358553464916) (lf 14564368595) (lf 14564368595)) (node (lf 1693419988130267224) (lf 1130534361105285182) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1252047977422446610) (lf 123158725189728) (lf 1044943977549987910) (lf 1252047977422446610)) (node (lf 12953559197) (lf 1008922871206674484) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 137999045009434) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 7969786150348663422988) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 1144039658738401380) (lf 6375858207) (lf 6375858207)) (node (lf 14295867587) (lf 139646433148986) (lf 14295867587) (lf 14295867587)) (node (lf 65428391780423) (lf 134702523662358) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195211) (lf 936849887495585812) (lf 3195211) (lf 3195211))) (node (node (lf 3288653861) (lf 918820093004709916) (lf 3288653861) (lf 3288653861)) (node (lf 14027432139) (lf 1144034165542338650) (lf 14027432139) (lf 14027432139)) (node (lf 61030076833871) (lf 1103509463061299236) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 6493992588950267789338) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 954848888546885643) (lf 6494001599448057430048) (lf 548883)) (node (lf 783720904639398026) (lf 119857237147676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 9371900864724097204300) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 105562444922938) (lf 891813892429758502) (lf 1695879)) (node (lf 864788446912544912) (lf 9150566939844758159404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 126450951569494) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007725) (lf 5903624713299868942348) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 1008922874092453972) (lf 8781695132953935151192) (lf 85232590957989897410068490)) (node (lf 1144019871287591070) (lf 1144037459110920244) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332287299617) (lf 1130507969470382092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 7969669061156398088212) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454609) (lf 774704903586414620) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687883331) (lf 17046683706) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 1130514567479771162) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3318163) (lf 693636812295585814) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 94561892663307) (lf 7969885240535582031904) (lf 1597603)) (node (lf 97318390292621) (lf 954857684640104492) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 123158993305676) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 1103492971191943216) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 125351036928011) (lf 7969786166841337839658) (lf 5570256915)) (node (lf 12819308711) (lf 5771837492) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454554312) (lf 9371981937213971415130) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826975227967) (lf 6272568601973985820684) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 51129505521677) (lf 1138774) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557171361) (lf 1116998268757737530) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 1103472078591655956) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 7674566191972782178324) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 1144000075715215388) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 8412724209487914467392) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1130517866417356832) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391851) (lf 828753600967917590) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155211) (lf 1144008872681259052) (lf 8781397866791225835556) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1116987273641410604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 116555346788436) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 134704671424600) (lf 8523800663) (lf 8523800663))) (node (node (lf 5704687637) (lf 1008911876090232843) (lf 891809489551409200) (lf 5704687637)) (node (lf 1107989973884518550) (lf 136352864600116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020317460381850) (lf 136354743648356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249018049) (lf 828753600296828940) (lf 17249018049) (lf 17249018049))) (node (node (lf 846763051944411276) (lf 1144034161448697946) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6644392003) (lf 1008922871206674490) (lf 6644392003) (lf 6644392003)) (node (lf 15906676963) (lf 1130531059751780372) (lf 15906676963) (lf 15906676963)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935))) (node (node (lf 125355869642914) (lf 9371810766343270563868) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 1117004871196672076) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 134702523777060) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 1044936278686892054) (lf 3473785) (lf 3473785)))) (node (node (node (lf 6346382602072256233604) (lf 119852807651339) (lf 101166076379172) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 8412670155297269645356) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109332) (lf 1144030862041235540) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775456441) (lf 1130534361642156102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 188437) (lf 954875276826345483) (lf 1044946176573243466) (lf 188437)) (node (lf 35738356244511) (lf 1117009263874179124) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451415) (lf 138001460928574) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 1044936278015803404) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1144040757645852683) (lf 10671579287) (lf 10671579287)) (node (lf 15369609417) (lf 119853881704506) (lf 15369609417) (lf 15369609417)) (node (lf 131407277777123) (lf 1130514567211335702) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 1071957876316946452) (lf 3244369) (lf 3244369))) (node (node (lf 7046832167) (lf 954848888681562140) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871693) (lf 1035953272043389028) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538181550126) (lf 1103478676869480486) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506559) (lf 7453250302382673575962) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 7969741125347505913888) (lf 1138821)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1035940071327055948) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1130514568553513002) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 112159514787898) (lf 101166210596902) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 16643981398) (lf 6510288981) (lf 6510288981)) (node (lf 2105595) (lf 6493920523659648335884) (lf 2105595) (lf 2105595))) (node (node (lf 711654513434574986) (lf 1117009264881107028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028256) (lf 15435874356) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944727638820388896) (lf 137998105296908) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293473) (lf 6051225691885624573972) (lf 3293473) (lf 3293473))) (node (node (lf 8265006124671624773776) (lf 94568469331996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736550504854511682) (lf 13423345728) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 1130531060154433562) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 828750302432985110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 954857684640038923) (lf 7969930276531855818784) (lf 1155205)) (node (lf 130303739125901) (lf 1026915279751774252) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322191048) (lf 125358016593996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991349) (lf 1103500667773452336) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 475147) (lf 1044936280029069354) (lf 14161191059)) (node (lf 16577405095) (lf 136347495383092) (lf 16577405095) (lf 16577405095)) (node (lf 52232909905947) (lf 139652607492186) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529086) (lf 6272586616372495335436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223397525) (lf 139646433148939) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695649) (lf 136352864600122) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 1130496974890811412) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 6125057704176870785044) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 85767678803996) (lf 15235113123) (lf 15235113123)) (node (lf 15638143177) (lf 125357211287616) (lf 15638143177) (lf 15638143177)) (node (lf 61030211084331) (lf 1130522264463933472) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342703) (lf 6494019608349008805910) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1155085) (lf 105562176487476) (lf 7969759141945038684196) (lf 1155085)) (node (lf 4228259887) (lf 864785693569187884) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 8412697198885266473044) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 138004280049768) (lf 2040055) (lf 2040055))) (node (node (lf 85771907383428) (lf 1116998269764829248) (lf 8560262124484747264048) (lf 85771907383428)) (node (lf 34638576115739) (lf 1008918473160097844) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 7453250294686092181516) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 15033171979) (lf 2214846487) (lf 2214846487)) (node (lf 1859779) (lf 1144030862041055290) (lf 1859779) (lf 1859779)) (node (lf 15906676901) (lf 1130491477466808342) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 828759098391920660) (lf 3506497) (lf 3506497))) (node (node (lf 125355869642884) (lf 109961632628764) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300426) (lf 14228717652) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693613) (lf 1103490771363348516) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 7969903249436533407766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7527046286980775231620) (lf 125353654517812) (lf 936838888755429412) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 9371900847131911159852) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1026940568519524438) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360920) (lf 138002668699728) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270357) (lf 981896878281670732) (lf 118759604600920) (lf 270357)) (node (lf 69823216705567) (lf 7114244148) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 138004682154094) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 909804096851623948) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 139646433312779) (lf 1318945) (lf 1318945)) (node (lf 15369576581) (lf 123152416636986) (lf 15369576581) (lf 15369576581)) (node (lf 131407277777063) (lf 137998776385558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 8560181044298291658772) (lf 3424597) (lf 3424597))) (node (node (lf 860197) (lf 954848890023739420) (lf 860197) (lf 860197)) (node (lf 15906480269) (lf 1117019164847833190) (lf 15906480269) (lf 15906480269)) (node (lf 139654017630382) (lf 1130507971215212582) (lf 139654017630382) (lf 139654017630382)) (node (lf 774704900767711243) (lf 972878684917268506) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 828759099197227040) (lf 1204359)) (node (lf 24741897609229) (lf 10469851164) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1144026463994560588) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1130531061228175402) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 9060401210) (lf 7969930279830390702118) (lf 11879587985)) (node (lf 29140480991253) (lf 1116987273641803820) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 8486511200076538052698) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105581) (lf 7453151215494289850380) (lf 2105581) (lf 2105581))) (node (node (lf 981871590588432522) (lf 119855827861590) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421857) (lf 16643981364) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 675621316220600340) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 8559982885914686996500) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 918820090991247388) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 9371864829330008408128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032805) (lf 1130494776672829472) (lf 8121032805) (lf 8121032805)) (node (lf 3391845) (lf 8560009908611962896406) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 1026915282100977708) (lf 1044923081460269088) (lf 1237127)) (node (lf 130304007577741) (lf 1144008871808237612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 13691076684) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040053) (lf 1103509463866605616) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 139646432919563) (lf 891813893100847152) (lf 12013756563)) (node (lf 12819161239) (lf 981890277923356724) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357961242) (lf 1035951066711900256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106302) (lf 8781343810401557757964) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386186389) (lf 119856096428122) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 1008918473160097850) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 138001058529300) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 7674584206371291693076) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338083) (lf 85769020981276) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 139650862661696) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 1130534359092019232) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7305703369191469744150) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1207006484530044938) (lf 112155286732811) (lf 7305703376888051138596) (lf 1207006484530044938)) (node (lf 7449468971) (lf 13423181868) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 8412724220483030745172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1130517868430622782) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 13422878806) (lf 104465953439806) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 13690830900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 17046683754) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 8781415867995595816972) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1035953267681312868) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 126450683002938) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130494776001740822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 8560081965106489327636) (lf 3227975) (lf 3227975))) (node (node (lf 127005338427555) (lf 918820091662532636) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140427) (lf 136352864600150) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906480301) (lf 1103496268921569316) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 1071939182069006358) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1302673) (lf 425995) (lf 8781695104366632828964) (lf 1302673)) (node (lf 4362477615) (lf 11543429164) (lf 4362477615) (lf 4362477615)) (node (lf 65427317907527) (lf 1144034160575987798) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854496202495295672) (lf 1044953869060997208) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 13690830859) (lf 130854232637534) (lf 1269787)) (node (lf 11732696719070832476190) (lf 1008926169741606964) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690051153) (lf 1130488178260787212) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227927) (lf 5903633724897170210836) (lf 3227927) (lf 3227927))) (node (node (lf 6510092321) (lf 17046757502) (lf 6510092321) (lf 6510092321)) (node (lf 15369674885) (lf 15301640250) (lf 15369674885) (lf 15369674885)) (node (lf 131407143526567) (lf 1130491477735243802) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 8560226080294565445652) (lf 3490135) (lf 3490135))) (node (node (lf 58827831877675) (lf 981870486714236956) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 16644636792) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 1103500667102363686) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 85765799510027) (lf 6125057710773940551712) (lf 85765799510027) (lf 85765799510027)))))) (node (node (node (node (node (lf 286731) (lf 109961632899100) (lf 7969732118148251156512) (lf 286731)) (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 954875278302806092) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 1130531060959739942) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 139647305891892) (lf 7969786164642314584102) (lf 1695883)) (node (lf 864788446912544912) (lf 8486484153190006341676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 15301640278) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 1130534363923857512) (lf 1007675) (lf 1007675))) (node (node (lf 85231410240267290920763402) (lf 116554004594699) (lf 972888576495386698) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 1026943867054456884) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332555800657) (lf 1103478675124649996) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293467) (lf 7010438369321756573716) (lf 3293467) (lf 3293467))) (node (node (lf 106113677893777) (lf 7084324429206577840156) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276964814980) (lf 868410) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 135805189808295) (lf 138001058578458) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 1071938082557378580) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 1144000075715018763) (lf 972878685319921696) (lf 1597579)) (node (lf 11068532859376786292772) (lf 864785690750517292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858317001) (lf 9150566957436944203852) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 1130507971886301232) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 119856096297018) (lf 828759099868315690) (lf 1812111379)) (node (lf 12819308723) (lf 13422247988) (lf 12819308723) (lf 12819308723)) (node (lf 136354476007636) (lf 125358956118106) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153058959936815292) (lf 8781316788803793485836) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 15944730714125) (lf 125353386082390) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 981890277923356730) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214162190496) (lf 1103469879568367636) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440941) (lf 828750302298767380) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 1026906483658752028) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1116998268757917760) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 1130507970812559392) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457383) (lf 7674584207470803320854) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 11543863340) (lf 7674593222366639472676) (lf 221195)) (node (lf 8707655931444491223180) (lf 1026915279751823404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1008922871206690900) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 138001998348358) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 105558888153099) (lf 1044936280431722544) (lf 29139004465171)) (node (lf 1107989974287270038) (lf 116561655005236) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 137453652033738) (lf 139653010145376) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249067233) (lf 7453223273088327909388) (lf 17249067233) (lf 17249067233))) (node (node (lf 720662262378037388) (lf 1117012563684425818) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 1144026463994478650) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418583777316) (lf 1103500665894404116) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3244351) (lf 7969741118750436147220) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565667) (lf 8412580074508629049372) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1008918480139583564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288167125515646877738) (lf 1103478676735262756) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 936849887629803542) (lf 3408249) (lf 3408249)))) (node (node (node (lf 95118293049477) (lf 5771788299) (lf 891813892295540772) (lf 95118293049477)) (node (lf 11879702695) (lf 9150503889449974857772) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 9150611997831264501844) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303956300009) (lf 1130514570432561222) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671546515) (lf 1638535) (lf 1071965575314260038) (lf 10671546515)) (node (lf 12684992669) (lf 1026937269984591924) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 137999850315814) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 8560081960708442816524) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 15435874315) (lf 10805829787) (lf 10805829787)) (node (lf 15369609411) (lf 1008926169741606970) (lf 15369609411) (lf 15369609411)) (node (lf 61029808136231) (lf 138001058545686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 972878684514615316) (lf 3457357) (lf 3457357))) (node (node (lf 319525) (lf 112160655638556) (lf 319525) (lf 319525)) (node (lf 114912724082829) (lf 123158724952160) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 1103512761596231716) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 7969732114849716273178) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 828753601639006240) (lf 548899)) (node (lf 95669055742090) (lf 9150566931048665137180) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448523) (lf 981896874993303628) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 138001058709546) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 13422878778) (lf 909828290939273254) (lf 1433759)) (node (lf 105564995960976) (lf 8412724198492798189612) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510288983) (lf 15435874390) (lf 6510288983) (lf 6510288983)) (node (lf 1007709) (lf 6051198665889813790732) (lf 1007709) (lf 1007709))) (node (node (lf 87421711769747) (lf 1026937269984591883) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 15301640244) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1130512367516958732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 675621314274443284) (lf 3490077) (lf 3490077))) (node (node (lf 864779649745649808) (lf 8043555121041219354652) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1468220762757849154) (lf 1144050653250650170) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9076843046387410583718) (lf 1130517866014703642) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375457) (lf 6051252714582900473878) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 94567328596012) (lf 891800693458386976) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 94563771777068) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724066449) (lf 9371954907919625748556) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 1130514568956166192) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 126452897726522) (lf 8560081977201117233194) (lf 10134659219)) (node (lf 12819308695) (lf 125351036928052) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 14630600794) (lf 1794139) (lf 1794139)) (node (lf 69826975096895) (lf 6493929530858903093260) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10478164982626875818004) (lf 136348502523990) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557105825) (lf 112163608428602) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 1130493676355878932) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 7969714097152671875092) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 109961632235548) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906183) (lf 1008911876761583680) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093896) (lf 972865488294707232) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457387) (lf 7674593214670058078230) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1269899) (lf 9060171828) (lf 6494019616045590200356) (lf 1269899)) (node (lf 1433647) (lf 7822284272944942678060) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 14227783764) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 138003206307928) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 12886007872) (lf 7969930285327948841008) (lf 46732801187861)) (node (lf 16711688377) (lf 954875276826345524) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 139653278580836) (lf 6510321755) (lf 6510321755)) (node (lf 17248821441) (lf 828755799320117260) (lf 17248821441) (lf 17248821441))) (node (node (lf 846764701413179532) (lf 1026943869403299936) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1630403) (lf 1035944469373550650) (lf 1630403) (lf 1630403)) (node (lf 15369789605) (lf 1130534358286712852) (lf 15369789605) (lf 15369789605)) (node (lf 3375425) (lf 828755799856988180) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284114751620) (lf 918844285615964188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 116561655021652) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742797) (lf 138001058660388) (lf 7315742797) (lf 7315742797)) (node (lf 3506553) (lf 7969849206241004863510) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7526974222789667537028) (lf 123154362794036) (lf 1044936279626416164) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 954857686116761644) (lf 12819226795) (lf 12819226795)) (node (lf 48934106587207) (lf 136353669906516) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 1130517869235929162) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 112155958018059) (lf 972891881070067792) (lf 270359)) (node (lf 69823350956091) (lf 119852807929908) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 138001997799494) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 7453340366678639755276) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 868363) (lf 12819095707) (lf 12819095707)) (node (lf 13758963845) (lf 14630469690) (lf 13758963845) (lf 13758963845)) (node (lf 128108608643271) (lf 1130517865746268182) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 7969849205141493235732) (lf 3342673) (lf 3342673))) (node (node (lf 860199) (lf 8043735265026314502172) (lf 860199) (lf 860199)) (node (lf 15906513101) (lf 15302459492) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452495) (lf 1130500274633703462) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539327) (lf 7674638252865355120666) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 747685505382268960) (lf 1204357)) (node (lf 26941055131685) (lf 9371954881531346681884) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 112157300277324) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 1130517867088445482) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 116557292929082) (lf 1044936279760633894) (lf 10805715085)) (node (lf 3557187603) (lf 9371972904725949218860) (lf 3557187603) (lf 3557187603)) (node (lf 8120901717) (lf 17046683734) (lf 8120901717) (lf 8120901717)) (node (lf 2056429) (lf 828743704692031500) (lf 2056429) (lf 2056429))) (node (node (lf 8043492070650799079562) (lf 1117009265149542484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 868404) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441489) (lf 1044912087619141644) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 6125012668180596998164) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 9150359765465805717532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 1117002671636545600) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 1130534358689366042) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 7674566193072293806102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 94563771711499) (lf 8560226086891635212320) (lf 11074183301)) (node (lf 103915728511141) (lf 94565113954348) (lf 103915728511141) (lf 103915728511141)) (node (lf 8265082710607389065360) (lf 9150611993433217990732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 972874284790382640) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 1138746) (lf 7674755355251759988778) (lf 10403111059)) (node (lf 16577405079) (lf 139646432919604) (lf 16577405079) (lf 16577405079)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 7010456379322219577356) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197630113) (lf 954875276826345530) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 1103478675661520916) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 6272631656766815633428) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 981870486714007580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668971721) (lf 126456722931776) (lf 128107668971721) (lf 128107668971721)) (node (lf 59930564976683) (lf 137999447474208) (lf 59930564976683) (lf 59930564976683)) (node (lf 3482023) (lf 7453250300183650320406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 105557411659787) (lf 8560054952304818077732) (lf 42334217805837)) (node (lf 7449485359) (lf 105564659515436) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 981901274113589332) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783975) (lf 138004682702958) (lf 17114783975) (lf 17114783975))) (node (node (lf 954848892909928580) (lf 1144019867529101376) (lf 909831590682116158) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1026932871938015284) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 139653412798566) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 7969759128750899150860) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 15033524320) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 119852807929914) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1103472078725873686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522881) (lf 7674638249566820237332) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 13423050780) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 1117009269243183188) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315497005) (lf 1130512369127571492) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 972859989193064470) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1216014783430770698) (lf 126452897726516) (lf 8560226089090658467876) (lf 1216014783430770698)) (node (lf 16040583343) (lf 981879282807259180) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 119853881704534) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360888) (lf 1130531063778312272) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972959253) (lf 1008918473160097803) (lf 1044953873154637912) (lf 5972959253)) (node (lf 11732417495893935505438) (lf 704564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105785658228184424395685918) (lf 1103463281961631756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 8781559983183671934988) (lf 3260687) (lf 3260687))) (node (node (lf 4362346525) (lf 16644104312) (lf 4362346525) (lf 4362346525)) (node (lf 15369674957) (lf 15033172026) (lf 15369674957) (lf 15369674957)) (node (lf 135805324288199) (lf 1103509462121775126) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 7969903248337021779988) (lf 3490133) (lf 3490133))) (node (node (lf 860209) (lf 116558702215196) (lf 860209) (lf 860209)) (node (lf 1062963875027697804) (lf 1638506) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407076245678) (lf 1130512369261789222) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967089180) (lf 1044936278955327514) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 1335431) (lf 10469212171) (lf 7674638256163890004000) (lf 1335431)) (node (lf 59926403964965) (lf 1144000075715657756) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791076940) (lf 8265123241897275113548) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2056439) (lf 1130534359763107882) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 5771837451) (lf 8560226090190170095654) (lf 14027071633)) (node (lf 1387172460461703204) (lf 1144008871808679980) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136903762026697) (lf 1008926170412744794) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105533) (lf 7674512144379207122956) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 119852807929867) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 17046683700) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589619408) (lf 1130485979774369812) (lf 140752589619408) (lf 140752589619408)) (node (lf 3195179) (lf 6051252713483388846100) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 954848888547082268) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 954868679890862144) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621361843598311524) (lf 1130496975696117792) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424613) (lf 6125057705276382412822) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 94565113888779) (lf 1071944679627145248) (lf 1368199)) (node (lf 103915460010125) (lf 864785690750566444) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 136353133035596) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007269) (lf 1130531061630828592) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 109964048785472) (lf 909828291610361904) (lf 14161240211)) (node (lf 16577454247) (lf 1026926274868150324) (lf 16577454247) (lf 16577454247)) (node (lf 104576584825608357357895706) (lf 126458870415456) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619838) (lf 6051252709085342334988) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 103914386186381) (lf 14630838362) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595480224) (lf 1026932871938015290) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134604257418583777378) (lf 1130507970007253012) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3473723) (lf 7969732111551181389844) (lf 3473723) (lf 3473723))) (node (node (lf 3557138469) (lf 10469457948) (lf 3557138469) (lf 3557138469)) (node (lf 50032947060803) (lf 9372062987713613070400) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 1103473179177041956) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473779) (lf 7674638250666331865110) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9887797121271134789642) (lf 116557292929076) (lf 7453277329477995986980) (lf 9887797121271134789642)) (node (lf 4228243495) (lf 1117002670294368300) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 8486511196778003169364) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164312) (lf 1130522266477199422) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 116558702747780) (lf 13422911574) (lf 1044939579503476798) (lf 116558702747780)) (node (lf 11585104751532957843482) (lf 1117004865827602484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 139654620758136) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 7010555458514021908492) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7114244154) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130496975025029142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511))) (node (node (lf 15503515811) (lf 8043699236229295472668) (lf 15503515811) (lf 15503515811)) (node (lf 59928820162635) (lf 119860190068826) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307430383788) (lf 1130517866685792292) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473789) (lf 6051252716781923729434) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1433745) (lf 1138740) (lf 828755801064947750) (lf 1433745)) (node (lf 4362477613) (lf 1116987273641639980) (lf 4362477613) (lf 4362477613)) (node (lf 52232641372183) (lf 1035951066443415638) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 1130534362850115672) (lf 2056315) (lf 2056315))) (node (node (lf 32437539397651) (lf 13691347020) (lf 1071984267011932264) (lf 32437539397651)) (node (lf 12953575599) (lf 1026940568519524404) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051105) (lf 1130491476795719692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277079) (lf 6051207677487115059220) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225564) (lf 17046683659) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276964864194) (lf 1117018059967332410) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 127008828350631) (lf 1130493676758532122) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 8781587009179482718228) (lf 3359067) (lf 3359067))) (node (node (lf 58827831894059) (lf 1026906483659030556) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 17047289982) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 972868787232243750) (lf 1007735) (lf 1007735)) (node (lf 85771235573788) (lf 6493992592248802672672) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 548875) (lf 918820090991050763) (lf 738678306127511584) (lf 548875)) (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 116561923440716) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 1130534359494672422) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 105562176487482) (lf 8560081975002093977638) (lf 1302663)) (node (lf 105564995961004) (lf 981879283881033772) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882133) (lf 1117018059967332438) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 5534689831825006821388) (lf 2089211) (lf 2089211))) (node (node (lf 85232590831888008332066826) (lf 981901273039798283) (lf 8560262138778398425162) (lf 85232590831888008332066826)) (node (lf 17114325167) (lf 1035951066443415604) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800609) (lf 1130500272888872972) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375389) (lf 7453160227091591118868) (lf 3375389) (lf 3375389))) (node (node (lf 123705863938193) (lf 7527046286976412385308) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964864132) (lf 139646433312826) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 9076870068535266394310) (lf 1130507970409906202) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 6272586621870053474326) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 94561490010123) (lf 101165807943712) (lf 1335443)) (node (lf 11068532857727317475340) (lf 109962705928236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573325) (lf 8412724216084984234060) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 1103490772168654896) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 123154362794042) (lf 7010555475006696325162) (lf 1812127763)) (node (lf 12416606375) (lf 112155286782004) (lf 12416606375) (lf 12416606375)) (node (lf 136354006204616) (lf 1035947768177016922) (lf 136354006204616) (lf 136354006204616)) (node (lf 2089087) (lf 6051207673089068548108) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069837) (lf 1106006) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744801) (lf 105560230330426) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 720657312494387220) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7305631310497920057364) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 10469408796) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 119859653066816) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093924) (lf 1130512368859136032) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211625) (lf 7969732112650693017622) (lf 3211625) (lf 3211625)))) (node (node (node (lf 352267) (lf 1144008872412823596) (lf 7969741127546529169444) (lf 352267)) (node (lf 8707709976289488486540) (lf 94565114003500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1026937269984608340) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 138002266783818) (lf 8121147479) (lf 8121147479))) (node (node (lf 3557007381) (lf 105562445103168) (lf 1071957878195994672) (lf 3557007381)) (node (lf 1107986675349635222) (lf 123158724870196) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 137453652033690) (lf 126459138850916) (lf 137453652033690) (lf 137453652033690)) (node (lf 17249067201) (lf 7969732107153134878732) (lf 17249067201) (lf 17249067201))) (node (node (lf 846764701413228692) (lf 1144034161180262490) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5570617411) (lf 116554004594746) (lf 5570617411) (lf 5570617411)) (node (lf 15638241507) (lf 137998642167828) (lf 15638241507) (lf 15638241507)) (node (lf 3277119) (lf 747678908312502292) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565637) (lf 105563585773596) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 112163608674380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176132714901618730) (lf 792723702625468452) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424633) (lf 972878684648833046) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112711552835717) (lf 9328836660) (lf 936849888569327652) (lf 112711552835717)) (node (lf 12819243183) (lf 9371864818334892130348) (lf 12819243183) (lf 12819243183)) (node (lf 14295916693) (lf 126458065109076) (lf 14295916693) (lf 14295916693)) (node (lf 141303956299961) (lf 1130517868967493702) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 86871553228934) (lf 1638539) (lf 972888582535184458) (lf 86871553228934)) (node (lf 105565801250972) (lf 1035944469373550644) (lf 105565801250972) (lf 105565801250972)) (node (lf 69825498701911) (lf 138000118751274) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 855785093665898508) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 15369674947) (lf 1026940568519524410) (lf 15369674947) (lf 15369674947)) (node (lf 108203214782563847118798886) (lf 1130507970141470742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 101165002637332) (lf 3178833) (lf 3178833))) (node (node (lf 7046750245) (lf 9150503880653881835548) (lf 7046750245) (lf 7046750245)) (node (lf 15906480331) (lf 15034024032) (lf 15906480331) (lf 15906480331)) (node (lf 69826438324271) (lf 1130534359360454692) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408255) (lf 828753601236353050) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1161964990027153418) (lf 85767678558219) (lf 7305658338692754096160) (lf 1161964990027153418)) (node (lf 94569476931722) (lf 9371927859933582409756) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 1008918473160179788) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 1130507971483648042) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 13422247947) (lf 936849888703545382) (lf 1695903)) (node (lf 105564995944592) (lf 123156845821996) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120901719) (lf 1144040757645852758) (lf 8120901719) (lf 8120901719)) (node (lf 893021) (lf 6124985642184786214924) (lf 893021) (lf 893021))) (node (node (lf 120407194837147) (lf 14227767307) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 1117018059967332404) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517664) (lf 1130514566540247052) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 8559964871516177481748) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 8486276978811053899804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1468229558850871362) (lf 918844288031883328) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9076870068535266164902) (lf 1130522264061280282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 6125039690877872898070) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 864785695783780396) (lf 7969903254934091546656) (lf 10000375941)) (node (lf 95119232770189) (lf 981879282806980652) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 8486529206778466173004) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 1103496269726875696) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 9329000506) (lf 972878685991010346) (lf 10403094675)) (node (lf 16577454265) (lf 7114014772) (lf 16577454265) (lf 16577454265)) (node (lf 52233044189259) (lf 1144034160576118874) (lf 52233044189259) (lf 52233044189259)) (node (lf 69826438225983) (lf 7453160222693544607756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478164982626875817996) (lf 136348770959446) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 119860189937722) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1103473178103300116) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 720657310548230164) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 918820090991296540) (lf 15235080355) (lf 15235080355)) (node (lf 14564335817) (lf 123158187999296) (lf 14564335817) (lf 14564335817)) (node (lf 136355080077512) (lf 1103500666699710496) (lf 136355080077512) (lf 136355080077512)) (node (lf 3285391) (lf 7969741119849947774998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1400971) (lf 3892740107) (lf 828755800930730020) (lf 1400971)) (node (lf 3288719403) (lf 8043645201829859950636) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1117009263874195540) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 16845832286) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670547) (lf 12885426187) (lf 8560226095687728234544) (lf 117108525670547)) (node (lf 16644571321) (lf 112155958018100) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 15435907174) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 7010528436916257636364) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1026943867054456843) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 116555346772026) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130488178931875862) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 7453250299084138692628) (lf 3408193) (lf 3408193))) (node (node (lf 125355399856260) (lf 981894680399265820) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 1008922878186094676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742765) (lf 1103486373316771876) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 855766398881218582) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7527046280383705464964) (lf 123154631229492) (lf 1071957877390688292) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 139652204838996) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956054201) (lf 138002266046538) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5972959255) (lf 112159514869836) (lf 114361558089808) (lf 5972959255)) (node (lf 69823350956063) (lf 125351037157428) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 138002668888144) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 1138794) (lf 12819095703) (lf 12819095703)) (node (lf 15369674953) (lf 1117012562409111610) (lf 15369674953) (lf 15369674953)) (node (lf 135805726957799) (lf 1103500666028621846) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375445) (lf 7674737328758622568468) (lf 3375445) (lf 3375445))) (node (node (lf 401445) (lf 8265096193911231774748) (lf 401445) (lf 401445)) (node (lf 14027432077) (lf 1117018065336205412) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 134702523793446) (lf 140203773452463) (lf 140203773452463)) (node (lf 9060171787) (lf 855785094605422618) (lf 9060171787) (lf 9060171787))))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 8560036935707285307424) (lf 1335429)) (node (lf 26941055131661) (lf 125354795368476) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 13690912844) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1130522265135022122) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 116553870163979) (lf 1071957877524906022) (lf 11879456909)) (node (lf 1466531) (lf 126455380754476) (lf 1466531) (lf 1466531)) (node (lf 8120967257) (lf 1144050653250650198) (lf 8120967257) (lf 8120967257)) (node (lf 2056381) (lf 7010429357724455305228) (lf 2056381) (lf 2056381))) (node (node (lf 981871590655615114) (lf 1144030862645379156) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691421881) (lf 136347495776308) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 1130534357749841932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 6272586620770541846548) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062800) (lf 85765799706652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127007486189767) (lf 7822338327135587500096) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 1103472079396962336) (lf 7047274597) (lf 7047274597)) (node (lf 3539297) (lf 7969714098252183502870) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1220741) (lf 981879282806915083) (lf 972865486751203360) (lf 1220741)) (node (lf 97318390243469) (lf 11543150636) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 9371972922318135263308) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 1130522265537675312) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 136348502523962) (lf 7969903260431649685546) (lf 12013723795)) (node (lf 12819259559) (lf 918839882200645684) (lf 12819259559) (lf 12819259559)) (node (lf 50033349713947) (lf 8486529217773582450784) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304358887615) (lf 7453178237092054122508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914654638235) (lf 1008926172627337306) (lf 103914654638235) (lf 103914654638235)) (node (lf 7121298999747529801888) (lf 112155958018106) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 1130500273425743892) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 6493992585651732906004) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1008892084880883740) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045382) (lf 12885770304) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076801099) (lf 1103509462792863776) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359091) (lf 7969759134248457289750) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1206988891270258698) (lf 105562444922932) (lf 828759099465662500) (lf 1206988891270258698)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 119860995244116) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 1130512370872401982) (lf 2089207) (lf 2089207))) (node (node (lf 116558702747794) (lf 1144019866924613643) (lf 936853188446388286) (lf 116558702747794)) (node (lf 32439015923739) (lf 1035940071326974004) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 9372063008604333998182) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 765688908775505932) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 1144037459715145824) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 123151745466426) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130493676490096662) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7969786154746709934100) (lf 3547567) (lf 3547567))) (node (node (lf 1324114368627269666) (lf 1144024266984898588) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 981897982089117834) (lf 123158724870230) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 1103492970386636836) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 8560262110191096102934) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1187979) (lf 9329000500) (lf 972867685774458916) (lf 1187979)) (node (lf 1450033) (lf 1008900880974135340) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 14630469718) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812229816) (lf 1130534362313244752) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 729109) (lf 1008918476045942860) (lf 1071975470918910040) (lf 729109)) (node (lf 96114251527134608856825886) (lf 136347495612468) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 666609718919331852) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 8560262104693537964044) (lf 3293455) (lf 3293455))) (node (node (lf 6509830173) (lf 16643981323) (lf 6509830173) (lf 6509830173)) (node (lf 14295867525) (lf 1144037459110920250) (lf 14295867525) (lf 14295867525)) (node (lf 128108608413863) (lf 1130531059885998102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 7969930269934786052116) (lf 3539285) (lf 3539285))) (node (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 136352864600170) (lf 1695823) (lf 1695823)) (node (lf 139654017433774) (lf 1130514568285077542) (lf 139654017433774) (lf 139654017433774)) (node (lf 85765396856843) (lf 855768597904474138) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1597575) (lf 10470121500) (lf 7969786161343779700768) (lf 1597575)) (node (lf 26941055082509) (lf 136349911810076) (lf 26941055082509) (lf 26941055082509)) (node (lf 184723389923404) (lf 8412697194487219961932) (lf 184723389923404) (lf 184723389923404)) (node (lf 2023651) (lf 134702523875376) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 9328836666) (lf 972868785286086694) (lf 14027202705)) (node (lf 1387172460461703188) (lf 136350985551916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 123159932829786) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007277) (lf 7969660049559096819724) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 119856096297046) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 918839882200645690) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709555343520) (lf 1103466581033435156) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244331) (lf 6125039689778361270292) (lf 3244331) (lf 3244331))) (node (node (lf 3422904355) (lf 85767678754844) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177416278150) (lf 116561118134336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835916005) (lf 1130500274231050272) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 6272631657866327261206) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 94567328989228) (lf 6494001601647080685604) (lf 1630343)) (node (lf 130303739076749) (lf 109962705977388) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 139651667968076) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 1103512762401538096) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 954868683179196480) (lf 936849889374634032) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 105560230330420) (lf 16577454231) (lf 16577454231)) (node (lf 104576584816600607743361050) (lf 15033253984) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061709118554302) (lf 6272613637970259607564) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88521223348365) (lf 14630469643) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 112157300195386) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598678076773038304280612) (lf 1130512368053829652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 6494001592850987663380) (lf 3506491) (lf 3506491))) (node (node (lf 6778363941) (lf 7527136358968959959068) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 954875284611039308) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 1130494776941264932) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539315) (lf 7969786155846221561878) (lf 3539315) (lf 3539315)))) (node (node (node (lf 95118293082253) (lf 116553870114827) (lf 7674638258362913259556) (lf 95118293082253)) (node (lf 7449468967) (lf 8043699245025388494892) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879316) (lf 123159530176596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 138001460740158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 119860190306394) (lf 972886383511928902) (lf 1237015)) (node (lf 11585104749883086422042) (lf 1144026463994478644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 137998105485324) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 7453277316283856453644) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 15301640203) (lf 4228112407) (lf 4228112407)) (node (lf 14295834819) (lf 704570) (lf 14295834819) (lf 14295834819)) (node (lf 61029808365639) (lf 1103478675795738646) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 891813891221798932) (lf 3342663) (lf 3342663))) (node (node (lf 15503581351) (lf 8265060165114212745244) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 14631370842) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1103500666968145956) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 6272613645666841002010) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1695889) (lf 136348502523956) (lf 828759099599880230) (lf 1695889)) (node (lf 1369129474381430828) (lf 1144008871808516140) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 65427317907479) (lf 123152416637014) (lf 65427317907479) (lf 65427317907479)) (node (lf 1040507) (lf 138004279394398) (lf 1040507) (lf 1040507))) (node (node (lf 50029725442067) (lf 1117004866834595916) (lf 7969930293024530235454) (lf 50029725442067)) (node (lf 12953575583) (lf 119853881704500) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 6124994653782087483412) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 1144050653854679160) (lf 106113677910173) (lf 106113677910173)) (node (lf 954875284611940484) (lf 1144039658134208570) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 135805726941383) (lf 1130494776270176282) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 972858889681436692) (lf 3391835) (lf 3391835))) (node (node (lf 58827831861283) (lf 1035913683047989276) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 8043735291414593568844) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1130522264866586662) (lf 974947) (lf 974947)) (node (lf 864776894657298443) (lf 828752502127362080) (lf 864776894657298443) (lf 864776894657298443)))))) (node (node (node (node (node (lf 286739) (lf 954848891969896476) (lf 8560027928508030550048) (lf 286739)) (node (lf 783720904639398026) (lf 981870487788011548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 1103478677137915946) (lf 1007667) (lf 1007667))) (node (node (lf 1433735) (lf 105557411708939) (lf 855785095410728998) (lf 1433735)) (node (lf 97318457409680) (lf 119858310889516) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401685) (lf 1144039658134208598) (lf 5973401685) (lf 5973401685)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 1008922873824018516) (lf 1044953867785846872) (lf 85232590957989897477251082)) (node (lf 17114325151) (lf 15033172020) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 138001058463756) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391773) (lf 7674521155976508391444) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454621) (lf 7822194192156302082076) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 16643981370) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1130512368456482842) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 7010456384819777716246) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 94567328546860) (lf 1044936279357980704) (lf 1597587)) (node (lf 97318390292645) (lf 918828887084269612) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 8486511192379956658252) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 1130512369932877872) (lf 2056371) (lf 2056371))) (node (node (lf 3422773267) (lf 123154631229498) (lf 7674638261661448142890) (lf 3422773267)) (node (lf 12416606359) (lf 116553870164020) (lf 12416606359) (lf 12416606359)) (node (lf 136354476007624) (lf 126458467762266) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975227999) (lf 6124994649384040972300) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143888187405) (lf 704523) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 12885426234) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 1130491477332590612) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7453205263087864905748) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 1116978477548339228) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 9371927879724791709760) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108541542600) (lf 1130514567882424352) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359083) (lf 6494001593950499291158) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 1144008871808172043) (lf 8560036937906308562980) (lf 614411)) (node (lf 8707709974640019669132) (lf 11543199788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 1035944469373567060) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 138002669437008) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704491029) (lf 981890277923356683) (lf 7674701315354766327856) (lf 5704491029)) (node (lf 1107989974287171734) (lf 1638452) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 137453651968154) (lf 15301689444) (lf 137453651968154) (lf 137453651968154)) (node (lf 17249018081) (lf 8560027917512914272268) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413228684) (lf 1144034160575987723) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5570650179) (lf 981901273039798330) (lf 5570650179) (lf 5570650179)) (node (lf 128108474425509) (lf 1103509461987557396) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309887) (lf 8560036929110215540756) (lf 3309887) (lf 3309887))) (node (node (lf 94569074278532) (lf 9150449837458353291292) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 13691846732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1130500274499485732) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 101165136855062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 119855827861556) (lf 972878685588357156) (lf 112711552966797)) (node (lf 16040468655) (lf 954857684774584364) (lf 16040468655) (lf 16040468655)) (node (lf 14564368533) (lf 14227947604) (lf 14564368533) (lf 14564368533)) (node (lf 136905775456473) (lf 138001997611078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214780949) (lf 139651399606398) (lf 111063023206474) (lf 2214780949)) (node (lf 1564735) (lf 14227767348) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 138000521404464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 972878683977744396) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 1144040758250029158) (lf 12819112095) (lf 12819112095)) (node (lf 14295867593) (lf 1035947767908483130) (lf 14295867593) (lf 14295867593)) (node (lf 108203214755541699262988326) (lf 1130512368188047382) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211601) (lf 1044936278552674324) (lf 3211601) (lf 3211601))) (node (node (lf 401447) (lf 9371864809538799108124) (lf 401447) (lf 401447)) (node (lf 13758980237) (lf 1117015866312949856) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538449985582) (lf 1130496976098770982) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441023) (lf 828755800259641370) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 85771235803164) (lf 7674593220167616217120) (lf 1106053)) (node (lf 95668988559498) (lf 8412724189696705167388) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040730831) (lf 1026932871938097228) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 1130512369530224682) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695919) (lf 112155286781963) (lf 972878685722574886) (lf 1695919)) (node (lf 1466419) (lf 125355869110316) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 868438) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711434936395595868) (lf 6272559594774731063308) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120407060603027) (lf 14228217940) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 1144039658134208564) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600452128) (lf 1130517865075179532) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178785) (lf 5903651739295679725588) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079196) (lf 774704904928591900) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468229559387799623) (lf 981894682815184960) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9076870067985174806694) (lf 137999044821018) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 6493974572352735019030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 109962706640940) (lf 909815091967901728) (lf 11074117765)) (node (lf 130303739125925) (lf 1008900880973856812) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085524113) (lf 1026932872340865100) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056518695862450) (lf 1130517867491098672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 1105978) (lf 101166479032362) (lf 12013707411)) (node (lf 12416508055) (lf 475188) (lf 12416508055) (lf 12416508055)) (node (lf 51133398212635) (lf 136354072559706) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529118) (lf 8559964867118130970636) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164980977407000588) (lf 139647037456470) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 1638458) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 1130494775867523092) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 8560009907512451268628) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 954848888547131420) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 9371954901322555981888) (lf 15638077641) (lf 15638077641)) (node (lf 61030211084363) (lf 972865488697360416) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309935) (lf 747680007824130070) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1663115) (lf 9328607284) (lf 7010528450110397169700) (lf 1663115)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 8265123246295321624660) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 134705745166440) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 12886040640) (lf 972874282844225584) (lf 117108525670533)) (node (lf 34638576115755) (lf 981896874993221684) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 1144040757645885542) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 7305676342096147333132) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (node (lf 1728707) (lf 14227767354) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1103469879702585366) (lf 15638241445) (lf 15638241445)) (node (lf 3440961) (lf 7969759133148945661972) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 1008916278163537948) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 1026937276695609428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 1130507971080994852) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 891795195900248086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7527046286980976582794) (lf 125351036878859) (lf 7969930278730879074340) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1008926169741606998) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 1130534361910591562) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 729111) (lf 981896874993221643) (lf 1044949475108126800) (lf 729111)) (node (lf 69823216705583) (lf 126450683002932) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418591) (lf 16845283422) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211535) (lf 7969903243938975268876) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802187414) (lf 136348770959466) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14295834757) (lf 1144034160575987770) (lf 14295834757) (lf 14295834757)) (node (lf 131407277777095) (lf 1130522263792844822) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 891794096388620308) (lf 3391829) (lf 3391829))) (node (node (lf 7046832165) (lf 8412670146501176623132) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323533) (lf 15436677222) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630414) (lf 138001058676774) (lf 139654017630414) (lf 139654017630414)) (node (lf 774704906874748956) (lf 909828290133966874) (lf 774704906874748956) (lf 774704906874748956))))) (node (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 7453250305681208459296) (lf 1597573)) (node (lf 59926672416811) (lf 126454307012636) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071971074416656582) (lf 1117004865827684428) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007251) (lf 138000118562858) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 116557561364538) (lf 891803991993270310) (lf 14026940557)) (node (lf 1466515) (lf 11543593004) (lf 1466515) (lf 1466515)) (node (lf 123709622493385) (lf 8412724223781565628506) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105589) (lf 7305577262904345001996) (lf 2105589) (lf 2105589))) (node (node (lf 981870491076804746) (lf 1144030862041055243) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691421873) (lf 139646433312820) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345441441) (lf 1103464382010146836) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260711) (lf 828747003763834900) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 109961632186396) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 112163071557696) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032807) (lf 1130493677161185312) (lf 8121032807) (lf 8121032807)) (node (lf 3375461) (lf 720658410059857942) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1351813) (lf 981879286095626284) (lf 8781623044573571514400) (lf 1351813)) (node (lf 130304007577765) (lf 1116987273641361452) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 126457528238156) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 138000521216048) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 139647037456442) (lf 8560262121186212380714) (lf 14161207443)) (node (lf 12819259543) (lf 105558888153140) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357961290) (lf 125359358771296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118619886) (lf 693631314737446924) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 86322065875085) (lf 1026940568519524363) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 981896874993221690) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 134702523645972) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 828752501322055700) (lf 3391803) (lf 3391803))) (node (node (lf 3557072931) (lf 1026906483658801180) (lf 3557072931) (lf 3557072931)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 1130531060557086752) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 828759098526138390) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1207006483456303114) (lf 13422878772) (lf 7010555471708161441828) (lf 1207006483456303114)) (node (lf 4228243499) (lf 109962706206764) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262711230546) (lf 9150566961834990714964) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023655) (lf 1130514569895690302) (lf 2023655) (lf 2023655))) (node (node (lf 116558232961156) (lf 116561655423060) (lf 972881985465417790) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 112157300195380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 16643981418) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 8560054939110678544396) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1144037459110920203) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 125351037157434) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1103473178237517846) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 792714904586289172) (lf 3211591) (lf 3211591))) (node (node (lf 11745419427) (lf 7822338307344378200092) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 1638486) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1130514568150859812) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 1044917583902130198) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 1105972) (lf 8560262117887677497380) (lf 1187975)) (node (lf 35737416622125) (lf 1026915279752052780) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 1117012562409111638) (lf 47834326425623) (lf 47834326425623)) (node (lf 9187586568371679461560) (lf 1103509466550960216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 729121) (lf 112159515033676) (lf 127555697705054) (lf 729121)) (node (lf 11732696719620923834398) (lf 139646433148980) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 5682272796012252938260) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 16644137080) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609349) (lf 125351439925306) (lf 15369609349) (lf 15369609349)) (node (lf 131407143526599) (lf 1130534358420930582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 936830092662407188) (lf 3359063) (lf 3359063))) (node (node (lf 58826892337187) (lf 9371900838335818137628) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465227) (lf 139651399532650) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712428351662) (lf 1130517866820010022) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 85771235524636) (lf 8560262112390119358490) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 891813892027105312) (lf 1204363)) (node (lf 59926403915789) (lf 139648446742556) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076940) (lf 981896876067078220) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023635) (lf 138001058758704) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 119855827861562) (lf 8560262118987189125158) (lf 1204243)) (node (lf 11363716796102272647188) (lf 139649520484396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867454554312) (lf 9150593986731289870426) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007229) (lf 666609716973174796) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236557) (lf 123151745466379) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 954868679756480570) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589619360) (lf 693635714730115092) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260715) (lf 6272613642368306118676) (lf 3260715) (lf 3260715))) (node (node (lf 6644129827) (lf 981870486713958428) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177349128326) (lf 9150539929242110165056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659657) (lf 134702523744288) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506533) (lf 6493992586751244533782) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1138699) (lf 11543830572) (lf 828753601907441700) (lf 1138699)) (node (lf 6936768500368374268044) (lf 954857684640153644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 9372062994310682837068) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 954868683447631936) (lf 972878686393663536) (lf 1220629)) (node (lf 855785096216887446) (lf 12885426228) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825607806998102042) (lf 1144037459111002208) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443678910) (lf 6493974566855176880140) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 103914654638229) (lf 14630871130) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602263833815416992) (lf 13690830906) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134604255219359170596) (lf 1130514567077117972) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522875) (lf 828753600833699860) (lf 3522875) (lf 3522875))) (node (node (lf 6778429477) (lf 7822284264148849655836) (lf 6778429477) (lf 6778429477)) (node (lf 58829979607107) (lf 112163608510540) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609002) (lf 1103475378200330276) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3252619) (lf 792716004097916950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112710479126669) (lf 116557561364532) (lf 7969786163542802956324) (lf 112710479126669)) (node (lf 7449600047) (lf 8265060173910305767468) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262711230484) (lf 9150593983432754987092) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1693419988264583256) (lf 1130531062570352702) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5838659603) (lf 119860189937675) (lf 108863999950918) (lf 5838659603)) (node (lf 12953559213) (lf 116554004594740) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 137998776573974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 15301959780) (lf 6375596055) (lf 6375596055)) (node (lf 15369576643) (lf 136347495612474) (lf 15369576643) (lf 15369576643)) (node (lf 56631493189671) (lf 1130500273559961622) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 909828289731313684) (lf 3162443) (lf 3162443))) (node (node (lf 1035923583015338118) (lf 8412634117704157593628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802504266) (lf 1117012567778066522) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826438324327) (lf 137999715909668) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 6493974574551758274586) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1302667) (lf 139647037456436) (lf 7305703377987562766374) (lf 1302667)) (node (lf 106114751783085) (lf 8265123224305089069100) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 15033172054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007723) (lf 138004682096734) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 1117004867103031372) (lf 936857580453101638) (lf 50031738724379)) (node (lf 17114341567) (lf 14630469684) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018337) (lf 1130494775330652172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 6493929535256949604372) (lf 3195163) (lf 3195163))) (node (node (lf 123705863954589) (lf 774704901304713244) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878649868420) (lf 15435874362) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 135805726941351) (lf 1130496975293464602) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 8560262109091584475156) (lf 3440987) (lf 3440987))) (node (node (lf 90067113590792198824411146) (lf 85769021210652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 8265096220299510841420) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 137999850127398) (lf 974931) (lf 974931)) (node (lf 864776899690758172) (lf 7453223284083444187168) (lf 864776899690758172) (lf 864776899690758172)))))))
set_option maxRecDepth 524288 in
private def p37640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412913c21319f94896313861b23760b12911cdf50ac6398a910c7d10dc5448e307868f22461ed290fc6df0d65473630791cd0f2d48760178068a4371f4438d5219830e0cfa90bc6ed0f9e1b828e4c40b2391485620184071cc51b663ae80730db21bda36ac6d524271bc403952118f7e1d62907c197041d48361558e4ca393012434391c8a41704f40c54391868611ec1c85209a34209ac903c025041d48163438403080e480e71591611c4d48062dc834309660f1a8dec04b237946ae8b08e668e4f46ac8ef91c105521c9c70551ff8812385a8fec09f014a29f46bf472785521c9c8f2c2b923cd1c9e8fe919b23560aa48ef826f0d0a059c18482b91a0e358c01d91e502ae08541858259008a47fc90087270121480634386850312393454f8a8709c62a328ffc04f107a16e472251e59b0646840098025038e47928fec2a91c3d47ee027840b012146ae15491ab02da059c8f351f58df21efc37851e79ac603ac6d051ab84de46ac8f38049233a00ec8cd86950d221a14184809106160cfc15c91cb23ea08448fb91fb1c3e094c393c3f504fb01cc37a827d0dae1c9a8fdcd6302ae360a8fcc15702b635c28fbc043008a35fa8fac1a1005e071a8f9c049027a46d28f8c1bf146947be6aa80eb1b2d47b66ce80eb1abd47ae23d80e0a3d30aa470547018f5a1c028f3c2a923cb372c8f1c1ed1c3d46ae34a86910d0a01e404991aaa33b06a4107519ba33a20de41b8de503c6381241bd19b106e08d471f919d23b1472e09991cea33720dc8ef91d31b72472c0b6919aa39720dc8ef82650d0a472c18451e18fa21bfa8efc6950d2647761228249009a09ac8edc1a3041d47660f38e04a3af1bfc8eac7d10ddd474e0b3868504ca47461908308906f20dc72951cf8d0e471e0258114a36f46dc08f80491a29468e313861b007200ec1624837906e468c8ddc68502ce0c7418451a39b720aac8cdc0eb1aed29f60b591a0906f01ec04091c11c3620dc1328e3f0426379410a8d15005e01a41558d7714e604f438bc0eb1b711bee37d87ad0e2d29ce0748d4a906f20dc729831b1c7e468c0e48de503c20aa47024837906e1a145398308906f20dc8e38a7c94e7468c13782651c0a38fc0f081c91bc920de34388372336470470d807902da05ac0b38e7f1aee364c05291bb1cde4584734847b14e547363f187b494fb1a1c342816d02d639fc6bb8d93096639bc8b08a7d1cd1472e18d8e5294fb11ec53e51c1809a47028e4c3e307a11c6636b8718a38f1a54348868700f201fc046816b02ce39fc6c98db909d2138c25991b71cde0f444c48a75028e0f8c29047a98fae1ea28e2c71900e61b5c37a51bd8d0e46f28e0c26b0415466e8e08d9302ae466a0e4c1c9002a07428e0d1c11b720534343804b022a046409880b32387352c0748d76a3830534343814f02a2364c6bb91bf809646f28cdd19b1aed46f60598118a377364c6dc91b72366010c34384b3150a29040fd81050dfe1b4636891b98dde01ca8dbc11b023a047c6a58d15236b00b403451b38d0e101420091b19cd2458473751af88ce035a8d6c03b04de06840ef51ab867e0c228d4d1170cb5468e3438a5910862a5c543836906be468c53051a7807a0d2c1cd51a5802e00a40e346df8fc21b7c3e9c7d30d1d468e1e983bd1cdd4686343919f809604628cec2a91ca5466e1558e52a2ff023418441ada2fe1cd20d5c1ab035a18ba8ccc6390936168433846dd8dba1f2a8cbc63d0d45465626b81750a19464e07f812aa32319043965171a2e21cd28c1c7c30e571f5c39546cd8d9a1d9420e450f8d1e143c8c187d4a31f194431c86c9059619d28c6c7910dba1d44188518ba29a00aa3a5c6df0e9546260d1802f0395461e0bc8310a30b1dbc8c1c7d70f191cb633e86b28db71cb418886db0e9d46063f0917f8fc61ca28bec29d229f1a3c8a7872ca2f718c432f47b98f72183a8bcc7090ee31f1c3b8477b8ef61f8c38251778d0a193435c51758f061e4c39e476d8eda45ce3f1877aa2e31f8c3e047778fc61dda8b7d1690c5d45b6384916b8f8e1cb28b4c025004e14da8b3c05f030a051a103c26b040d1e3e134820888771f143e3878e886310c403e843aa2cb1b0433951638026009c1be513586a644d28b0c04f08220d4c1ea515f8156034233cc6c70cf1457606880250399456e34286c522b30b7c351515780fa02340c65155807a0e5a2b9c7ad0df515ae2b585730c5d454e041808900554546347879b229f1f1c3ec514d834a069c317514b807a10441cb51498162114a8a3cf7d1e1611c47b741958c9e19da0c7c19500f2063a8a2c49d0cf1450e31c8678a28318e43268674a27f1a145c2513d813244ee196828aa2731f3c3b2513784ce17da89ac04f08220f3228cc5190d4544ce36586a2a25f013c1a6912ea263103401e83a106960e62897c3e108160f32896c68f061e1f543eb874ca2571764312861722530b8c351512785c21a8a892c4cf0d020ef42e584b70d1e1dec891c7e30fa54486136820aa23f18c432e853d223b1f0c3ccc7d70f3113ae34084eb097e100c357511b8d02133c1de84bca233109c2178090a22f1f0488ac7e30fc1444e3188645091a197a888d11118ba121463f51118912123c625510f88961134015510d8c62197c300829aa217132c34084df088612da32dc6310cb5) (ReplayFast.packedGroup 6 0x4684056814a89d72dc48de84eb0e963554270804b0d0e058c08a813101d234aa3a5cb710dae071c39bd1bd0c4e186c01281a114fa0b22374c27b06251b5e02586950d0e004c019802f022e04640b1814a8da70b24957824501320cb495944eb96e2012c34281b509d613840b191a1239600943a58b1703762a6a275c4eb09c11ace175830e89d707c43598631252e1f143e3874f03da06d45b891bd009605c40b186e92342472c012874b24ee13ac0dd8313157a1b5c1968e0889d72dc402581b502c6472c8d080250e961a1c0f886b30c624a5c3e087e30fc21f0c3eb877d0e6e190433d8a33150a20ec52281b705220b6416e82f105de13ac10046b383da06d45b891bd009619ec34284e102e2058c8d091cb004a1ba435981bb0e962a6c5228a990da60b2c528474b8d2a1a4c12482470e3b098410746b38cf61a1458b8b15155a2bc41658abd06260bac3a687530fae1d5439b87eb05b2180435946e98c4e186c16191d323c51b4e17586e889d71c7438d87bf0fa21b4c377807309d61114223800c8e231d543e646e9852248e416c81ed0e9513865b891bd00961a1c313861b0d0a364418592bb011602340a6816b0592467494e8cad12e21ba407880eb1a364a3c6b88d5b015a095c08b82f702361d1c3c486f50e2201cc270817a8dd346f402586871aa2368c6d98d9b01d2095c69382f7015a1d1c08b878902361bd4374807307f6100420292311b4d4a760b5808d01161a1494e8da31b661ab42fa8db8a53b05ac04580eb253a4a3a95dd27316e14ade3f292a78fae1cda939c69500961a1c08a91a1015a052c02891bd24e6346c946c0f11aa136465b891bd0c4e186c3428d9105860b140b5826f061136465b891bd00961a5434386270c361a4c9508d6f1b224a9c07880eb1a364a346af9275015a0b2408c826300f246741418247255b00cc8d752a7a37a012c34386270c3636746a880e91a4e497405682c90232098c94fc079051536469508d6f03e6348495c8db69a4303ac95c8d7496e32dc46c081ed1af607cc6c892ad1a4200cc0f38d7d034249fe2a781cc96e32dc493f8b710c4e186c94f8d4d05860cb40758d78a53f4ab4690803901564a7c04580e4a53f2dc49568d2101561a54313861b256e0b046be832d03c635ec01980d1028e32fe04a92a696e32dc465f929f256e189c30d82c11afa07ac6c892b98cde0b3295bc2af1b054a7e65f8d4d250203ac1318d79249b02641454d8d8ed61bae3a486ea997f1a148e982651af20c240b6924c96e332fc5b84397807a10341a58396997f3634342869123a609946bc830902da35346c7851f253d2dc695b8d91255a34846c28b71256635f494081e304b602ac6bd803301a2046c2a781c9039a084411a8227032e33e46bf91f7040201545d5c7210f121ba25b8cd8d0d0a1a4404e80991b1635e4291850916e232fc1758baaa56f184c30d86910b2219c41668d82a56b0264959c263051548760248095046a4872958d2930e9d4ab66c192ad059a03a407a8d4d1b1a0abc3378d7d03d63642957c1a904d2083a956cd8301d203c46a68d79055e0cb4955cd7d03ce36024f8c0c5019227c294ed1bd0d0a4a72954cd710d5a35da953c235050d4a9632e92a38d1e1f0c3eb87d4a54303bc07b8d509adf35bc0758db0a53f11bc27f8c7ca53b02346b886ad253717d46bb46dd8dba1dca94cc43b0a194a5e320865c8bcf179c6f552958fae1df2578c68715fa13a457852938f8e1f12948c6f500e54a3e6c291bd1ac9477e8e991dea51b353492e8d1aa517358c944d1bd1b051de63bc87930fd11dbe3eb876ea50f18dc148829ca50b0f5472b5283841e3832940c6270c360b2293fc31b1b051d2e18787358e961cd293ec64909ca1aca93dc291053549e672b84031cc149de025820d0416009404591a08daf07d419691cb0dae341410c8dc6a37b05a48de527580961a1c0568137022d47ce04991f2a4e703ac0748d27239633da938c68504e649be20785f4a4db1f8c3f09190a4d735fc2dc8d88a4d302948fa5267881e0242932c24d049e379a8fece171c1e47f4931c15f23d548fe2028401247d4986139925f8d0a17d292ec0ad14f9496e0d081c6a36b01e403f91b4a4b3496492d8cf7023a33e292dc127023e348292ccd271af2048c67d52398c6e48e292bc07d0be9495634285f0a48b49146cd525387ea17d291cc291247148ae9158d4d029e3542913c20100e6475438d46d78dae489c6805251809e493e1a683d4a49b03ac6a6524b81d635a2924c0eb1acd491e3438e1122c2383a922c0eb1ab548c634383d124620f5c02b52438336158c0ea523b8f7e1c52919cd5b241303a469846d7843a08546e045e785561c9c36b919b0d0e35642f3814d02a2055c6cc8d7d2376012c8d091cb011e09ac01391df19fe379c1ea82151bea16e454b46d7807e010c0228d7d1bce05ac90445e78e4e3564919919b247a094c34380730dea1b5c3d792431bce47d491d8df31bfe45846fa85b90bce13a46555243809a09ac10781a3248307b46de523f9bea45846f9523d881237fa8fac07323ea0382919c09f014a48ca91dc47b1bfd48e614d81ad05b148de3f18734a46b026c28a8192a46729f46be52318d0e013c8b083d11a160f8c732522f8c6e0a6c8c1865ca45b12cc70b522b82a2055c6bc52298236)) (q (ReplayFast.packedGroup 6 0x1eb43a28db71abe0c340f982f71aea1ab46c88d769b6f46f46b8899702d635940e98d590f8a356c12b814d008a01cc37987ad0e8a023404586851b6e4a6a6dec501084136de0a6807901161ab417b8db186160a2a6c8c08d01161a142b885f883a705ac8de86270c36074c1644d79881246ca69ac7ad0e8934ae6cd86131b2d3486045828a93570c2c1088282932f1a1c20084051ad245846b34115932e079c08a89ab1c3d2bc613282c09357189c30d87111b42474c1604743801a01cc8ea86ce8e431e2439047118c4e186c07880eb1a72358c05581d1807203940b682c0822b265c0f181e7022a19640e8824b04b6095436887431b9e474c18d82ab0e22365a3a1c6131c1a474c18d82ab0e861c4669087108da3371c704804d23b507464cb81e70cb21a5434886d103a236740758d5f05564a720e8c659022a265c36881e303a22bc46e78d97055626aa578c74301e203dc4d582ab1a762bc472d49ab81d61c446b2831b1a411d0e6d1831b0599074632c8115132e1b440f1869503a202fc07a80f10cbe36c46db8d97237a184c0a28d791b3648741699259076226aa0e8c659059a34ac1738659132e1b44313861b0e86349c0e882c88e8734ac32c89970da203dc17386270c360b243a18d4503a346f434a8033015607423a1d1bd0c2647dc0a9830b1a6a1d0c6988af11c291d0e342819b0e860bcc17b82d30d5a27546c947438d0a1d0c3a387bf0f121c5437a81d500e615542049137236534d6309830b02a60fd48fb80730de61eb43a282f305ee1ab455186f10f7e1c5404786850be215540ea819b1a6a35fa551caa31b25184e0d186129a6b01f4047840f050e089c69a8e129a5719644cb86d103c634ac6cb80eb02a6355401c91bd015635ec6ef82cd0616364404680e49b23010c3428d910e8e1e2437a8073081227548d94d918d0a0bcc17b82d30d5a37046f282610be934d602181531a0b14041fd8d908da3078c0f391390da12a8e1698e1a8da3371c3688e23063a0b32368cdbd1a6a03d40748e351abe46f40b286d11b011b8e1ea8e2a8da3028c17382cd06161b44682809323ae2a14381811b018e03140c68aa3092e2a9a368c1590146010c17381230e062a1402681a3041a083c108826d00aa38fc37192050da11c0e0ac80430e0536f617386270c360b2468dc03901564a324cbc1150cb21a543498e031bde265c94f92810156346c6fe80f71b3244e46f581ed1b7a00cc068813d0a9e07240e692ad83460912950c2611bcd4a7e1558d5901d636648e991bb04e6179a94ec33b05994a5e01c928d82ca039293bc7490eb9496e18d828aa3df0124114820a9a37265c08a8e030cb2119c1d884a493ab099c2fa49979bde045470186591a5e346c07a80e901e237f46ac8d99237a0aac6be8df1008605644cb80c5059a0c2c1968deb03da09446de89d523ae379c169870385e6040c3a387890e052756701869502920ec4318868513aa26ac3be918324f5265e69780e91ab246f46be80f51bfa1a548f78cff0292048c4cb5231a42e01ca4cbc3b1132d47be69780e91ab246f46be80f11b320aac6f88159008603d46fe91391bd607b41288dbd059a0c2c8eb8de705a62a8c17983b307561d1c6fb8df30f120fe494851d7805e08b40d181c6a33b0b4c03991d7020544e619682cc9b2301cc21091390dd9346e05180a11afa46f46ac4a859c120b4c71147c5809a4aba39bd2b10625184e0268227041904562cc81eb03e207cc54287c5022a184c6f78deb1a5e0cb40788d988c27184c15787371a0f34d40748d5e8e6f0cb432f8d2701d6346a32fc0e92519184e6e58e1f1a72098c30980f11b41184e69c8d830d2a474c04c8e41050e08d411381491a0e382c09182d3137504563e28591237a184c31186930e6e04546e385531b960cb432f47378c4e186c6f78deb06360b2208ac6d70e6e071c8de804b0d2a189c30d8693255e04540b191cb23be091419682c2822b1b5c39b81c70d2a1a4408a82351c3e35be154833a822b012c957803b0d26188c36b8737038e1a54343861b0d0a052c122811504c602340ef85f50b0a46f407c86850e224a741d18bfa8f8b164434386270c361f1402591bd24ba49d40568117023204c404282c9255e35bc36b873701ae00ac1b281cc9adf1a5430986230d26154c123919c8f8b36443e28d6f1c3e0aa46f54d6f8636474c8f347c59b22189c30d82c30b22364434a86270c361a441648d6f1b8e0cec6af803323c61f1423380ef1c691f1634a869301b6035c09e801f0f8935be34a86130c461a4c19691ef0cbe154c0e28235028e036c2338711a54235ba32fc6310d0a2c2c5bc8ccb254249ec32087330e22197a8f7c6130c461a4c8f185532339478e019925aa33b07248f74d9181561a546c882af1b7a37ac019832d03a3034406b8147009208d404a81d106e601b26c8c0ab007237bc6e580330342073406b836506da23940154a8583d607c40f98659150a0b346f792b51c3d2a1632c8d911509392e32c82cc9b230b346e58da101e203dc69c8e4b15e302ac9564abd81d234e254dc037038d2a1616691e694a30b4c0ff49718996110c26f84b8907705ac3f0c26506111f1695782448da717d471f44eb81164a7a270cb7109d613848de804b0d2a189c30d869302c6472c8ef86d305851df631892968e97) (q (ReplayFast.packedGroup 6 0x3374201913e99bb037439387c5257a085c23e81d323ee053403986f30f5a1d1466e86ad1b1e49d470b4cdd83a603743e291f70e4e4af40a680730de61eb43a2821705ed11f60e980dd0f8a47dc0a68aa31cfe46cc03986f30f5a1d14179421781ba1f1439392bd04fa074c8fb814d011a01fc34392cb042e364c6dc8aa302ca35dc73f80a5236601cc37787d10dfe338c084421783a6037413e87270f8a4af4965808d00fe1a1c10b847d0b7244fc6bd8cdd249e36226bdc6ad011a01fc3438d7aa27f1a1c204928c99bb0b4c0e980dd0f8a47dc0a68b7180e61bcc3d6874505f111f68fb814d0cf6366c6bf8ce523fe05940398d5b1c2e1bbc37886f3014a1f443df87ad0dfe1be43c3847523d6491a23ac6ad014a12cc2da85af0212041427884f505a2135c23e84752245085e8fb814d0d0e1a145b882171b3647fc0b28d5b1c2e02948fa86ad08f632b42599246842f053403c807f0d0e0b4c89f86a90d5a085c66e871b0fa21bbc9468072a59b45847364cdd84f6080a10bc68716d219ec20184af096a01cc37787d10dfe1c6c3b082050406002c003819f033a084410a82170786040c89183d7023601bc66e52cb8f8a47dc0a686870cf61a14940cda31b0a33a47308e0d1cba05949408d6500e6029437787d10dfe1c6c3b092c90b7212cc1e38347020a0f14656800b02120d2426e86a704020b5410b9122a593053494086871cae458472a92c788f647d2942c0dd0f8a38340e991f7011a01fc3438199001a08041a085b9250909f6348869502e203740468685011617d4393833b0f8a09f413d8bb9164e2ed40fc8e1b1c1a4b163568e1684fb03743e2808d0d0a022c2fa8727257a1a4434a81710676074c0a692c523ee1a1413e8bb9164e2ed42f18aa31cc14b1618680dd257e03ac6b25215a42a39a41ff8e6ea5871bb403952c1a392395a95fc2af1c814af691f82511c190376046808b0d0a17d406e52bb9c7615bc713529b85a62d8a940c6870802101472b8121a2c2395206ec0dd02da04846f2cde504ba097c6f84de59c0a096c730412181ba05940b6808b00fe04847028db91cc239fc9408e1b041e068c0f18de4a503074c6c98043029a46cc03986ef0fa21c6c37f808d00f201fc34382d3033607fc10891b7020e338e259924f1cdd048606e816d03a61a1c0908dff1cba363c6718e1705a64a04201928d880e46ae8d58e6ca503338c70b819b03a6363c021814d011a01fc34380730dde1f4438d82050b7235ee9278e6c99c7022c03f820f174f068c0f18dde824303740b2816d0d2a1a1c342869119c60cec0908d7b256a4a046cc8df11bea37ac3568ba6a503022c0f38dc183c61b425d3c30d09662e9a6bdc1d32555048667181d302424aaa671c1d3011a01fc3438ce309c235f46bd924f24d535ee0e98cfb8c26078c6bd4ce381ba05940908ce31b32078c6954ce388120534021807302424ad437987ad0f0e1bb43e786e101ba05b4045807f19c64a043568dc10966384410591ef042233ec68652818086022c03f8e0d041647bc1088cfb1a11370606e8165029a023403c84f109ee13fc2808dc11c1e38549468e129b83074c04586950d0e1a148f7814702ea2832671c409029a010c0398121256a1bcc3d687870dde1f443b080dd02da1a1c311861b0cf61a141c3858f1b82338c6f88df50d5a12cc1a183c716de13d42788ca90a5616bc168847908e613ec8914dc18812053402180730dda1f3c370808b00fe158c6e0820b23de184c10881e319f633f26e0c6870d0a383470886ad096632a2090c409029a010c03986f30f5a1d1437787d10ec21c6c37f80dd02ca05b4046807f0d0e493c0218409029a1a1c33d8685132e35446f88dc119d2395c25985b916d2080465683c5078e0b5435381209aa31ab46a6c2d305f1265e34389971b45337e2dc8b68932f369c16985b909662da206ec0dd011601fc6ac89971ab6083c0d181e31aa9265e06e808d01161a1494d80dd1ab209546b889972502074c6a6804319be053404586870cf61a1495a8d69096616e46568b690d4e1ab416a8d65244a354403986ef0fa21bfc38d876104020f141e381218ba600241a383492246048408252b5811a01fc941c687249d4a06045807f032e066c1078d5a9b97382c3098dca81bb0374940525b811617d26cec5b91c19037604580dd01d64a0c91280790116079c6d0925b1b391ede3eb87b70c1d4a7e0cd82d3253b08440ff528d874e10e2941c0eb01ba022c313861b1b324894164528181ba4a0293ac2d305e5476e046808b24bd3706045807f032e066c9414d9787da01aa693c5550bf133ee08f8054923f386c3098de48cbf17e471f41d38c4e186c8de816b0592074c0b1808d01161a143e291db0dae370432f46d78d22011402080471b3634047089247239211ec2908e130a02247a32fc7c503a6058c32f80eb1b35197e0e9816302d646f40a6807f0d0e197c0758da319f6349c12b80ad00e6045c376811b0f9e1b8402a821104321b5c6cb523f84ae09347114cfb99f649d469346d783421b5c0e351db83a6058c8eac0eb1b65396e046808b0d0a0ffc2018e671cfe38d62c085f89c3f16e47364dc78d0e48fa6e0c4090bea46ca6dbc25f1c3535d62aa81de83a746f46b8899702d635940e98d590f8a356c12b81631aa2053402280730de6) (ReplayFast.packedGroup 6 0x1d847068e0f248e366c70b8e1b07821ab41eb84f109ee140427f8e131c2a0e9c21946a9829a01e403f868702361aa437b8cdd1caa368c8b0811d023e395c69d8d090b7200b41e283d700d53376343868505a633745b78b6922c233be3568e1e8def36e473091b705a60844084800703fd1aa67068d9b1c2e386c356817509e112d637b8072895f03ec0e980dd0f8a47dc0a6808d01161a1c257816502ce0bcc89f816f0da60b4c03986ef0de61f443d686ff0e361d843a291db236245848da91d5096a029408144b585a6067413e8e6c833b1344169867b0d0a16e425984b5077e2e141018205078633bc354819ca3ab35c42598d68a36b39fc25983c6a3631f140b782d31cd209f4733513fa27e095c12c8e550cbe398289fc7c51c1a383c32f8ce29a8b338c92c4cdd8236369408e811f1a7a342c90e91b519ba374a257c4af1a8a47546b84d45895e1a1c2598d4522c2396e9258da69a8b03ec4cbd2491b4912be06e80fb0da61f140b781d323ee0534343816d05e60b4c12b8073095e1bbc3e886ff0e36476c081800703fe081410889971cce39fc8b08e1e932f074c06e87c523ee053403986f30f5a1d1407d819f00f2022c25983c70d5a44fc17a46d3811a022c343925f1af2399c72d92cc895f046c06e87c501f605bc0b682f304ae0b4c0e991f7029a1a1c03986ef0de61f443d6871b0e8a476c2578e671cfe36cc8b0811d023e39b46a28d110b7246d41088202895f0bcc12b82d30d0e12cc1e386ad05ea05cc6d29161132d0f1e34391b085e71a1c72a8e5d22c212cc72b416fa45a491a07dc3c70d0e05bc07d8b6b02de480210bc0a51ab505be8f682f323b603743e2868702e2059c2578e0d1cc24ad46b2847b1cae16e42598c7281f703ec8f686d323b6074c06e87c523ee0534900821700e61a1c342816f23fe466a10bd1ed05e6074c06e87c523ee053437787d10dfe041405282171ac9496670682591cc148068f680dd03a605bc1548da101d647b4046807f0d0e35c4259924f1ad147b617986d323b6074c06e87c523ee05340b68e5d1c1a398412c80730dde1f443b092b52402395a07dc2f323b6074c06e87c523ee1a1c07f80fb23da05c40b28167095e35947068e6108f6096463985b9259147fe12c8d5b1c2e11ec63985e518f147b68f6816d01ba0aa48f351ed82360bcc36991db033e074c06e87c523ee05347068e611b46096408e811f00e634ec68486ef243a46d43e88dcf04221b3c38d9284a36747dc343868523662dbc08480a5255146ce55182d31ab6385c356847b09e90bce045819f05ce0f1c17981650c4e186c89e82c2878f476c046807f0d0e493c6db42f3878e074c06e87c523ee1b4c0a691db19c601cc37987ad0f0e0bcc70d8e131b3646cc70b86ad0a0213c2179c2f303a603743e291f70da605348ed8ce300e61bbc3e8871b0dfe067c03c808b05a6040c00381ff04220a1a8d9c3c703a603743e291f70da605348ed8ce300e61bb43e78765011a01fc3438e131b36385c25985011c22106c6b1c3d707a10bce0e980dd0f8a47dc369814d23b6338c03986ef0fa21c6c37f807900fe046c1798d6324b234c41698109000e07fc1088d7b806201a2698cd9b023a34c26b1c2f303a603743e291f70da605348ed8ce300e61bbc3e8871b0dfe358c1698109000e07fc10891b29ac7046c1e381d301ba1f148fb86d3029a476c67180730dda1f3c3b2807900fe384c6cd811f1a0200b403583d702ea106a179c0dd0f8a074c8fb91db19c61b4c0a6807301fe067c37987ad0e8a0bca673c3d7083533760cc929c85e703743e28ce3029a01e404582f2878f074c06e87c523ee1b4c0a691db19c601cc37987ad0f0e1bbc3e887610dfe1a1c33d868519ba36dc8f68e1b19ca38441a18ce71b36358c6bd8e170d5a12cc1e384f116de041427a85b50b5e13ec16880a908f2448a6bdc0dd0f8a046c08e8d31005a35ea8f6d1db19ba36dc16981d301ba1f148fb86d3029a338c03986f30f5a1d140cf807901161f1467182f39b620bca8f5c07901160a1a8d9c1d301ba1f148fb86d3029a476c67180730de61eb43a2819f00f2022c141830b05e526ae0ff89ab05e544fe185828296c31a1c3428b6f16c212cc71ac47b1ad136de06e87c503a6365e270926b1b2536462dc83c69af701e403f8d969ac703743e28d9b03a635fc34a8d01028e047c70b8a0d8d0e1a1435684b31419339e0a681651ab6385c23d86ad096613d2671c2571b6d3376046807f0d0e0f841e846d3a3b6101c2028e7e895f39740b38db288fb0aa472642178552358a0cfc217033e388c0b3816d23d9067e10b808d01161a140cf92050da5067e06e87c5042e382412b81d31b020b4c67391f7029a023404586870cf61a1403986ef0fa21bfc38d876108fa389c8b08e2b077e197c71f85b9170a2da4102820307861aa425784b5033b067c0ce86e38ba6448a32fc6851c690efe12b82d30012002c08483bf040911f60e980dd0f8a47dc10b8e0904ae053403986f10f7e1d64046807f0d0e11f471d865f071a0d041a186e28cbf023404586850aaa155c32f447d8de61eb43a281d3042e360406e814d1b2238fc71b87c51c12095c6a8427d8d5a0be210bc08d01161a142fa827d03a603743e291f7029a1a1c33d86850e4e4af4940821701ba1f1439392bd08fa)))) (q (q (ReplayFast.packedGroup 6 0x2e063548d790086056c02d8cfd0daa096403986f10f7e1c543ac86ed0f9e1d9430d86871af64584311858f01ba1a1434884b123d248346d88b8123aa2dd672a91d31b4a14845ba51d58ac636f46f891d31b3136c6021815b04b201cc07f91d51b614836343916101ba1a140b78e5506120c6c72151e99cc239928eac6ed0f9e1c3c06e91d502f739540bd91d30a0236926d8c0dd0d0a37c46d88308a3ab1bd43c487af04b24832258c04f0d0e12c2730c259248637da0bdc6851caa0c248e9830b02f6369267ec6a91af6016c0ad80430d0a0b4c9248e050336095c343804f1af201cc37686ef0de21bcc3e787d10f7e1eb43b2871b0eb21d140ff8cfd1c7e08541a68d1507ce0f4a67ec68722c239a40278d7901ba0be40b78e750963102c04e91e907a905be027868709d2138c1c5841b06820f5c1e9405b8d52016c0b787c51c1a1c9c15c91d3248905be6bd804f0d0e05bc25886a900b61b546bd80dd0d0a33f46f2825304ba0c246f58db1863637ba67ec687009e083c01483d307ae068c10582111af2056c02180730dda1f3c370805907ce33f236ad19b1cc112c602d86871af645843548d7902b6010c70d8de71c1a097436a84b08f77013c343816e89631be48fe8d5b0556382a02dcd7b009e1a1c02d816f811e493a02dcd7b0d521a1c02d87c502de44bc25884b30ac31f1470d86ad0d0a15845c442f58f8a338c6d882f48ac31f147098d790086056c67180730dea1e243d786ed0f9e1d9470d86ad19ca19ec34282d10bd215742b0860f0f761ecc3d58cd9083a172c2e1405b8d520b9c6f286871af6013c6bc815b00861a1403986ed0f9e1b848ea86ad245a082c107802903460f4c02d80ff1711016e1eb821100e61bb43e786e10d0a016c67e8067143d33f667f81e319f948b635686a91af2010c0ad82e71bca01cc37a87890f5e05bc6f3920d8ac617a28eac04f00861a1c70d820b041e084401483d307ae0f9c02c8d149aa31bcc3d687451aa239ba6d9c07d051535ee35484b31b664754708920d1cae09bc1328d7aa3ab020495782611af536ce25986a91cde35e40ad8043236a384412c80730de61eb43a2922d1b66395c39382b923a647540758da6a4931ab45c44b758a022dd2916c0dd0d0a37d46a88e571c8a0c226a8c25902b63542722c1e71c8a0c6c715520d896636ce73782d30da71ab43428b888d531a1c35486d3241a47b43698db3241b099c13892019c6e47fe0f38dfe9b671a146d985f4a3630fdc1a1838c9b671b4c7368e710106105473391b11cba2e9c70b8db3241a47e26d9c6850da639b41a183f71b66387a8ddc31b1c9936ce73683f700861d643df86f100e6093412a8e371bfe474c15c8db301d647528d8c6d3082a399c1a1808307ee010c3428159174e385c12b80730de21efc3ac8e1f871a375e2aa85f0974f4abc5d346d38da609c4133808f010212cc343924f1af738ac5b0c1e71be91b4e342926f0d0a17d46eb86d31af612cc0ad80430d220fd420a84131cc6395c8d891d516c2029423d84e323ea2d54126852123a638aa6bdc4b30d0a17d40418413086710cc70846d38d0a49bc3694d75809a083c00d8e1e8da71a148ed86d304ae46ec259815b1bae010c34291d51cd602941fd80730dda1bbc37887cf0fa21efc3b286ff0e361d6408185f51cd60fec041808900fa10547318d751af607fa8ddc68524de46ea70fc6950d260134105820f0122068c70f51bb9bae1a14369825723b61a148dd85f4a3cf0fec21084df071d46ee02184b31cd6056c1fd80730de21efc3ac86ef0fa21c6c37f86ed0f9e1d9401c80dd010601f420a8e631aea07fc6bd8103013e03926bac1970016066c1c68d751be935ee08d82111af639ac1fd86850d260fcc68680531686138c20d51b5809a10ce95784329baf46d46eb91bb04e6479c72e51bb9ae2479c72e80eb1b6646ec72651ed881e497a8f4c01d0121375e34386a91bae12cc8da91d51cae09cc0758da7237639128dad1b523ce483472e51e785a6385c02692af04da2e9e1078ba71bfd476e20985f4a36b12cc6eb91b4a36f09cc2fa51b58d0e1aa48d8ce570556391270fc09704913856026826d041e00a4343841307a9375e16986d29b6f103c66ec6850dc709b42fa46d389661a1c25786a9809e104c92744af9c220134957826d0867083c6fa81a303c6375a10bc5150871074e34386851c1a356c70b8e1b08f61ab463c419f9a2a472473a40fb9cba396468484b32581037606e81d3011a022c34380fb033e361c8b0865f1b6d067e07d81d301ba1f148fb814d011a022c257819f02ca059c89f86d300e61bbc37987d10f5a1bfc38d87610f0e385432f8433020a1aa410b44338d0e38548b0867b0d0a387c66e8433014a042416982d519d2397472b85b91b220f14656800b068e0d2426e86a70dc6080266ecd7719ba398270fc6870cf61a146728e0d248e356c70b8e1b0d5a11d46564e159ace383c72a8cdd814a0b4c08446a9820a041c05282d31ac910ce6b28d69077e36420cfc0dd0f8a067c8ed808b011a03ec89f919b04b247a20cfd1db01ba067c07d86d3095e074c3e291f7029a01cc21982a902da479a219c6f30f5a1e1c37787d10ec21c6c37f91f7029a023403c86870d52041c082800908660b4c72a8e6122c2364472b44338de61eb43c386ef0fa2) (q (ReplayFast.packedGroup 6 0x1f402d804301ba0024084810503c60b4c08d8dcb095e33fe196818a895f34ac0ba842088fb016c34386851cce37cc73486ad16de0b4c707861303c6374a1c4c15907ea023c0418043082610547318df304b601cc37686ef0f9e1f4437086ff0e361d841c483c1077e383c0bd820b1a16084402c438984b601f4041804307ae0f74685817b0062383c94f806c833f016c02186870c46186c342838707f2067c4ea8de50b1e0e2472e8df10daa056c2b1807319521bb437887cf0f7e1d943ac842109ca12ba1c4c19f13aa37941fc805b008603e406e868702b201cc37786f10de61f443df87ad0dfe1d643c384af08fa02641c4804f07aa0074013809104c203948d943898de21efc3ac86ef0fa21d8430d83870c46163c1fc805b00860e241c68d552446158c1e08d9107ba379c0bd8cfe9aab1bc43df875907f2016c30d83870c46163c1c4838d0d0e39fc70280fd08da156c1698e7b1d060ec459643898d0e1a141a183891cda39bc64cc6ad195111f61fc838713aa1bc43df8759095e1bbc3e886ff0dda1f3c3b281590c36188c2c786871a623264027847d07a1326620c86910a420fe464c838d0ac637fc6de8d989a631064348852100b61a1c73f8db901fa140494d4c9980b6010c343800906860e240828da702ea3262257c38707160e3c1a083431c8e488c737419f87f20e1c02d80430d0e188c30d8685033e39746f8815b095e1b546f2858f0ac601cc65486ed0de21f3c3df87650eb21084272838e895f023c1fc805b00861a142098e57068612bc3aecdd7236112be3ab87590fa21efc3b086f1078201cc1ee82551a1205ec706419f87f20e1c20c804301ba05642578de5082e01cc37686ef0f9e1f443b286ff0eba3554698808901061a1c07286eb004e13dc0cf4d318112016c06e8d309aab010c0ac80730de61eb43c386ef0fa21bfc047808300b603e48d98ba70c2611ec6aa81e31ab11d7637887bf0eb21bbc3e886ff0dda1f3c3b2815900fa020c1fc805b00860374343838b071e0d0400483d3021204141eb82d30236106c07e84f702ea158c0c68d98895f0564047808901060fe402180dd095e387c039825704b637fc6f3847b041e356401280e48dd701f4313861b03260cb416044af88260564047808307f2010c8f3807304ae096c2578de7068605ec105838b19fe08443ae83dd0dd601628f3c6ef0de21f443df86ff0eb246ec1c54e1f8826023c1fc86850dde1bc43e887bf0dfe1d648dd8e1ea3ab0224698c0e502b2023c0418043004a027c055820f021204141698d30a377056402d804300120d0c08482d3095d39f693086d4829f03e40a7922b0572368a730c09519f9391e3438ddf809e0f526d8c25304ba37aa6bdce091ac7079c6f34cfd8076098c0484ce79a1e05ec7094b81809e4a0a32fc2710cbd275634289d4833b1a140ce4b7584c6497a48fc1e703d64aea354c159008649a2179c07d011e0a1a0cec2710be903f670d804d255e38140f1891e81f7094412d8dea80b71aa402d80fb01fa065c72e816f82de06720cbc04302b20b4c73f82590d0e4584733840700e61bc43df871505e6065c71b8b750d0a2e242ef8b8296eb01cc37887bf0eb21bbc3e8871b071a07cc0f6800b1cfa377c0ff81a10a9e00dc10881ca832f1a1c8b08e7f1cce101c12c80730dda1f3c37887bf0eb21c54179803b0de61eb43a286ef0fa21c6c3b280dd04c612c47388b75071a15540ef8197040a177c17c4b75809e1a1c1a087bb87a611f61eb841c85e739fc12c8e67248637fa07ec05b01f6385c02792af1bfe03f40278261174d05ee13091ee81f7016c73680fb1cba05ec0cec47d1bfd05ee02d816f81fa0374342826523760c2207dc6a900b639fc201804302b2097c03986ef0fa21bfc38d876101f61f1470b85b905a606741028007020503ee354805b1cfe100c021815904be01cc37787d10e3637fc07d8e170b720b4c0cd820481f7016c6ff86a91cfe100c021815904be01cc07d80fd83ce38da07dc04d0dde1f4436786ed0f9e1b8402d804304c247bc105820f1a2208440cb805900aa0eec07e800c80b7016c3548d7b0f7605bc36a8259009e35e40ad80430d0e01cc37686f10f9e1efc37087650eb205ec3938e2305e609f472c8cfd01f51b4e10a8b8082f71aa46bc804302b6016c6bd87bb02de1b5412c80730de21efc3ac86ed0f9e1d9406e8263096205ec36980dd09621a1c8b086850d22483413e8b748e1f013c3438ce682f7037413184b10086056c12c80ff02f61b4e72c82a91c8d05ee13180730dda1f3c387868722c203740bd80730dda1f3c3b286f10f7e1d6413ec04f0d0e108420e84df07ae0e2c1a083d282df056c02182d304fa098c0b7427d84ae09f40b7c6d302dd339e1c6838f0682137c0cfcce707a505be6bc825700e61bc43df87590dda1f3c3b286e10d0e45843428e691c7e067c0b78b88833f013c343819f1cea33f610a840b1703358c02c427d9af201cc37987ad0e8a09f406e84b11af201cc37987ad0e8a1bc43df87590dda1f3c3b2868722c239a473a816f05f11eee6bd87bb00b61aa467e86d504b21a1c6bd91611af2056c02180730de21efc38a8b811b4a36c48978e609b6335e4021815b0daa096403986f10f7e1d6437687cf0eca36c42b191e69b6337c42f3c5e71bdd36966f981e71c4d) (ReplayFast.packedGroup 6 0x1bbc3e886ff0ac201f402d80dd0d0e342c23a8e1705a62daa23ac7c50076010c343867b0d0a1ab45b78cad09e20b4c27b8501248e339423a8d9b1ab603940c6809f2451158608a856102b2055c95f8d648ac304543e282ef1a8a158472e81150f8a0bbc6a2804300e61bcc3d687450dde1f4438d86ff0ac201f4131805b0e220b4c084800713551c463e28e168ac30bbc08a805b008601cc37887bf0eb2158436a92bf0d0e1a146b2847b18e60e3c2ef8c788ac3010c03986ef0fa21bfc20c8387082e020c02d86870d0a15841698b6f165a041c08486ad0236027c051834d1a960f4c01a836701a5158637987ad0f0e0edc20c811500b603f427a84730ac10bbe08a87c500b6010c343867b0d0a104c20a834105de39546758e0f1cce398c169825716d22dbc03985b30b761aac37787d10dfe1c6c3b0810702120efc37bcd2b07810d060ac815b1cb90bbe021834100e60bbc37b82571c811bde08a87c505de382a1a0c41306810bbe209807d022a098c3e2804305de0d04039913b1b46095c6cd42ef883204543e2805b00861a440b88521068201cc17785011cba095c70b42ef8d0e1a145b18ca1193607ec1778e0c868304541318685033f375c092c6f10f7e1d6437787d10dfe46c41c691bb1cad04861fc8cfe822b0374342811504ca0c2418d91d30e22368208ac05b0d0e04540cf83f513aa49e40928120833f045472e819f022a396404e8ce91be2016c02180dd0d0e19ec342815b068227546f286d500e61bbc3e886ff0e361d840928e55007a458472b855f01220984706819b0b7236445b48cad04020f14004834706920b5435385d3020a184e26e91228abf1a1c0268d9d1271049636a8df10d0e188c30d838702490d060cf81151cb237c402d86870c46186c206840f1caa163c2af86d4822b016c1a0811488fb1a1c90a912f1cc90d0634383411af239fc2038403259a36e21a0c3f513a904962c7855e822b067c02d80dd0d0e1a1423e89d5022a37fc6fb8e050d5a02745b789451292024416992a0822b0564021819f08fa27546f280730de61eb43c386ef0fa21d8402d86870d0a04941c391610c2604541698b6919de2dba08ac68722c20e1c01e80dd06820454923826123690d067388e17013a0f4208ac03d02b2275402d80dd0d0e1a14356894909e20d0404882611c2613dc02d8043022a0f041eb8436868303e434a809d012a02646738da9028e047c50641158d0a1a1c5f0803d0c46186c1a0839f0b0e168408a8cb28c27056402180730dde1f443b0871b0dfe016c3438e7501fa0f1c04e82d303360efc1e088a3020e07fc1eb8053023608440378d14824b37940cf805b0d0e188c30d858f1b7204942afc563194d049637787d10e361bfc0ac805b00861a1c33d86851cfe33c473a80fd013a0b4c0cd8b6916de041c08481ff16ce1aac37b80a30152029c10885cd0abe448c6a5812523e6345223ec19f00b61a1c3428d111bca366423e840d1ce237dc73a86ad16de0b4c709861303c6376a6ccc159008601cc37987ad0f0e016c34386230c361a141c3858f1b3237fc6fb8e050d5a13d4654846d0aae37f45f083b31c0536660ac804300e61bc43df8715011e020c02d86870d0a36642b18b6719520b4c3568e17241e07526ccc159008601cc37787d10ec21c6c37f805b0d0e19ec3428e7f19e239d407e840b1aa20b4c1df8b6916de041c08483c10b6616ec3558d2b89ba02a405391229a23023c0ac819f00b6010c06e86270c36104c20784151cd639c46fb8e6504b601cc37786f10fa21efc37f87590dd60e446b591d5227a0b02375c6851bad12be3e8876087a3013413080908713013c1e8419f8832016c0218687033e0e2467f84af1cba37c472a815b22c2395c4ea8de50daa01cc37787d10dfe1d843758ba699ff1a1c1fd83f7235512be0ac8389033e016c02180dd0d0e1a144ea8de500e61bcc3d687871b7200f42578dff1c0a1ab45b7894909e20b4c2808de71b32098404c8090895f010c0ac80730d0e458437787d10ec21bfc0ac805b00861a142578d1105a62dbc083811b19fe36446954cff81ba34c467f8e529a231a1c8b086ef0fa21d8402d80430d0a03f46aa8d10895f1bbc3e886ff0dda1f3c3b2815900b6010c06e8009021204140f182d30236372c2578cff813233fa6dcc6870d0a399c6aa8e688713067c02d80430d0e19ec3428083011e0fd41c48e5d19d239540ad9161082a395c6f286d500e61bb437787cf0fa21b8437f871b0ec22e9c004800b068e0d240848db91c1a0b542dc8cad04020f1435385d31b7b0f648914db982f6082c684821107ba01625d3cd91078238341ee817b1a111bae343916100b6010c3498341001204140f581e30236397c6e783a50a9e00dc90e83f306fd0e261fa819f00b6010c06e81590712379403986f30f5a1e1c23e8ba70dd534ae3568e6c9a2339b470b83c102f60f746884d0b8dde1f4438d86ff02b2010c1e380fd077e34aa375c15907ea37fc70286ad09e213dc28086eb1b312e9e34391610dde1f443b0805b0d0a342c6958ba71aab1ab46584ba787ea023c041805b00862e9a695c6ef0fa21d8437f815907ea01f4041805b00860f1c07e83c105a60f5c1ee81071a2a046c018806a974f2e9c7368d911c2d13d635684f49a171bbc3e886ff0dda1f3c3b2815907ea))) (q (ReplayFast.packedGroup 6 0x49439388370b1e16ba092c341022a04943e28d4500b6053a2f2c2d307b1049607e811500b60e1c30d86230b1e04942d791d8824b0e1c30d86230b1e1a1c3428e231bd638fc71b86ad0ac632a208ac1150d0a46dc08a819d068204942dac19f07b20b4c168c1e71be1067e02180fd247e01cc37787d10dfe07d402d80dd0d0e2a1444f8109013e02942f2412581fa067c09280fb049e37c2092c19f022a010c34280731ac638541368d270249067e07e8e231c123854136819e822b03f416881150e4e0d042da46a79cae184e2dc8caa8b6b016c07e82d10f8a04543938d45029f010c343867b0d0a01cc37686f10f9e1efc3b28759029e0f6416982d50daa33a46588cab084210742db85b10bbe13541c6838f0c920d1489143d980b60bbe3438b6a829f1a1c3428e0d1c364b14658411585a204541a082b923f1045620982d10f8a023c07e805b0d0e045415482b9029e0f6412682ef18e607ec5a943d9808601cc37887bf0eb21be41ec8e4d0b6a38d2177ce3708f6357a0a7c3871c2e38446ad834323fa11ec37e927707150456209808f01fa010c342814f08260b443e2808f01fa010c3428e0d1c12094408a42d1870e016c311861b05a2163c17781590daa16be3438685196232ac2ef8ca685df03f41688613008601cc17786f10f7e1c542d788372486179a2d7c0fd05a2184c17781f500b616bc8ff83870c36188c2c786871bd62a1471f856316cd16be07e805b0d4e079c6f885af1c091a9e71185af1c7d184e6f28db1106d0bbe07e808f010610641688d7b041e00a41c3804300e61bb43e78765082e1a1c3dd42d181fa0b440ad920085a303f417781f505a2499412a8dea85a30374342808f05a20c2420985b51c8a37d22dac04300e61bc43df87590d0a1d72177c08f010603f40218d7b041e068c2da82ef049e4902177c08f01fa0bba2f2c0e51abd16d6047841300e61bc43df87590b6a49542aa81e7236237d22dac08f05df37046f542d18826023c07e819f1be2079c711419f81fa010c34280fb0229053e91f8115833e01ca07ec05b01ba1a1c342811500761f1413180fd07ea053c177925f0b6a1b5420182d1013a02444a485e3127116d66bc8a0c85df053c1fa8263070e0ffc16884b113aa4852168cb811cd5053e1fa83f907fa0fdc1e3865f1702398a07ec115029e0bbc08a82630f8a00ec02d80f901ba1a5434380fd05a2474c15c85e524be466c92285b5013a12c404880491272051c2dc88131b4e047c68645e58b6a10344cb45b59b5203ac6b542d181fa0bbc08a82630f8a00ec02d80dd0b6a497c3098b2d05a21792309ce590daa02742588ba701210b4634382d30b5e228c16845e58d0e1a1470d8e0d1c261ab404e8949012116d60b78197069216d42d789aa8b6b39642068e548b5f1a1c34282d30d5a2dba1a4c16f1cea103473441979c261034707416f881e105473240fd80b603f40cb89d502dd065e07e81150572474c17787c500b6065c0b7d19b0b5e0d240b745af81fa045406e826305720bbc3e2805b008635ac6ad84b104b235a40398475095e1bba1a4c0430d0e1a14052847b18e631e42f291f4832f010c3438691081e0d1c2908e131ad60d24052847b18e607ec8fa40fd85de045413187c500b6010c06e819724be351403986ef0fa21d842d78b75008604543e2826305de065c92f8d4500e600ec02d80dd0d0e1a1407e82d316de228c35682d18122027473a419785de04543e2804305a20d1c6a280731cba1bbc3e8876105de065c1a3c40f1ce10b46177811504c61f1402d804301ba0d1c6a280730dde1f443b082d10b5f383472c86d5096211d472b42d1808601cc37787d10ec21c6c37f82ef00b61a1c33d868501fa0b4c5b48b6f0212041c35686ab0012001c05480a719e239d489781ff1aa217342dd8613078103f637987ad0f0e1bbc3e8876105de045413187c500b6010c06e86870cf61a1407e8e1319ca1ab427a84b116de32b4278847908e6384416885b50b5e0d0c1e084d522450d1e02186870cf61a14209840f1cd639646768e130686095c169807316d22dbc37785b30b761aac3e886ff0ec2042437b810685df0454177814f82b2053c8e9834085df0bbc353811485df0bbc08a8711068e06745968e5c974f157c72b4b2d8f8a283602d89ab8d0e399c70b8e7f22c20b4c66f8e6c868f010c177811504c61c4489f80730dde1f443b087c500b61a1c33d8685135628346748e0d0daa39548b083471cad1c4617781150f8a016c0218b2d0e22351403986ef0fa21d845ba8e0d0daa11d45c08e5696eb1bbc3e88761032f04543e2805b008639fc70b819708ea39b2596c2ef022a1f1402d80430d0e26ac6a280730dde1f443b08a0d1c1a1b5423a92511cad2836177811504c61f1401d805b01f203743438685141a026404888a312921ab45514a0d8de61eb43c381150f8a016c34386851a621ab45b784f105a614046cd49ab85de1c465ba811485df045417786a7a3a60aa48f24561882a390a23ac3431b210f661c58009068603846b443498d0e1a145b78b6309ca2d4a177c3410ac204543e282ef1a8a016c02186870cf61a1403986ef0fa21d8423a8ce91c1a395436a91611cae39741a3c5b9174e2da465683c5068e0d2416a86a707b20f6c8914475822a1f141778d45008601cc37987ad0f0e) (q (ReplayFast.packedGroup 6 0xe441a481970b720f14731840d1cd50e4604780a90f8a0e448de86870106037408c809f07ea189c30d82c3077e12c47388d6b1c2611ec02291f4877f023c00384e1227a49141df85b91cb50efe38b8d768723001c27080dd1b16364c258926a868f001c0a7808f010602a406e868707220efc8de8119004a02b41078347078b45842588e64877f362c2068d868723186c0548623070e163c0a7808f000e0374342817b096239d46c58df71ce2158c8de86ad1ad611ec646417b8152189c30d817b059f46f4164417b800e13846c98d7d19f649aa0a7c08f0112020c054800701ba1a1c16780a7077e1f14671817b237a046401280ad03be0e442aa87c519c6001c053841907ea138420b8395078a011403986f50f121ebc8e185b9029e04821e2c6851c36385c3568bfa877f001c16780a701523794047808301ba1a1c0bd91bd02320094056820f068e0e468b081ff83fe359a1a3c00709c248cc8e185b902dd05ee1fa808f0106001c27086871b0e364c8b0926b1b1205ec105804719f2084403983dd242e01621a0c3f5001605be0b78d68859f189c30d80a9059e46f406e808f058644f493942f58b72356a168c0730d9a1bb2167c3f500fa023c00384e10cf633846c9825f05a21f148fb8d7f24d616dc2d880a71b1e01cc35686ed0de21bcc3e787bf0f5a1d943ac87450f0e09f417a84f109ea0b3c27c847908e6448a168c0071b260e1c34386230c361a142c78d7d0ac6363c64c80071b2635f42b183870c36188c2c7825f08320fd434280a7082e363c356896900e61bb437887cf0f7e1d943ac870e815302a400381d3a51e3614343804b01ba067e08c80ad01d234ea07ec04b239e046400c80ad033e0242054c68504ce17d400380a7082a104c1fa80830152095c07e826701ba1a1c16881d31b1646f408c8d6b015a0bbe0748d4085a3001c06e86871b0e46f408c8d67015a07fe0748d3c83a7001c06e868700b636248de81191ad202b40b7c0e91a7d02a607e80a90f8a05ba0cfc0950132052a0b7c0071afe04568de8d5b0d0e012c06e8119015a482207ec40f13a902a64ea8267000e020c209841501fa02a421980a704b6011c1fa8267000e01cc37887bf0eb2016c6c583470dd646f41c88d6a8153001c06e86871b0e02a470740fd800e03743438d7d1bce02a69038118814f05740b08d71237a363a02dc6851bae002e02386d92361001e07e8007001604548cd87270152079c91e400b800e016c3438685001604546bc80a705a62da45b785e31cfd029e0038115014e1a1c93c86d522c2101c23e4115800e0454138868524a504560b791ff022905be003811503ce371a08ac0fd000e05bc08a84011c6d05be00380fd080a38da005c007001635e473f84070806048634391aa8153481471f400b800e002c05492470802385a054c4051c2d002e1fa8cdc800f03f4054800700161c9c1ec400b8d0a001c13980a70152002c12683bf24de010c6fb82b9033a35ac0b78347014a055c963400b8152029c00392711c2601349578120800f02a405380fd00b6010c3438341033e1f1495e80730dde1f4437f871b0ec2001c0e982d103fe396436a8e5522c2395c2af85b91b220f14004800b07ae0414100811b04220854684809700dd0b460e98007014e0d0402180a901fa067c3e292bd00e61bbc3e887610dda1f3c370805b0d0e0b4472c86d508ea395c02791c908161b4c68442d18bca074a0ffc2d305dd074e003819f0f8a016c70d8e0d1c16197c0cf800700b61f1415781d2800f029c1a08043015203f40cf87c5257a01cc37787d10e361bfc342827105a2001c72c840f0bf215c40f98e5e800f09c4053805b00861a1c16988a30212041c00380a3023607fc1088215042647b46a08d0f1bb60674019807d00d10b4613887c50d0a384c20785f90ae207cc70c419f81520b440cf805b0b5e0efe0f380a8824b1a14092419f868216d4054819f1b6e358a0cfc0a9014e04860f38df68153029c07e805b01ba1a1c71780a9024238fc3938deb033e389c08a840d077e38242dc81eb1c760ea45ed43bf84d635d20cfc7271bd638fc34a86870c46186c34983870ac6163c6528b6703c6067c0fa85b903f238ac54191c90489067e704826b0da1048605482e7014e03f471785dd081e39f2054c0fd015203f47118159014e38bc6db819f1c11029e09080a6822b1a1c90140a781fa029c1df8727022a0f660f385e6822b045407e80a7077e1c9c41b8da51bd60f64704826b1b810f6634391611c56016c30943bf814e045402d83bf0f8a16ec1ec865f8ac226aa1ecc0a7077e1f1402d81150b7603e41ec45bb8d0e1b5472a8e0d22c21a9a1dfc3bf05a2016c05381e70b5f38142b08dfe87b32a8c1ec45618d0e1a146aa43bf81fa029c054c05b0d0e1a1471180a91c7d053e35685e88153355471b40a7822a029c054819d05521582054c0fd015216bc93040a99c4e105493040a7822a03f402d80430d0e19ec342814f0cbe1f140ce92bd082610541a08ceb1cc6399c72a8e0f00e60b4c3778b6916de1f442d985bb0d561bfc38d8761077e04241e080a9014e36f232fc115029e16bc07e86850cbe04946f8465f8bca1a1408a814f0b5e17d41368d628b5f10540f38df2829f03f43428e27082a197c6f58125923e17ba08ac0fd00b6188c30d8387022a) (ReplayFast.packedGroup 6 0x1b2369c15b0d4d1b463609140868f02ac07242c787560d1a13ec02d027a09f215fc2bf0c420b1a367c67d243d002e1ff800a8d9b01145284475808e11d2354c25b0d511afe019915c814f00f405346bd8d0648e235dc6392289171633f85c48b8319fc2e045c38cfe170a2dfc67f0b7d16f633f85bc897f1a0425f44bb8d0212ea25bc681096d14fe319853e8a8318cc2a041038086040a02cc04100b108060228200820b010c08241098086042202ac04100a90f0e02383c2820f010c08343c1808e0f0202bc04100ad0a7e31b829e853b18dc14e42a18c6e0a8222dc63508b5117e31a845e88bb18d422e44598c6a116214dc6370535081602282048cbb18c432e46af8cfa1aba16bc68305ad12f634084bc89731a0425c42dd8d060b7216dc68305b50b6634182d88cc318c433044578c6a115a358c67d0d61080e02282028a8718cc2a1453b8c6614ea29ec6330a791ae63e387b88d6f1f1c3cd45538fae154a355c7d70e0d1a9e3e792c28d1f1f3c3af467b8eaa1d4a33cc7550e7d19de3aa87328ceb1d5438646738f261e42338c7930f05197e3c987728c271e4c385460f8f661eaa2f3c7b30f4517963d987628bc71ecc3ce44e18fc613822ddc7e30f4d16de3a487b08b6b1d243b545b18f121eba2d7c7ad0f0d15863ef868e8abf1f7434745538faa1a3a27cc7db0d1d13d63ec868e89cf1ef430744e18f6a183a264c63724f5131e3408970898b19f493e44c38c9e4662258c04d0f1d081e026820688fb18e48b244798c7219e20cac63903290f3602783cc80e30124038406d809201b2239c63b0aa50f3e02783ce87a7013c1e941df8076077a107c04d041d0826026820884170134105420d809a0832234c6850d7d10ce34286bc883f1a1435c44178d0a1ada1ecc6850d750f5631c8670878f18f423443c58d0e13121dfc687098d0e7e34384c2873300f41cc406b809201aa034c04900d101be024806e81cb00e4072439d8c7219ca1cdc6390ced0e4631c86748227012c08941118096044208bc04b022d0e1e34384c8869300f41cd4347807a0e721a0c04d0e390cf61a9914a866b1b0c35142f78baa1a8a17ac72f05df1ecc392427d812601240358069031609f42ec82df04810b3e4f88aac84fb024c024806b00d206340c585d9047644ca0ffc4e909ce2dc20e9c03d073d067e04d8434833b1e243a34197867a1a6c19a417b848e05be04a828a829f009c1c14125815a00aa090c09904c60a1a08cc165012104560d081cc81fb0134890407380e61bcc3d6874505ed0376046925a81531bcc03940a7813a1034048405b8122007c072400d84ce0a2a003c00d000e016c05381250e4d029e090800d014e016e003804f01ba1a1c0548119004e0f5404780fc800f003402d811524ba00341548abd001a0aa4003928a8243037400691d324e50456006805b014f0aa40038d8280b7001c27080a7001a02a407e826b04e6016c8cd81150b722d8207ec0dd237a00349129272815303f4053c00d000e0374313861b0d0a0994184831b25120b12006c00703a602a4003800d02f600ec3e2819f024a029c3439161009e0edc00380dd0d0a053c1e38d87248e0464022802707aa0f4c1fa840b07ae01cc73281210dda158435687cf19261d9426f841e829f1a1c02780dd032e05bc08c8027015a0f541e983f508160f5c0a78073008a01046ad8e171a02472c36b414f8dda1f3c3b2841d029d05be00391f71b26101c03986ed0de21f3c3df87650eb205bc5c04197800e03748de91f71b26101c03986ed0de21f3c3df87650eb205bc723802701c905be0038d93080e102c6c58d8f04fa1582092c41303390036006817b0f8a065c343804b01ba046405691bd02de00340bd87c5032e1a1c02580dd023202b48de800709c21f14092417b815203f4343804b01ba046405691bd1a0e079c1674125824a48242dc8a72824b0bd46bb405b9c5638242dc8e3e801b016c0ce80a900b60034092804b237a03743438119015a0b3c054805b001a049402591bd01ba1a1c08c8019015a009c0ff891f073d049600381251af9003602d819d001903ee04b814a801b016c0bd91bd01f602a4343804b01ba0464056925f04da00340b740fb800e029a006c34307fe011c07d86870096037408c80ad237a01cc37787d10d9e045400682cf9ab203a4697400d8d0e012c06e8119013e066c006417b80b6067405480fd800e4aaa02dc0a901ba1a1c041841501fa46f408c80ad03fe02a404780830d0e037407e8119004a083c0cf80ad237a001c053840f0112016c0ef85550ae205ea0cfd23f257a38220bdc3411ce607cc717405b81061a1c06e80a901fa046405691bd081e053c02d816e829f0bbc6b5405b87ea02a407d8007014e023c02d40fd800e029c207841507ea023c6c08d891b16361c128805a8153001c06e868701523614947804b033d02a605480dd0d0e053c0bd87c504c603f4928819682f7053c00380dd0d0e0b3c0bd804f22c20f546c3802702310b3e0a7868724a2186c054814f0c4e0d1c167861b0c460e1c2c7800701ba1a146c58d931afa363c0cb809d0d5a158c026826112ce02421a3c0a9000e029c6f286270c360b3c1c39215000e364c6be8d890ac6002a07ec6950d0e03f20cbc0071b2d053e054800709c20374343808f029e029c1a387c519c6))))) (q (q (q (ReplayFast.packedGroup 6 0x191464586311c7e0b9c182830716ba24a449286c30c7e105c2ee85eb0122351426784d11c833054500842d1b031f742904d45991e18042fd85fd1a8a29e47208c150bb23602720c5fb0bfa0ef42e584f90c1e16f202fc05f07e538fe31f8e138d860f626c0c42d191e12ac7098d8114f2018471dd25107e5384e25580f901fe28049288e1293df039416449a39346031406489ee9347268c0638ae2900f38ec3f980c9100d38ee06380c510b5016e01c805a9c6f00ec0ef8021012138d63e187990a7530b6294852b18591dee3bd812c9c5f194c20b4e2b8d964562713c6510b4e0f52711c5290a75387e2ff86011b39362e32a82ff1b15386e320865a9c3318242a04a83a2d61adc541829c9c2f0b8c2ec80670489384e216805f22ce1a841f94e1186be0dc4015414f8026053a707c03100e1383631b8dce9c1741ec84585b921293826364839c9c0b136c0638da09c0708747654dff837a150a673cce70a1937f621485229bef197c22b4df589b21eea47bc5d311ed37ce3e1872b250d37c614e8deb8cee1f348bd483d8b9620f26f3c4dd09a223c26f2c049009a091411f85d71ae1376e29e8dd78bc61cba6dbc2e10092012c6db43bb9e36047c74543b987720eec3a14dd38432084c76d4dcfa29e13226e5c7c31b8f1cac2644dc19d82085482b4871837606f44384dbd8a5214f26dcc04f00960efa6bbc04d1aee36e408f81231e3d36e66bb8049009a3a3c08e8ebc9b6f061c0a348f78b9a23da6d8c1f90b7d3696024801f0022012c6d244b7877a12da6d4c4911b4f110422c4da581ae05222e0c1f90b813646027804b1b21368e6d180c7018a217a6d1c7f70192202a6d0c43f090e11626cec4591b370a746ccc6770ee9365e024804b028d364622483869b1f004401081c69b171b141ec4d858ad218ba6c1c791048d36062e681f905ba16fc6bdc60f0e7535e627c85e30a7535de024804d00963ac47ee81271e2935d6122808100ea0a2a6b8c011004207326b5c6830aa535a64b685cd1085356633b8d589acf10e41f94d65852245f236ec6dd08b11ae635c87e69ac7020403a82869abf11044cbc99709e9356e59684569ab31f3432e4d5584d206a40ef4d5184c634f26a5c03100d935162e681f90fa648dc16b4d3f8d2e1a440d7c1af036218ba69ec1a103bd34ee03c84368e8b0d2c3a24d3181320cb41414d2f8ac60e3a200c04708021a9a695c1f32125349e69391030a0240b2693c4fd0a1240ba690c6470d61345604c8d1182ce0242687c3e50d45343620684349a17089c3de4d0986221d343a7872b25264432683c59317d533fe93687c099f7447432e4cf98a521502678c0370e2133be74e80ef1d0933b604d80931d3533ae1ee805699d300cc06b4ce78ce6157a672c04d04d60242050c0a1014a3a1a671c0b9233d33863a6831099bf00dc93f4cdd806e00aa659c6c3082d32a62998ca58cae18ba650c4070aae0e325b0c41116c10a3611c809500d90a16146807b0509326e8b5874e9933019c0a54be19632166458547b585ce1ed25d3c5270a792e0621f848308b12dd62868b718ce61fa25b4c6c90d45036e056811081ab036c00980d496cf12645514b6186a60e621c2c60b0a810dee1bd801707092cb632f855e957b132c2864aa388920f1a542c5c90f612a0e305853a897f13a425f4a7385d60b6a528c6cb0a35170e27c860f0b8528363148473006e0d3c1be47398e7245ac94349ab890a26ac22c49f18a6200aa4eac4e3097526ae32f87cb22f51dfe02180470f5a11043bf89978ee211624b8c64122f525a6135830892cf18ec17b493982f2144244fc89f0539247e298852f00551ee626b87b8913f18048bd4837891e115a409c449073d1f8e30f839e8f5b13343d647dfa5620c423eec18502fe02423edc0cb025d1f6624287ba8faf183c27c47d585ce0c423e8d2370e091f3e2b085fb22f51f1e3e98291246e0b723c0d2a30cb517962f287808f7f0a4416e47bd834608223d8c047008a1ec23ddd2a322f51ee6021804102ee04b23d9c4c70f661dfa3dac17106711ece949917a8f6314a42e147af882617ca3d6c44109791eae024809301211e9e00981c68f470d2c1d191548f3b00c4035479b806607323c9c79b02ae1e4a3cdc79b1f0e057c7fa479b82ba05640b08f888f27056c0ac8fcc8f2318ec0e6478f881e17ca3c4c169016604423c3c265050d1e0e0568163026204423b9c111238e02ec1cf476b850e023c21a476381321d7c905476182ca0c840c945778aee15f4317475fa3e604f4016823901b618f4195475d8eba03a407a8fd08ebb3c140778f728eb3195420b43579a42062a153c2a705660d561ab83550c5d1d56022825723391d4e132831b0e8d1d261a8837c86570ccc19586a28e8f02741454745874a0e6239fc02501a11cce19386a28e4f132c27a472584ce0a1a08cc03902311c76045818a8e370c8438bc2652499040e169815902051c5618d826505151c461a88380856f0af415b862e8e1f0a4416b470d899206b416b470b874a4552383c54f0cde16b237fc23d04761a8a18fc31f0d451be61a591548def09cc2fb46f582360342121c34b03a508fe12186a1047d1bce13986b506111bc63b2841a8ddf45442a046ed8a9e0722375c72104011b5e2b0867b06210d461a8834f0c5d1b56017823d07e2) (ReplayFast.packedGroup 6 0x1aea30dc0430d0e011c6c491611b0e01146bf87c51afa38546c986230c361ec28e9c6c523a544ce3609132907b174c41e51778d8245da8f6c4cb09aa23ba8f4c34d079d1f5e02180450f7d0bbe4b582ef10f11ec62b1858f12c50bbe31b87b10cfe171c42084f90082011417781bb04491ec633f85c70bae25743eb87b0a3cf09d419d51e5892e146a8ecc1870a4147560648da0a3a70bfc21951cf8b2a06f42e88ba6a397009400981cca39318ac2c551c78c5a0b128e1c41304da17ca729c19b1ca5036601980d8a36f13348db51bda1d243ec2dc90b0a37746ec66385cf187146ee2e585c9186146de26d84d913b5335632586450c923352683c09d013214725f6c6570a5a16125f4cbed1a0e2fa28d4c4490789464e2689192a05b14d401544b18c8246a435741a9835212c23b1c0bb0982467a3acd02d03ce1d8a2f8c759061117be2f7808f0be146d6243848b091a317a8d9c18d1c56062a8d5c5cf0a7538d632185271c6a19728d1c08500ee04c40c6519d81e23e528cdc4cd0882115a8ccc3c51bbd4646357911722f50f96044801d07ca0f3a289c5130d45459e229862ea2cb40e41e3515d87c210d28acd0f921ce16e4857476383c6416213ec76323e608c413e514b81d63a22399ce7f065f0cbc39951458cee0a828a0c64522f544fe32e9183053944ee67f877c864f0c9c3a351338c9a0f52897c019001e18f406b4da7899a369a6f5cdeb250d448e300829ca24314a42e4853ca20714b423950ff8a4e14ea876c54f0f35163639582a08b13163430e858882270e7c089507f8c821aba820c2eb232140e630f862d059137ce3e188e18e560a6a45dc1bf0991222e6f9866090d7021403b81930df5200643588e10cde20040428077007600e400c800f03261bec05f82bf01ae0b9c24d888b11763b6c42b8f898db64a1a470c085100201dc0c9886b11c203ac0748f8908ce39f27c4c8e101d203ac042880100ee064c7c45033887e116c3b7878d1bfd3e2600c800f01ae39f26ffc4d30a192386042880100ee064c43580391f2e00ec01c8019001e3b6c078849b01ae3c340f58efc88fb193423e48dd8ba237fa400c801007221ac7fa866f00760afc25085a31f12006400780d70df60c84007801b039a39c2400c03910d63fd4337866700760b14147862d057e468c1738e650d92120431c849b11c2236442b888b11ce18dc32484c50fca1fa4953867305b2465407c880105c21a8c1e285c711ba132c367502f8bae456a7fac651059638224adc1cd1247175c351486ba31e21aa449c0c908bd21ae0428077032621ac4498419007a248c1da8edb2069248e04280770326021c007801b1fae078c0f38ff5039a168c76d828b2039241e21f845690d7463c4498419010a01dc01e800f0036064c483886b076a256c2d181cd205e248a435c86b091621824adc419007a0ed42d1895aa05f06fc03b8087051600e40f380ef1f3d3e6e2388f9aa05b41040f6907ea023375c14d4ff580723e9407590029297079c07a8f349247003c00d81cd1fae39bc491848b10d606fc4a54fd7807600e47d680eb20213f4601d803901de03d477e4e6f807600e47374923801e006c0e6803b0072218449181bf1cdf03bc7cd490791b2122c4704893920e0b2c4498e6f00723f4c042807703263f3607590349cdf39bc7e68039010a01dc0c980f71f2d3f3616589069cdf241c165803d124a11c487f803b007a425c04381e70e8e4322483c89321e200f486f80391f8e11c449246fb807207560ea80eb01e23c020eacf2301d23e42070c1d50df60382449c08500ee241c4498e678596064a449c9070cde00ec01c88931cde3eba483c9071ccd3e1e07590249e2b021403b819305c20632449c0eb112539be01c81eb1fad241e7378f87120e3c527c4c03b007200640078faf01d2035c7a24f878cde0ecc8764f73a1be158c87c4f598bea163278fc03d21bd3c560438085007600e415f86511c120c22782c67b0fd532661718c989d831cac14e4e7381d603c47834e6f9cde19bc76082cb1ce63b6e45d817911c139ce04280770326022421c8e729d8339bc483c66f09360eb44834e7f810e01dc14548938076404c0f59038907306ec0df88389097224c064884a9cfb00ec79781eb1e3939ee7ac81eb1e7939d66cc9286920f021403b8019001e0b2c0c980d71ce639d44838179117939d601c8e7b1cea21aa73dc03902f2214473ac0c901d63c1a739c03b201e07ac8194e6f8c9a11f473983b31cdd39ce0448077087239be7328e6e9ce3079c0f190549cdf021403b819300723f0c07590209cdb14b42c54e6b83ce42e2734c00f00360732733d0ed011201dc21c4e65807600e417f82be9cc703245c04d838d3e360a72fc16901c9397620a83989cb7023403e81929cb312cc0844e5786b618ba72ac01501a1394e12a81d49c9b00d41bf838308ce0ed2723c1791c8b1f7c3304e43831210b42904e4185c638fe0a3814b015a467a6bdc41306b60f3a6a2c6c30c86191431f89251252322c6a28c7507b2105c1738305060e17742f58b5d0122323c71f868d1af6112462584db09b239026bdc6010bfa0f141cf80f9076e0b646bd85bc9c7f191432c86311c7e17242e58c83182a10b428d837306d2129271fc6010bf617f42b087d30cf216ec16c85bd01f20edc1df4d458c86)) (q (ReplayFast.packedGroup 6 0x105a9b3c0c91b254bee24992f88fb319143ec4bff817e4d9256bc179062528ce97d8bfe944f289c56b8a32a6cb05140a4809300d9313e00a802906f92ffe5ff84d509962ff25ffcbff099e313a652c5ff1ab52f3631d852d19492ef65de84d5179932b633f8cac8f771f3c33b829b0c0e18043dd536398ce1734536536188ae44363ba865f0cee1f2c8864c538d0219fc6294c9f89a6133464f535f84f60c3a6b3c049009e01d40418d66a6bb009406b51f997ca47e424a91b518994d6e2658c56a6b313942718c74a6af039415f535587124d4e2098e5695fb1a0433f8afca6a3059c0a2534f8b2e2c42723c6311c8d2b5e2e98ad6a69b13542658acea69701d403f81931b2d4d262468bd4a68f012c0248148a2fb18dc8be5345828a052404981928f9f1f343e753438fa645cc88d534186e647a28c0d18105394cb699685cb0b9a298299fccab0b9a2a1a99ec1bb05354cee2e68a8ca673076c99bc58b0b0e10548aa44b189ca12242585335a29a071a92dd25b0e4532b633e868119594cce2a993318e9a0c4a819c48320654cbe2729194a65b30e42e98a96a6570d341e94e578d82395a994ccc70ba22a5a90bd2170bf6181c6f853278efa447e88f87c30c162382992c60120214c8e2e7855ea497492c330532182ea04aa98fc6370e1219d48b585610c0e0a7298ecdd7174d480626b9200a57f06ec95f531b8cae14d43174af995a2133c57c52178c62485a98cc6310f7531e6320864518f11e063188780a57f190495f5317a23a196a98ac34d258f00d41bf5217a58e13d43009216a62745ec0da924aa5d34bcc67c4ddb9bb60a824d0d2e915a213744d052e989aa135c4cc4e238c6e154a4f6ce23099613444f64e23989e135c4f54cfb8b9233ec7114df784ea4ba23b6c4cd0ed91e7e6fb879ea613136c9845151a2a2388a988c4cd09b22b3a987c0c908b14c3606492bea5ff19dc97f530b8b9e356a984c4cd09a6280a983c6b70e9d4c160b88d08a607177c32386aea60311046ad52ff8c020a6a97ec4cd09a62be297dc4cd09b2134c60d52f9819249b2034c09300d14bde30886150b094bd627286ae93e311cc1bb89f0a5e7375c15052f18cfa190496352ef8cae0b12976c67b0dd1356e31a8d5aa5d718d42af865f23a94ba60b883129caf193420b435986b2395a8a2d1450ac14b9e29585df0b79289e2e685cb144d4b9633b829ea5c7104c04852e18c3e0f1296fc48f25bb032c93652dba5b24b6c4eb84d513d94b6e26b84dd17fd4b6626c84d309b627725cac02f00d526fe5ca84dd137d4b5e6eb829ea5a31e7c3d086770cbe4b4414f52d5891e49b2969c40b0a3549b670f926ca5a3183422e51aba356447470d435b86b614da967c1bf174d4b3620583cea5971cc433b865f0ac2181422e52c98caa0f6272cce5908b94b1e31b87baa067139481952c589ca339a961c35308220f3a960d1510a79170e43c85c312b94afe925917aa57b013c88783c7069a033401552bb89be339a95ac64909d21b3a957c04f069a00aa955c175138510ee286843b0cb5049602783c7069a0492954c0271bbd4a8e16f8b68a54302b4068529f8c6218cc586529d8f06147a94dc6c123f94a3e4bc928d929e1394492528b8c6218dc43e4e358c8a38d2944c025004e083c0478ddea43f022c046921ea50b03e43df5283804e005c06b442b88560242940c6390d8e1a8a39bc73722f5497e05f80f9029120de3e1876f106d38be3618e2e8f6f19fc29586430f6e497a93fc65508d106b60d6870ea4fb1a0c6b2c6371ac949ee32f879ea3074a1c8c1877ca4f3104c136921ea4eb06c40d18472a43f083c0148dde8fcf487c3f35273891e2f92938d1810d6149be2428af2a4db45ec935c7c324d31cac3b78e5ea4cb183422c5261813610e26f9cdf30cc1483e33e920ea4bf1f0c32e51238aa613d43e1916b2246197292ecb2d08b9496e8b582a0a4b3177c5f752558bbe32ea929c5df18c9493e2ef8b10a49716343e1476d88821eb43b68456a493032c5035247806e0732922cc9b062526ae21f89aa8f1745cc3c55243802e0732920c01b010e083a5b4c63916d148fe0458192a47b1efc0d684c899ff33fc8bd45c58a56177c2e2523985d62d72919c4e50a1948b63228af6a457163c2c385a122a948a6043802aa44b10a424e851a9357032c32289aaa44719dc14e521fa5261df290eca1d019631aa90bd16b053948560b18090a41f154c3e1877ca41b156c25846bd85d61af2905c67d0aa61f0c70d520984c20a2a903cf611e4614047b2520588be480e6cc82a08b8718dc2e1520182ee04aa8ffc07b00f2083c0128110a3fb19341ec51f9891e120c5ec51efa3de28628fbc1a3039947be2e48a148b8719fc2e485c29cc72c442ef8b1a9cbf116472cc60d05391f1e34187c68b8714a42e14e47a5461982556c6830cfe2ab258bc67d0cfe2c5a71ac4890f75385658585c916251cce00387329ba71254723475582b21d522c9c5931c69360e34e8d8284fb1a4c13e4dc19ba637026a6c2571a991d8604c87609b53134c7314d93899a36a26c4c15b1cb1361e2e48e229a5f101c6974d7f8b262fba686c09d1a1934561328d14897f110c25f49d589962752366c2570d9911d61ff84749afb09649214cf98b9233e25c0c0b31cbd1ec62698b808eff13343bf46bb8d8e) (q (ReplayFast.packedGroup 6 0x3ac815832d03ce4322433c94f10c221fc272944f0912187c4aa88731c361f2c339894f10c221fc272803b00723ebc07480eb1e8a404c28691a309960f14433487390c221fc27284892322195c2ab887292ab255432b887292ab158c9064919929e255427284e31231513e328897291cf236427288e6a89b4a9c16c544b92fa13944955449800e021400c86a305c2044222fc4db08bd511e01d80390c56187416254458d060a4427046dd8dba196aa21c4d9120d51063e1876f120d50fe01e803b0072195ca07862b059150f632b858ea87706bc10753b58b024ada13ec69d04f935360ac8d4ca61317249da45bf8b9216fa8ecc6cb23b127b698489ec9a1b0ea468651fd8d8247f293ac5d724e9413633e904ca53f18dc94f43b9808e0ee24a5c1e312954916922928696e3142c5b8872ca8730a0413f8090a86f133c27a54358d8614826cdd1d50522366aa19c03522c6034a8fec64d082e09cc8fe5431818a4a1aa17d16327b950b624b851ea857194c2f6841ea853032c9435427806a0df2a12d19322db45b49435423852237c60628df0a8430f241cf541f89a21104063845922f2464a180c3030602024295dd2bb280150760bb84d70a19506e66b85cb187550667b180e91f89505e124824704fe083a92bc07b24ad4f46025804f070d3fc6025804900ea01fc9e84949809e012c86b90e51fe243c42598948a69b0a4417586da95f34d3457c5415828601e4036452f88e614bc1be5229810248a2a09c62b0c3a0b0a46dc48d11b515fe2bf862ea8230b840c3814a977b2ef426984d91785503e32b858aa81b135471a53ff889211348cf52758a62070c2395271a4ea083a856c07b247d42a60b1919e99ab052c0a380ad19d1323666a8c8ca13f41dc0f1909ea14b0bac93884c885670acc317422383f2088a851c291281541460dd93fea09b1a0c33f8b8496df1a043418b6e96c741345b184cf1671413e2e985cd1679413626584d5166d3b9e0fa870e9dc31a6c0a54e03a146380c8264ed3a15a42fc10a8ee69b8337048528ecd043a413a762cec521523b8410c905e9d8b3b14109821d1da53b16762821520a1502e17582d89beb043c6fa540984c2082a3a5c6a30e96051a16bc1f905ad2a6e0d28a9aa80f05ac8cf47a7804a1e9a905c63124153c268ce8f2b01d63c228cec0e923395016135820e962b2c5451b42018b7208020e8c1d105891b6e36d829aa80709bc0ef540185d60c429ffd35f1936132286bd0d721e21ab487a53fd88a2454e1cf83c5079e043c8a94fcb821a0f127b5cfcb1ed54fee30f9336a7f3195c9f5862ea7bf05e43744e71a7be39c481f5349892a4d229fbc3bf08a54fd60dd84c8a7e70b149f8c0b70c5d4fbe03d807906112c5655881f916294fae14a93eaa79300ec04393c8a7db0e7c8cf47b78c621eda8b8d1710cc14f7e0f693dea7d70a5c01552b784e2077a88bc641222d464632091909f0f3e1c7e34b9f85d61cb495b82da92ab25544a284df125d2e6e5cd8b9ea7d3430c0f39092a7cf443c01580cd078d4f9603383f2a7c718b416047c78c6e1f1a7e5c0e91f954f8617582d6a7bf39c483e53dd806a035a9edc65127ad4f6605780b10c5d40ce0649032a7af0a5c16053d582ce0c229e9c1f303d641f29e8c1930285229645284e511314f3e6e5877ca79b043c1e253cb899e4ad29e4c039010a0c2415f507f8c8a3062720c7dd012201747204df588a20f12646c64319192e8e31884851be91f9e3f3907e973f2e8c5cf4b9b89262e6a9e1d3c527854f1e22783ce9bb707046ed53c5890a31d2624c49318912e6e2468b9aa78712346204bd397a6121c5ec53c198d6121c6484ba3890e2e8a533c493091a299a9dfc493277d31262468c48a77f123462553bd8c821914649532783824c9a9ddc0e5059a0afa9dcc5ad0b094ede16682c4a76b14a42de53b3899e1b5a8f3c2e723cd4ec632b8586a75f19f433f8c68a75b31542678c04a7572a740e08b18a7534dfc3e947798c921de435746b19e0a1ac29d3c64f0d8e12749d2c5a107a9308e363849d1bf9301e61184cd099e301a611cc5709b2308a96bc42d084a024271ac6311c6933e60e092d719f14d0e33f84cf26854c96992853ca05b14cc81647798ef211fa9cad395098d33fe3208cfea6e7134c57346b78c6607041c2c4f50d6e45ac1c2829a8f6712243d94dbd9b7a198288ec0f926e536f688e8dbca74705e40748f94a743366422e45e5a6fe1ca21efc5e507bd4e7e294867f0c6610fc270879719f14e763b78da0a737039c23f5399993a133462e5255a4aa330a9cbc4df19254e5607c814496eb2dd43964a39837e28e2932c491019213d48be877124c94ca60748fbca4b74ca42e685c9151d16fe29485be844b070492d8224a727134c53651518cfe45429bcc4d326f1314626984cb18a14e460e09011a02236f29c7c6810cfe32aa9c6d1872577326c14e442b89964aea211c4230855366e0648d9aa71705140a3802d01ad4e260649204a70f168c8995117a2f6445c35847b38c8a1eca9c2c09b0326023421b538381ce1432976c17925da15829c0c40b07114dfe8b984b8a6bb00549ae537d85ce4a6a9bdc0c91b36364a9bcc4cb18a94dde012802908a54dd626a84d315954dce05f8144a6e31364614536fa6ca4db60188148a6d7135460253698bba) (ReplayFast.packedGroup 6 0x272249dc17902e6284a497c2671b6644da492c40907fa142a48cd2d3073d245626d931891cf239c2fe932491cf447c32e48d38196234626d926c9183137c55e48bd806e073a45bc62907891ae635c872c89db13b405448af85fa065a455c63109ba483a452c037255d2266363849d07a922169be831090ff1214a20897090cf058c088485b8266058c08880190f5521460b391d0908b0ffc1a1838a864b0c9418c86a2904303c40758efe90033abc0f58ea68fdb3df43a640df81be249237dc0eb1f4913ee943847f9b321ec223bc2e707b10f960df854281bf0f946c583e501be11fc4a7848b010a01dc0c984770df613ec0bc8edb110a366c45e849b11a203c437a47b389a6366a37dc0df00ee02140c983e508fe00f400c800f0f66037c03b808503261bec1f2847f00723e440f582cd0cde3e6223bc85102f21bec23b81e706251ece23d80e9235e3c9237dc03d007600e47c6847b201911de42b848b0e9a1d3c3b79293222621f424d847710b511fe4a7848b010a01dc3d9847f1b1621440c981790df51ece6c5894f0916021403b81930df605e444246fb807a00e437d447f929e122c0428077007a00e423f8d8b0326467437a88d102f21bee7ca847b20511bd63228dea88ff4a6c173847f231e232a23fc291129e021403b803906164e340c993a288ef134c48340df87ca037c4a7808500ee00e424584770dea3f4c075903503260cc418e83d888ef20041f284a3010a01dc6c5819308ce219a1f2c87708ee037c23f83e5124a12044a791410f8244543e1872b0cb200f401d80390946129c37d84e5098a464417385dd059218ac2c788ab099206fc1b6895888ef037c23f83e5124a12044a791410f861cac32c84a3094e11dc37dc8b7099206fc1b6896088ef12048a087c1222a1f0c39586450c6200f401d80390cfa1394262919105ce0b2414784770ac63f3c074829c88ef00f401d8039212e3ebc2ae847709c10f9623f894f07ca24ac40086fb11ce1cce00c800f0936035a37dc3e512562004430847f129e1bec064884512011bee1f2892b10022464430892f08fe037c400894f010a01dc37d866f059623040c981791cf91bee01d8039057e0b1439982e70c5a22941e280f90e720b621f2c94f07ca21f443f84e510010f96410847f01be253c01d803907ca512c37d88670f6603a47d78fc7065a079c7df47b390ce25f4324803d007600e47b78f450f660c743f682c890cf00e44338f2d01d63c2a433c0e901e23e5a37dc94f010a01dc01c819311a205e479680e91f2d0f96042894f00ee200448c84e507ca064c469886b02f219bc4738e7d0936032448a43e5800e00ec01c82cb0df60b1478a862d073e0f945b4482188fe253c00c800f01ae2084a2588458936239a410c80112e51fb601e803b0c5622d49438729222a1abc2ee85630b1e25923d9c87d12fa00ec01c82bf058a0b9c1479181098911fe06f894f007211fc3d987ed1042122ca0c482192560e44364886a8fdb00e424a94188f6711fc4a7803d007225e441087b30fda25e4410864108fe21844228919154624040648deb1131211601c8e1a90433c7c3f6c94f0fda122c49247ed92f211fc01c87ed12563c2404280771ccd1fb64a7803d00721ece2728fd301d2451a23fc9790032003c23f80d68e6f134c96a447f929e11fc48c88010e6e21844958641017e226424a8dea8e6f11fc48c8085129e01dc01d80390dea122c84e8fd301d640d40c9832d03ce433a37ac03d00723f1c878847121bd11fe9468925100211241e2894f00721cdc37a881f08fe04c47e68fd28deb006400786f48e6f122422483c500723f4c00c800f01a204c47e647338522229206fc65101be3c7c06f847f12551c0e782940088ff122c4a740df81be11fc399808510021c0c4a78077032605e416690248e67194423f894f0caa512a381c94f11a2200432688d309ca230223fc0df0e06230406f870308fe253c272865511a51c0e23f87030caa2462381c94f10ee11fc06f861f078a03e439b8177129e18fc8bd87c3254e1cac38184e50caa208439993c88e071c0c4aa88988e6f11fc4a788770c7e45ec3e6867b06220b9c39b84d70f661c0e38182eb11311ece4a7847f10ee139431f917b0f864a9c395803b0072195415f873310411cde31f894f22f61f3433d83130f9619cc288831104a205841fd861f0f864a9c3f6839f0112007416883d7079d1cce308861f116e0f1426493f501f206d40df88450f7e258417185d703ea1ccc120447f88fe021406f86590076006467f82e727751c0e32a892e88ff037c03b80850326253c31f803b0caa234c0bc901303ce1cda06fc63f129e513c4338df10caa22bc81580df125e2514265844322261f0c3e087cb0e561ddc339847f0a1a039c94388b681bf40ac4578df110ce253ca27892519fe464412f830b0c7e24ec88987cb0ce646543e087770f861cac26584430f66143423f80df01ce4a1c381502ba89e3c7e24a894e915f253ca2784951e3e513c31f917b0f861cac04292e1003204444578867289e196430f801d001e006c94380bf078e129c1b391529efb4a9c4aa4f1f9be2513c32c80390032003c06b84a31c373f4c0748f7c9be3195494747ed8fae1fb24aac29105b121ce24a8df090cf19544a78861007a00ec01c887f09ca219c7e790971e3e)))) (q (q (ReplayFast.packedGroup 6 0x1c7c688b3127e254c407890e907b1fdc6dc8817023e01fc03a818d032621ec41e895290bf1a0434188a2907b0b84008804b092a2ffc90b4817902e23d426588f0902f133c26a8934901f0a449bd47fb8626203c3a792930ff5203e31893329017125c1e347fb8ff6133c88988ec8ff7444c48e47f791ee20f453041578b32047e4bb81570106008c08f81d28b671a6c9a542d583d607cc79e411f8106008c0ab91550b223fd40408075023e130c34c869b06da0a2c024804d0042091442188bd009a21c48c081f32095047e40b807f00ea012400f80110096064c06b8143023e013c02583bf13d9047e03f8075032601240258011003e035c0a18da3009e203c08f85b310ea0a4440588a710ca22b208fc80f00fe01d40c98011003e035c024804b0286368c08f885f0ff60a4443687f702ee35dc16a8f0e8ff7213c44e92eb112d047e024804b02861a0c68f8cf51a4a047c3fd480f90aa231445f8d9b111116ce024804b0022007c06b81431b4621d414e87310e56184c3a6880b0b66229c4848d9b1241202e407880b1b361fea2d9c04f02ee35dc9008f27062216cc16988ac90eb01240258143009e21b43fb887510cb05dc6bb85b31e4d217e03f8075032601240258011003e035c0a18da322fa2194436885f0f6218d459649438432085479a481782ae020c011897722aa4e9c0e9480389b2133c4a147ff8bb244a236cd17509790ffe07f8fee877718843158584850703a47ad41f785224aea0abc08100ea25dc8ce81f702ae0a2c6f24157a33a01d4040828303e207cc027803f00220134010804b038e468c82a905b1fc2416482581df055e0aa41ff83430aaa3e7c82b838d02ae095c36c41f783e207cc328919d010201d4008804d0042012c2c8869b073a07dc1dd8283038e468c7f0904b05520b4c82b43bb8ca2164434d839d03e607ac03f80750092007c008804b05c603440c583bb04661ffc40187f702e63c8475f81231fbd200e2c883d503e207cc26487310cbe200c008801f01a205cc0628f208fff01fc03a818b0022007c0688049009621543ff80c51cce3c841578820877701fc03a818b0022007c06881f10092012c40b88550ffe03141dd8f10902f004400f80d103e2012402588170fee05cc75d8fdb02463c6a40bc59107aa07c426487310cbe46bc401c8031132126c40b880f1b52202a8d7c011003e03440b980c51e3507de0f881f300fe01d400f801103ee0b8c444884f01a2062c3fd8173018a3c841198f1a83ef07c40f9808100ea013c01f8011009a00840258283038e468c7f090592096416c15782a907fe0d0c7cf9057115a055c052882b04ae07dc3a151a3810201d400880210506071c81e519d8b223fd281ec1eb03e607c481e51958baa0da46b34d9785c6365a6e0c049009a37028c8c6212391250e4a18912a3030124026823f22a7210c4b681f911654546145823e928736444a149f18baa27c28a3c67f0b9613742a9511f9b0e33ec3d0860124454276123824924820f4284bd3171b0d42163468f458b323d1219ac685066926d626a84dd13691ac6123809500d50a4e17586b12801030e14980c3053940a631d9028a08f2c640648c6aa0571e64470c8e10c1614fa581ccfd0b0d28be58181bd145d2a2e0df81bb151540a611a81c8a027182c14d4a69837618ec31e81bf14d125e60de8a2887c70f8c04b89789edf17447b7500d830e147a7e9d1cd0a753f3e1f383829f9b0fb43ce4fc78a4e35e27dec5c922a13ebe4fa80c9134d3e9632b82c89f2f0a440fc82dc9f2b06fc9e74f8d8c7a44a27c0c30701c93df631e8f7185820b140b693f301c93dbe0e088e69e8b06fc4734f2d8bae11ca792cf2503ce078c8304f25a08e07b48424f1f8706125c1bf4f1d8d42051a78cc1a10f353c5632085d1264d3c4e34386a29443290c0df8a209e17190467d44b7888612da77bc0ad01620f1276dc61f27c53ac61ec85ee83d309b410741e583ca41ac86181e1212507960f481ef03ca41f20f4d05503d240fa180c6c506020f62757c51b0136147a753c6c709320f5273ecba12472324a733ce8d1e26047c78e41299be204a270dc1bb037a2c326f8c5970b323312094ccc90b2a3342089c1710d9604a40894d1981ee03ac7e24cf981ee03ac7de46fb81ee1bea5d7c1df056206aa595d3d901a12b068a6879a957b0b840a34a57835e0822089c6cb02260144a0881710a3e125c4e94a3d9f0211ec7b849c9873e0f84509497d806a03424bcc40b08691bd60758f0c82271b2c0b881130253119c28f412786860ffc1c64113824e18f40038baf078e120424b8499022638ac094837314b22cbc5638beb052233e45f94129824e25e44e4812916561bd4560412980a628f437a8a24822725f45d783c7092e1204093811f0c7a2af468c812907d6049c08f811b12ca33fc509811292f32efc0298a5682530fac2e38127000e04a408f8013004e0dfc2a48965017218bc31f8979263134661f58b8119fe0394009802706fe15342a88f1903e23c4267fc079011a10d25d7c1710d96118428f4abd97f2296e24c918e9427102c8f449c994b6014c5e4497d82e21b2c29049799a3e03ac5c08d1892e70a3c16c496581d63bda4b0c04500863ac24acc6c70a45253e296859d08e525169a2816502890d4e208835303a524ee49d8baf02ea) (q (ReplayFast.packedGroup 6 0x3a34084820503d63a84201856b1d2d100e20391b8840b04240598e87074e010c38b8403237104260598e8701521c7c74882651d2a098474782d304c63a340cd83a7011e1c5c04f80272436478410281090b72243a38fc1e712d90e9e0598e8702b63a7a0e5c7531d2502a605489091d2902a60598e87013e00940e580a90e021c7c20983a71d3d243e2558ddf1d311c7e0598e87004e02dc0548701013e009474f9199074f3a646c482d30b0502a601380b5016e072c0598e8702b2010c38b80a9003e006405083f501223a7c67b8cf307f6101474b8577074e39722c1c20f1d1d072e75181cb01663a1c021871702b22474746840325221c6401385830ac6156474b8ea1074a0d222c1c91d1d1a00941078e531d1d100e20384031659072e32b8ea301663a1c0ac82e7123a3a3405b80b50026009467b8cf30c5e14b41078e8f03360b4c2c186cd0422072c74581bd1d3e11a43568b7c8b07010c38b809f0e3e486c38091b90212101c20184ab1d2e458474c457b8af6160c31747178e2e092c012820f1d1e095c487457f8af215fa38bce8d04aa3a3c125870b804a083a383c16105563a52354c0e51d090c9e0148349064e3a341d281a11d1616be0f88ea0864f0e94193457382aa341228ec5a502523a82289c2671b160a2a279ce9502ba3a140ac895289e3028407242c78ac60e32159c297016e0aca070c26724cd0026004816102aa3a5474489350e2d00262038259008a02a425a857324ee0b1c27885631d1a0384742847b0012498a278c04504b2101c16392910e3212d493b8cf51d0a03846be8e8c858f12d493b80a119ee155467a8e8501ca0a5c05b897f179a472c745420184b20802050c0a11d1a0b1c193c1eb1d410b1e1638e97011a0d2c38542c781423a3474f82c7064e11b474e81eb07623a82193c0a11d1a144c0f181eb1d163a4c3838ea0858f028474683271d0a05b474a825b029a05a47438043058e3a6c0b28e891d3e0fe405485af24264844280808d011613c42794513858e3a6c1938e8502ca3a2474f85011d3a14742368bd489e30e3c69786a50aaa17dc7514327a2960b1c74d83f901423a340b181671d0e3a7c74a847b0d510b1e0508e8d12423a8467b8cf3058e13c47518e93064e0ece0f38e90864f0ecc67f808d00f210e404583270e4a1764289492181421bf60f58e8c8b6f15d40ef40a19242022c16380eb1d463a242db8163034234f40508e9f276a155474b926308f6101437e9277071d16de74581f119be3a82163c2c709e33a7467780f702ca3a22163c4f1058e3a22278cd1f12be3a840758e851d2619bc0a6816d1d2a097c0b48e87008602a42d78e9f0d5a0ec474f8e87029a023425384a509ee46a427884b324a23a62163cd1f12be3a840b2816302ce3a147438e9f1d2a33b4746825f0d5a010c0a6808d096a1aa42db847b0bd23a5c2aa82c692bf257c7494d1f88123a7a4afc1eb1d1a257c676c0eb19da3a2267ac47b071d33b60b38e9504be3a7c356840902c63a1c021814d015212d469a85b70bd215546aa8d4d1d1d085e1d9821699bf023404585710be533760d08cde844f089c143490f921e3a52070cd5112fe3a2a001c09902310006000800301c12ffe15780eb1d092e8e05a93f0965b3a641a98e96874f3a6c67683a71d1203dc74e4a65808a095c909497f83c625b674982af1d1925961a88cdc92bf0abc742495397023a1a49ac31b1d252486742891d855e3a4a487c2a91d2524261558e9291f70cf474c48f783da3a2a47ac73912a923c6379851a8adb15b46c248cf85c601740a548c5a6be326c99e48bf8a1213f480248bd8ba2173c53248b38926125462c48a7a04603bc7c848a381de03d407b8ef89113222410c82131d55222675282151f3d21d643a8987019225fa43ac0c5018e28a208ac63b022921c62518e4890db00dc1c14865806218ec31e834d1f9d217e31c82cd1a6d210e20a81d2883b363420e438b869a0e02004c009071520f641e906b03c6424a41ec1eb03e240fa407d3d327d11fee0f881eb1ff10b5673d82d503ce3d1a3fbc0b90221116681e8f2487730e0401488bc8513172c9a142778c6244b20dcc6451745055e341867f1159050e1758dc08183030443d411f818a485a060c11f101e03040a1811f037209dc0ab41438092012c05f8143107909de6c8893f010201d40248011009a008402584d1099e207447d81431b2e2af4421828906e6119c0e78ec482af047c06081b902ae1cc430988b304ee365c6b4921684ef364449f807f003e004402580d1103a03fc8c980e512c906e6024801f0022012c06b890f0286124c06488d11039030606088e503720d9c48741b9823e21ec6dc893f099a124c22080c908b21dd433b8157a50e22ca060c87b1b7205c408f807f00ea055c0c58865017e4d1c17187f710be18c40278049009a233c49f88fb1166210c3fd80c1099e373c13b86d7042608740dc82e907723b42432cdb9127e23ec267896d023e172c90b880f891a24a20abc157030e203c41ec0c51039203e008801f02ae061c068804d101e0ca41968de522a607cc7a4480f8022007c0ab818701a236e4407832103e63d42407c04f1ebe01347a5804b1e2e3d6c16988a311220ef44564157901e055c4af480f80fe01d40c9883d10f636e40c682e1009201342eb82450666) (ReplayFast.packedGroup 6 0x10d428d4547834e151c3cd445f8196117a095c0cb09b604aa596ccd10bbe335a4bfc1bb037a2c2a4b6c65505823e04162495f8c6618d45e7495383d208fa49ac26d0bed248624684931795247609f8329031d222602292268e271c4c4448ea8921f02640c94909a5e62e9a47dc2c3058a09bc2d848f7a01603ac7d44479893211e2456c635132d229e31892a48eb714249984753837e1d1631b84f90ac2178c33b90130a791c966e589708e43134c31b92648e3f05442c3471d8912450238cc2eb09891c5e00b853722d23952273c5270c96139a2f5c6530bd6105a08bc39f022d1c5601a928307011c4e02888891f3a08747d8470786aa455237ec07b0e391bae32983d88dcf023469d46a9828e00b40a245e9806600bc0a4419180ea01fc0c845b989ea180c29d45b7812600b403544f1837e13c415045af8b5e07b40f190088b5f3fec0f38ff88b0706fc148922e8ad718dc896451d8a3a42840f190788a3b07ac0f8904889e70b8c0a244f19bae14fa23acc791a8a327200bc027002e034220ac415018e03244d2441593e603145734401a36a100424984951885084e027803b04e24b8a05ac0b51dc63b1c1098ed6882328740628b18880b1a643508336880346d464091b5092231321efcc210b9e328a1e8c4e318fd0ece64e935919610e9e65d84e319a50e66a0c80ef01ea3c021a4c61f0c5a0b0a193cfd901d23e0a12ec5d90869096626785cb077a0f7c25b40a9807602a2113cd19114d085e3208aa30902425a102c2f50535080624294428397327c9ad8c5e833717649f241518c561874160410984e63442082c2e1067504061ee84b3020a1c043738056816b02d4855821920c102d610e821520a5029e5f48d7f17f1028601892ae801311ec7bb400181423a34004807700ea000467b8cf3014e3a4474982a5056223dc054c1a112c9029e1d3800881430424742800901d63a2404c83b280e715541c7400980120d2400481f31d4207b466e8e8a80133a442788ea100e6002474682630aea0c9a004c0a71d363a44039803d0142040400483fd07ee3a8c74c8267009e0242004c151016a3a3c12a80451d22002405441519d263a4438a84f2820302d4747819b04aa3a4c7488073011e0fd420884151d3e3a6475181010e0e057c7424101808a4a443908400816b078c20240a79d2202842788ea100e6103405a8e8d014e00f41e88e8f03360ea41028ea300120a141088e530e26486c10088fa816b098c2ba8e36814f13c47508073014e3432039c4f11d4202d40398101075e10d4053c3eb014d040628e84f11d4201cc05a81011d320ebc8ae4101808e13c403982051d46097474b840703960a2c1428261042213cc74792910b72066c3754073816a3a5c00480a11d36089c74c81011d1e01341e88cfd1d1a15ac01c8e8500e6002c12d839880e705440ae807282033a5c0048e9b044e3a648d8875b0e3204047298e8c82033a5c0048e9b044e3a648d88757095e02d42788ea10142085c67e8ea3009609642dc84751d0e002c08088ac8a3b4acc74642279d2e3a6c1fc80b50142013c67e8e8d044e15ac747828b001a09947518e9509e614722b5c0a11cfe0f42113c0b50142013c67e8e8d1d2e00241138ea304ce024400d858307f23a4c18d8e9509e6299491d8e52844f0fe40f18e8b1d260cb418d8e891d2a054c1138e8f0a3b299491d8d7c873324d474a40b5811e0a1c04780b5046e3a2c0f185ae816b023c14580a799ee33cc1978e9280e715ac74a400980e6003475180091d1a158c74b8555016a469a039c0091d1a15542788ea100e61c941438ea3011e158c3a28e9680e713c47508073014e0e9474b40b589e202d2053c0091d1a15542b18ea30732029c28e439989e23a840f1854f1d1501ce27880091d1a09fc2aa8ea10b5601cc74b85631d46029e49a929b0bdd01ce278855500123a340538e9b01422d841cc8073082a3a8a039ce9f1d320fdc023830b04ba24d474a86ad02c201ca1ccc03d07320242053c5551d4202841028ea30ac63a5c20680a707520e660118398801315546aa8e8f0bd23a8c2db8e9700123a7a2f4c5130bdd16de131832689e313c401d86fc89e303040008cf719e607ac0f88e8d1d163a4c0d082b109e116c60d581de8b5f3a3448e8e851d2644f48a5456b86423a22278c2a512c910167488e8b044f098411344038cae1612200c28704220802193cd511d1616bc19385b6874f02647448bff1d250d260f38e8c840b3a841028e890002028407586a8842f09c42b88e36840b085c1028e9c842f026c2078216840b0004050848101ca33ba084c00109e103860aa840081670274070400181663a5c08480011d3d02a68e28e528003000474680a91d0a057c0598e9708f61c5c04f91f5008a1f14747400181663a5c1028ea30ac602a4742815f08f61c5c04f800123e908160f38e9101523a140af80b31d2e11ec38b809f04ce47d401280450b0504262028e9e816702a47428717013e009c05983f508223a7c74c815f008e47d42378e9d02120e8c1a4410981663a7c0548e8507ea057c2068e9b013e1c5c2088e99008e47d425a85b5252216c420a8ea30aaa108427285e8816b0e9475040b381521e8c67740a9815202cc75182711d1a099c1d940b3874e02a40598e87008602dc05a871719ee33cc38f8e9104c6))) (q (ReplayFast.packedGroup 6 0xa2c22c8e69000a238c03b8089007a0b348368651076a226439948fd8bae3e32465c039114522d6340943689e3149c278486185c6019c2ec82488fab0b8c2eb92808e670da421b400591c61ccc4658085007a00e400c800f0faa115406b839903aa48d4002887d12561f7e0648f011eba11ec7b240058072003c00c845501ae0e64240803b0fbe03249368f3f09b200123efc039001e006422a80d703aa05c401d88608fab232c01d80390032003c45a87d501ae07540b887df12011f5645a93c911c6232c47e8039073202fc68c803b00721f54430c8610fbf0afc88982e70fbd1f5601d80190faa0a74147896c8fab00ec01c872b0e9a1f5245ad3c911c61ccc48888b511fb125c06f48b58c7a232c399928b11c6021403b803b0072089c1cc8d190326062c09f8131066a171c15f8d1105ce0d9c1e288b511fa250434193b28fab1f5415f505988ce4f72435d05920c51cce47193c90da21ccc24e886aa0db127406f5061839a39c282dc03b1ce141662b1906ca0af12344b8504b806a4db2824d0550cde417a6d1cda3053a181c306925ca07b02ec9b250238c7a4f642328d34a02714c40d0847295170f7402c4a2f951628ba7b4c69b02893d8e02592149b332fe42cc8bea88bf117c0658d989ebf008c9fb4eb58082011c75a4407953e09ec5dc438f880e0e3a7a5c3bd0ed93c5e13d8a9c9b1b0fdc1ee841b1b1a0162763c0450082011c76849e593ca27ca6a6c47108de43223a0c1591a9a0b4c3a091e1020d34be3438d2e9d771b0ca154d2f8c5e342e228844f00552f563148ec693cb46dc26e8c0493af275c4f289d9236e1f62081d1e102050ff61fe842081b302c406c47698d86384c28f8bd50a35139e31b81bf25ca139a378c02f03991b4e33e8683171515f665b8c8309ca332a1d5c5cf0f8d0e3623380d486a70cd425342c7958e2fe459780e9111509b692a8cbc84ab470416041559d76278c26b8c2881c3167c5f64005800a3d940aa80e08497010c369415583d60e947b340e19ec23d7407081eb07623d9a070c3fb1ec611b427e841b0ed2079c9088f511a5e21147b48f5f0732099c027841300050016002824b04aa093c7a58f511a16078c79b40059ec2481c7b283fb1e46106c3b287692422055407086a71ebe00141368f69058e3d741a981eb1ecd0d4e1d580f71ec509b60218f17008a3d2c0028f651ec20fec69c8d3704da3d741c68555238509b6136916109820d4c2be943a81c30fdc07086f08fef05ac3fb501180f2023421c4dcb9b96196a806c1c11c1928e60de8a389dc716a477142d187fa0b424a1c943000140269a4848b17cd2cb65968cda9d9f01140208ece97e34d245ec45878c4218ac2c34a618ba2173c5304ac995922cc45f88ffb837e22ec2ca931c9ff30b8c50e4fef8caa384a7f0c30528553f7e383858e8fdb03e43f64fdd86d216aa7ecc3d50902369a444c19911112b160ba8491283d2b0e562849115853ef63198fbc9c771a8471d4fcf8192369a7e6c63122453b063008ec09f63167c8814f8585d63e127d7cc670b9630127cec74d08ee461a7ccc1ef0d651fb63f683109e0703bc7814f95809208fa7c8c27306113e1618892b10ef93e0e2e58ad89f03007c0684f5b837e371a7a3cb830b962cfa793cb3f0b9e2de2792c475227d3c4628f81651ce93c3e07f8e9781963a5a782d2751c21179607f85e5250d3be61a4826f1a213b8e05390f29d5f03140638aa69ceb3abc0c5851e913f0c443a6874f0e564a4c44f4da79cea369a095c4db01964c7c0954ed79f5e031c0628ae89d8f02f48164b399672135c4d64ebf8d06391a75dc4d509ba2842690d1151a413aae79780e91f313a9631588fa9d470a44750c1bf1b81359626d80cb1ac93a7e63684d319853a760b981f69d370a5c7084e999fba03ac7c24bcb979625c274bd16d02553a565a789bb01962aba749cbb10b922ed212dc2df0599095e12d825720f53a468ff823e8d7b06d435e4d7b9af60e7a747c11d280136666cc829e9d1b28545858c6125ba3322313c62b0c42189c31681af0f8a07a42c34e8b8c8a2f5a5eac09b17a93a2632492f48447173411144b7899e12da743c5991f2936260128d889b0b18a46c247db89b61f6a695c1e71a553a16365900c9cf713dc23a4e61845a462272ec0491cc121461328850991b19646464e558d8e48922f5c6c30bd516de09e85b692c301044b04e5382d246fa721c0971f991f6631a87d89c6f0a5c9f94dcf85be505a6e0c5c920211eee31b87ba8f9f18c43e74da38c6a4b2a6cbc64f2455362600993fc9b0b113c9fd4d7f8b9a4e42112c5d1044932363208c8c97a724845e94d7d852a4c6a6bbc4db25bd357e3658e42872f0cf41cb83f29a77024c3ce4d358066462a692c031069a0f9c1bf4ce582d6339218bc31706461a8a68fc26d0f79344630f91c69a1b1264682c6c70a3533de06780cd20592dc62728b7099eb09d40824cf383be3544298847299df4a648a04ced834607a266fc645091e134ca20917a99bb473c98386e8993f076c0d94c818c6a357a396c64905d61acc782872c98f312641e34c5f8932039405580b7078d313626880ff2751310e66a824897ff031c36e4be98c62483a491c63b12452f562078108979f05cc8898bcba5625002219c305086521fe26c887e96fb16747fa4b619d5e) (q (ReplayFast.packedGroup 6 0xfbc78e4d8182d64d426afc645114d01be04a806e800b00148114d57800a3d8a697c0051a5d342e0028d0a97ab00145ea4769800a1da269ac0051a6934560028f0499ef001474d4cef800a33da672c00519c92fc60028d80975700148164ba3800a47ea050c005014125960028964914b001445240b3800a02ca084c00502112d8600293f8923f001448f4301800a0c02562c005287128f600293e693e3001496b4997800a4faa4afc0051c81108e002842292b700144f84125800a049248cc0052579245600292ae922300147084901800a34523d5c0050f551f7600287dc8123001404848e3800a4462015c0050055235e002910e90fb03e49bf879690ef480c8ea483f89be33ba41cc5cf178d207e361851a8fc70f149e383be8dbb1f8c659420184022f42181c173018a3e22100c6dd040220fc40f8303165e2f942698838860736e4181481f92be207c43b887d17d62f944e980d7158e032c5eb843f0906201c4cb487d89b6134c4e74877903e1a1441f8b2f04021b0431c87ff17d62f9452c85d109a6035c8068ac6903f08043268e1305ce20fc3608639165e1a145c88bd7103e274c3ff8a5920a22b1a40fc4db103d212e51e8f0c8ee71dcc1df483f965e2f445e384d910732f5c40fcd9b158d2066002808d19fe3602100c20117f11b362ec915a8403362c7458d9917a22fac10086cd17ca134c93980d70f02201e2e48bf290030c3c0fa82751c2d1b3636680051a8a1b0c5c888e501ae19546598e1305ce09cc18392d7286a05c472280a70bd636045f989d30b922452100c20117a11fce0798b610c3e2462113cd5b0bfe4c62100c95f01ae2f1c5fc822709b213d43b8820117ad1fbe2ec92a28607001432691fd2536357c181830125ae4d4c1df91d90ee51f7e45d8dd7239d09ae10781e904d6107a36ecbd10fbe1b741bd8beb17ba2cbc3f78a59099a2b1c14880c903820a7c398865f23aa2f5a3f7c6c10c721a1416f85d90ffe0cd44e98ac517c91f7e5e886dd0c9a1b043ef8591165e2f7456380c91fb11f7e36e837b165e1f7c5ee84cd17d6296456385d10382035c3a247df97ba1b0431c86850ffe2e4456389d302e63c3a36ecbd117f22cbc5ee8ac709263f3a366c48517ad0c762ec8067048d089e2e78bea8333193424c80f3800a36e43b48cb281db40245f840df8d86147a06bc683165d02268c68510810f42a40a540858b6e04f41b380d480ef08640cc805517561b3201ec099241100ee0ed93b0801f2e8c0724005801e0014165803b044e037a01dc0df001e126483687de807317ec30286dc803b4374847856321e9006e36582e1243100660648dea801f238c06f803b0036003c41f801d038e021c03b828708b2006401c887d103e032404289108073006401d801b001e071c0438077050e11642c880390fde1fcc4038f6f06da206201cc0bf0076006c00781c7010e01dc14384590b22001436582e1030e04140a285af10ee3cd417380f901e6125c425917112a9006601d801b001e071c0438077050e116400c8039010a035c01e8876810b00140c386cb092e01ae1d78522807b00ec00281870b5e0b843658077001e504446b8145007a01b441c85d5289100e600d800f038e00643f780d10fe606ec46b401d800a39943658007007600e44ad801d1c561864308912f05920c7418d85af007b00ec01c882101d6079c6ab401d800a1b2c732895b107e00ec01c8019001e171c2eb801d065a0c6c11c803d2822035c24b8523075e50fc48081290226427c0768800807b207c40c8f450fe5007600e85d901120f3c2eb80050d96256c16f8087010a00f401d801908b2169432b806b030e041417f85f50b1e18a473793ed27153cd601d85af007233e437d8f0903c23f42737c0051ccf125c742406b8bb201dc007806b248208fa4adc00505be001c007801b0f22256a732c0050d96001c01d800f0036399c73782df0d46175c73290609cdf021c03b803b001e006c14381c71ce1399e01d80390c3218441624e65a88e00147328089010e00f401d82370bea20f4a1e85a4907f20fc73780051e6a003c00c811b01a200e479e8e6711ae3bec19680eb1e353cf606288769ccf003c00280190236034400380770076399c03585d91c56078c6964e678032046c0428111001e001400c811b01a2021c01d801b041e08fc1968e669cff18ec73f4e6783c6399a737ce6f1e6b20fc00d800f0f22001400381cd1cff175c7154e6f8236416c01d80050072006400782bf064203440ea48d9818a44fa41fc08700ee0a1c08d8019001e006c43b81c701a220fc06288d6907f21dc0dd883e91af00ec79881e71e69232e79e81e31e69089e002800f00720e6400c88cb044d215e24e918e8fbf235c46c803d0072006400780d70fbe215a465c18701a11cce2438906800b001439992b91eba232a734d3291ea9232e46581e71cfe39a2465c8cb010e00ec7eb9045249a07b484148cb810e232c7ae924d1cd2079c0f68e6e9dff03d40778efe9ebb006c471800f039a1ccc7ae80049197238c3998005003640547d388caa02b39fc01d900781ee16ba7d3c79b1ebb168c1664f019f1e03bc80e4e69807639a4077905f03c6420a734c03b007225b67cf81e31f4d250676280ef0e2524ae75384990c3e0f1a480c03b0ff71fec80381e320291cce04380770076) (ReplayFast.packedGroup 6 0x14b432b80c10b220db41b28f62962f1364610487f97e62cbc0fc8a588e4b165c3928c6519a619042cb8b1100322dfa392c4b910fe171c34985d50bae1c945738b1b162e2b64937864120051c96887911318da312c536848d03761c92889c4b9092614b431d80c106e20d7c5b080c9087a116c3ba865f0cee1f2c94389711711443e5e88bfb14b2124c06492be90ff12e443f84b90b22440c29681b5221e31b4625848d0e4b1c945a7510fa77a164424980c9221d21fe5638ae716362bcc1b4887f15b1443e9898472a193001c71550aba7b202dc1cc50a9a1520eb485540b181624f72855d1030d321482854d1030d32147a79ecc7b1e7942861b6906aa13f01ec3ce509783be098c12050798b2e31942698cba9e7b165c5888c651e7a32ea836c07b011e10da835c59717dd41863dd8d5b15cd416e1b2800720ad3d8e003933703b6415a18fc37906ca4ce47b14315862a0c7a82bc52d06f23d8a820c1dd0be940b6720852088bf117c22b4c5b81822442600cc5b0b2e300262dcc5b09b2165c6134c7b98f640b42448c5a98f7123c242859718f5316e2cb8c5aa05b165c623445f888210fc575860d088210fc22f89f896932d142448b48a04711843174f9182d63e425cacb9504894056315861d058b0b1480a82c2a03b098c5d75015a026500a806d16927b1402632a830707b1311624684931889400e26c93189fbf124c2468c469faf0bac95a4c0189a613546004fd186ba28f25bbc68316ed1c5e38b8b2a9f9f05f419c4fa7899e27aa7ccc5351f17076c01d80fd03653e2631e8687089218ba144c0ff05112c2656e84d516113d8e31e88d716c104967ad812499df18a467783c69ebb03ac7e146f184821bc41224f5b806a0f1a733d26f091a2b7a6f8c40d0e0d37ae2749040979f35149de48d18bd62e4c3ee80de907f132c41f44b98b3212e245bc36f132d179624a848d18fd15f6221857c897319640948bcf0972362c665457d89a2179225ccc831bd615f432c8d99091a285445b8ca309a2110c27490570f864a5425c80ff16f122de32b8a15161622dc06288d118c12f3e64186571bd628542be8bb1222605cc3e6867b06220b9c7098deb190628545d88ccb179e2de24d5c4db13551c7e32b871e916f1a1c31e8497154625f405688b727b11c7e13282670e3d326e2648c9b0d6537ae32c8deb02511da636187689bd703042be8deb172617ac3ee86570cb221cc6cc4deb990619142be86591b3237ac5858f5b1cce31826f5d1130f9a19ec2468bb119962de45858f990e4921cea1a8e13060e238a1e5c39f284247641e592cc8afb15f465b477783b6503a2becb0b1be219646cc88730182320c32284890e3a2de43e187c10f961a0c1488deb0e561ddc339829b017e4cf40da8a8f1eba2ec400c8c610c7a3d8c2be8f891946110c9cd88c09f1318f434384491afa0dbc1b3835d1b1200aa7b1c6cd22b630c42e3940c9ebb1c743e6867b16f21a0c6eb8c31237650327adc01916f13cf626992f8978b0bac88b4873996e28545bc8b0b0522320c322887296ef19fc5bb4bc185fa02421c5c19b006e0e2a4e5cbc1139627324e8cbc509ba27425ffc49317fd3cd6266844127424a1a787c067028d006624980189e1b19ec6eb4f0581f246a2215c42b00ce384275dc6cb030e0412758c245229a1bc274dc1af04193a2e3198d789cdf17449764bd98c7a449a41fc489107d1dee3bd84bc8403362c1004bc3891a2f5a2dfceb1083d16ee3cb85bb0b7d0b1e2e3919684030b1c06b8201165e2fac5f289d3158e135c14880c5100e45f2100cbc317b22fe45f58bc3058e08044e98be517ae135c7454201858e080406b8e6f11ca2fac5fc8d4513a62f744038e9a8ed31da420b4e9b89a2229c0538e2f0ca61da2745c0d7100e38d2737c6c308922a8c94e83c49ccb03fc88d4bc189a213745e049cb899e272a5e1c2010caa2f0c24c8beb17221b045978be5158e3d6c7ce4bc3890236645f58b2f17f219843e1872b11762b1a4e7c9cf09ba135c5e149cf939e13544e54e4180fa02340c54e1195460f1c22680868df71bec80180ef1f151e1e3c383389bef0bfc94d4087810e0522215caa3078e1134225837f085600c40434be7a33e2af2163cd8b058d143e26f850e977f02fc6eb4839891a2efa163cb9117ce2fac16386c1040218f43428b2f158e2f940bc88390ffe29640e084c90e561d3437448398c66193436080d710722f1c26a8dbd8aa63e725f3c2c7040212645ecc8e5171d2e4e1828eba971f19343b48e568857412c1bf42c79b320b1c0768beb1b7a4a7c1638201085602fc5978bf911162b1a215caa308561a345c88bf917ae2f945ee8179107d10ae06b8b8f17262f645f38bdf02f210aa6ebcc991bee21826dec2c7094d2f8e6de8b12971f035c3308e470f861e646c38be309962f6a18ec2e3063905ee0bd8240928b2e044a24ac98c5218b47ef42c78d864b2416382e30b5a366416681c9050a12b686181ed20d50b1e10086c30c7a1a143518dd70b5a3664256865511ca1b0c20b82cd019a03947e4876909020b1a256cd9904021b0c2d682cd21ee1a1431e86a31bae171c1738beb01ae4d1c32a8305082e03ec3b485eb0826103c2408ac9102643a42908e4702e212b47228b8e81f72fc43ee80fb0121375e03f808b011a05ac0b3881917e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c2004c5998a23162689c4a321e5307e08f86830bf6181433f89b917fe2d32503cc1f140e133c4f04c1f89a2137460f43998d0619fc1cc8d131372014c59e4f99830e50440568abc960b1a4c31793d920792b5658284d515a93e2e56a84d915c93e0e34c869b04812c5e2668b169e7b31fc26a8c149dcb17ac3618e2f0bda2fc2731c96b150a2572626ce63162521ce22184e91899207e40f8552908721cc26e88429ccb30842e58caa9af7194c079412d81f204b25fec48f197a172c614468ba36e1a2c26e84d117f9346626589dc933734644cd84d91331346626d84dd15951a2e34591b71f4e275a684c687124531ee26e8a14983b12345794c09892a32f2600c495196d2ef65de89f309ae31725dec4d309b628425cdcb07091e2b9a5cacc150b96323a25cc4b9180a13744f94ae1a1aa434c86c8fed02023b9254dc3b507260e0a220c4411cc927de9ba8ae109b22b424dfc9bf13ee13644f349bf89b6137460449bd937e136c26c89bc948b0b8c2eb8a4494cf2e541204a4590c20924031852e93db19648fc430f8c3a0c3a4f2c0930489277e5e384dd13a5227e44f89e3099e282244fc4dd09a230823fbc7f71c2521fe1de81f900a63b42439ca05099e277a421c4d1183920f631d85d50669207e341867f17051eee01894108e9f001c80144b989b613644f1431f8c0a115a08fc11f09720db418f472586ca28f218fc4b90e4a1a1432a811f20d614b40608591063d0f6e31d854b20450e66341867f14890c3e3148d7b19650b6617189228533210c20b42779aaa425a0f7c6431821034e9ec80d2823f0a6425c8725023e07bc13b906b0c761a1432a83db018206d416c82e7060a4d3c17f911907321d3c1b486c312460b8c18743998caa03cc439848126090a6613b934f0e4a0b6418380c1060a07bc83588e3023e06d425c836922261eec240881e84ef07bc1ed872505b20c1c18282ff023e195434284b90c76196406085910a5a17ac41e927510fe0da467b8c5b179a34bc9ec80b7271e257c187827716263e0c14c8481059a0e6213bc5910972196431d8725023e0b6417f83db03de14b41828307018217ac41e92750caa1a1443f8cf71a5e0da44af830f271e06d413b889f09263eba44fc63109ea38348b58e95054109de187827690ff164429685d724ea0304048863b22520ad41a88d2f0e92377c4f8806107e520f632a8685018246940e3899703420b347b841ef9e7a164425c81ef24ea1c94888811f036a1a14060883d16262b1c556836919ee3d8c7c18bcd087a418241ec83d097214b42c881ef24ea0f6c39286550c76030443f836919ee34bc519487f897216440f7852d24ea44441ed872505b20bfc173811f036a1954342863b01822ef48948b9106c60ad40548d0916c234bc9ec8171017613cc4f6483d8b2212e40f792750e4a444408f81b50d0a030441e887f06d233dc7d78bcd087a4d8243fc4b90b22196439282d905fe4444173811f036a195424f912917220aa415c8d191a1120f6888811f036a1eea0f7c72522220f6c08f81b50caa1a1425c863b038e453421e81ef269e41e488684570f9f165c63241ef823e0f6c0e381a1018212e43d3891f234a1c940da86550b224cdc1b4932d0c6244440f78aad1ec6154c3e1914115e50b6639286551c260b623a7c7a7234a071c229914c85b33cf439286551c260b621edc037023d0c3e8db89e485b312e408f87250caa1a1431d86590182164401b82d91b160b34187927507b62f344b2845f816e0b0a1edc65909464444166811f036a12e4060829719ee22945638bbd086243943dd90eb07b62f1a187c1c71536076c16042d98a5a1954342863b018216441b4912906c6076c5b081c7005602dc1a486cd05990b167c18b1284ef4e3c13b8b131f060a6689393190c8a2b7a13bc7bb221a117c7d741efa2223d8c3dd402f805e00cc0a5411f8e4a195434284b90c761964060811f20d64d3c1b4827705ce0bfc1828307223207bc47182cd06e20d7c4cb830f058a15243178f71280600942299435196605c42f98d090622227c20983bf0e9a1d3c14c80f9254e4a4c16c914122f6190c5ac42c589721c94835859101820dc41af89970caa0b1415c883c861f165c7ef41efa22631ec60087bb0f9e19ec0f7830e84ef047c392865504ee1a642df4277823e1c9432a84b90cb21644239853104ee0b3479e81510d86445a13bcd8b0e49047e2c884b90e4a1954342863b0cb2030429691031e5a171c35085d510fe0dc41af8b61132e3e6417382ff1f16244468593d901764e3c9b7811f0926299c5cd89e504f609da7ccc4b90c7614b4060887f06e21c94342859106be2d844cb8f2d0cb23e6422980b70692089e6c582cc823f4e3c08f8ae72622089a08fd12713ca047c98c864513d1449e8db82269f33195406085911f3234ba43fc4b90b22440c2ea852d1e5a1c945638c4f224e0c1443f51298a5a39b41a59336a24f12e42c891030baa313c56386990a5a3cb4392942b10ff08242c884b90a5a3cb4881887f0baa19642528bd3285e3d3c0648bd0a24719542df4b258d0619fc59251198b2e2eca889c5972225445e95b841ea22733342e58c36a0af0d9482b510f837629b236fc4d50dbe3a22850c3691879400e36591269ec73d8c9b58c5c9ec7134c9b8472589721c9485087250972) (ReplayFast.packedGroup 6 0x90205acd8b265a1eec05a811f0cb216ac00381e5113e482c5fd41e58c76364422483c506ca1e241bc9015132e101447d82bb03c902d605a83298d8a0ac617f9122816b4cb408f80d70cb216ac3dd811f0c76323415886a10d2a0ca42398e0f0c52187474d80b5130a2f6c1e287890de90ac608f8c8d0cb61f0c395932d056229144c242b18cb216ac36587bb1a3236441b2854906f2265c7c482b108b1346631d84730c461a8a4c2d04d130a229c5138d192846413a522cc8d209a229c4c593f513591eee32c8f3b0f7616ac52247bb8f763cec170811f0cb212a42d5916327ba2ffc5c0936ea41f16ac018852ea41b32343c052098b5649d484f5015a02a11ca5f3c1871f322f9a3ddc63b22c63cec170801b030e3aec9c582a3055a4f7453e87bb0e913cee6278f3b0bae0b7c84f82409e77047c32c8c4f041a383ca1985ab016a129443a8f7e9d8b19642528ec510ea3d540f68f3a862f0c5c19782c0a40f342c9e6406b876201aa52fc4d517d1297652f84d5099629724fbcaad13ee229a392c3790e4948065c491af17d147ee5a791af120e2d7253fc3af0762146a52fca7f116a297a732cfaf23363992298c5d70a62247c0318dcea2db172c66c4e1f8196387c935865a9a3334644c7514781963f32089c1131dd142fe83381ed217d2f6e00b906a939f4a4c3e18631116a451c5ed41d7920e075a06bc0d7139e391a0ebc1d718290c7e18f855283af46fc2e9916c82f735540eb817aa13f373c84f820e978b2f145ce51f58d963c4a59cc48b265d26d64da8b38a09f413c52351e1801e2e0404683cf077d47563a384c1033547469c98a8ca39f1a0c5a751c9a39218ba8a8c04d009201d40409150a39b195418385be983f047c60f51c98366235a8e3c9f1238b0c1470951c3811a0f3a719c4a3076937ee71981e71bf53c5e78b8bb68b7716ec89045e98bd24d928dfcc050ba629b28dbc685035e09aa5eac62b17a93f7e2e78c04941f3f7c5074ae195c232da8dac9f107e546c666b85c9199145e68bc8e04a2cf47f42f946ef8c661bba7c7c413082d107e07e91c1083d3c860b383d88fe712943f9482190423c840748f8e9e6732dc2e78c28990f250c7994c3586a2459a45ec8bd18692f166368e19178a2d3a5aacc8709b6133450447af9fde3ad489e83050f5e1dca5a4cb49090a123c5aa4b538d021a0c2468b52a35f2cfc26c8b4ea3472dcc2698b4e9f8f4de49cc408982f2022261acc350ba62a4a5fac6331f8d2f265fa8bc9077a2f7a8cec4d91861466626c930aa3273f2c0485175a77e4f027f6c0e90e253f068ba8a9c95c317445464991899a136c4fc47938ba22642036c06d010d02963c98fc11fda0294570406d80da01e48cf518d9c32134c1364e1998da494c6334a0b9416332227cc4f91ab6178c70c518b80f601f42fb4a0b8b9e30ea358c6b1048127d65058c5709a227d28c4c6c70721306e26b8c1aa30318cc9604c819852123c6024abd8d023202199c333157929865308a8f0ba630c28bac5d1199145c6246849518193b4ea1d823e905f01240268ed3105d0a0e1418fc09d57411487d4bff97fe3dfa37aceab01e21bd28b0c0270701420e3f785aca08b45845f9455ba11e03bc7d44559a08a15642ad90e2a08b42242ab90949f5b3eb40f181e720bd3eb684181ed2089034e01a80d29cd33eb40f38e689f5b3d0c0748fac8773153c1dc516d920e29e2813c07b011606323b5c09d0ed5044e0899026a2bb324465784e919b50ece8ae83b2a2c349645fd4a0b89b6133450543b398fe330c27483b2a2bb4d649cb83b2886f026c21b515b83b63df28a9c2670be5321e62a84d113e503ce32a80f2962f2c5c9d64acf981613444ec4a0389aa133c26e8a0293331234643498b933213745674985930a1374267898a930b26142688a5c935b26b426e84cf136526b659b84d11359452e3228e7b09a2133c4ec51419d6a1954659877308260f3c3f18027022144f632a8cb2a25f1e646c349dd89a2133c4ee4ca999522eac5b0512d8c822bda893c861063a0984a1d48a590c2385c0cd81a3114a37d494451198c8a12243c04e8fa1463a3c94345b98cba1f0c94987990b7135d602680491ae9325e304845c8d7310fc35c4c598d1a1a2a628cc5918a2133464b48179b22205a507cc9709a2283a88bc4d91879267e2e68a3493332664267899ea2271884317510d82e62ea2881c27b14f1439664c90d590c200f418e50d3837e06f451150979342154a804c6fd0f551ede21f87b69033022c40c4d198b9626124edcd1913b52ea64e281791421270e4e1817325562ea2772cdb91dc91c7e131871e92b718dca2246278c32189a3fbc36312b5188631087f681631194058403b8a6a00ea6c4c0271b113ad63619008906f010c75a434184920d0412346b989a620da2dcc6330b71166633e86b88b0716642c142d184a60b42679c26319e504060ad81009c1b1a0c70649c3938605e45074acf89a22b3a249c493091a2d1283cc61f159100e608f8e470072314a835c813079e023406d91a89467047c9c78a331c8d307e60f8e468fef18b43fb83c4a0c30d4481ec035070539e673c8e46a04718bc1a88465284d3f5640b8e469acf1a846b34bff81d23f5250dc6050cfe4ebc5ff8a1a9883413472349e993d213446204fdf8996135c5024fa78902)) (q (ReplayFast.packedGroup 6 0x148c8a083990e5219dc8b987cd0cba190c73d8c8913fa110460843998732172c566942913b10e66589942913fd0c8e75f8322865319843e1872b0ede241c1944317862e323408f806d0cba1f3433d87c3254e1cac6368b9d13e62b9c7478b4e862f0c5c08f8485191a19743e1872b06532bcc5ae942914010c5e18b806d191a047c32e87c30ede4a9c6368b9d23f627cc5738bcb214604748c141e58242079218bcc8d023e01b432e87c30ede0c5c25c8906862f323432e87c3062e324c25c876f254e0ca41cc845701f210f41e24317937a0c5a291cb350b962d6a254c43f12b50e6622b89070c1a502c191433b8886256a194d19b120e2bac70f89f8864726c470f8aa8862f2adc70f89c085771f8412041218d1a291205ac8a70c8a190c57789fd228e311a01cc0391c8e1a0433f8afd2492314a037c08f22fd01b605a806f05c20484296859f06e23ec432b836d1e5a01b48e084731b4a0d7c31d8997160a2442036c69306be0db432b852d05c218ec6d28b61132e02c4582936f00da24448f0822983b60b22090c0b506da01bc05a82bb0242444403782bb04520bfc05a832902420b841918d09023e0c5a090c5d70c763a14801862302410ca603782bb04520bec2eb82e1016a09046aa927107623a148888fac845308a43629122845301bc15d85d71592444415d806f0bae2b247b1904d023e19843e1876f04510c5e33087c30ede3d8c8268e651c8d0c5647191d885770ca4037811f0cb20aec32c818722ea3234170865b0f864a9c3d48399162e0c548d78d89271603e418b801918ce3e5c5364317a65a2c4c7c58a350a56493c6d842bb88023d8c9968c40845332343c08faf120e2e52109c6290c463a92037c0b506da01bc8888d8b00de047c0f292db1f5e4be4162406f816a0db49df806e83131f14107802526ad01be05a836d00dd04861d88f2c80df01bc070c2df0d960c5a037cd8b016a01bc070811f0452167c32b83a321520484736406f81c201bc05a811f265a5024254859f05e6454c8e981e481c302d431d82bb01c2175c16f824103120bec1d8927083130b7c365833b000e06040c491b281c3196499680e12282316460f40e1816a4cb415d811f0cb208a4296859f074642a482680e1281e06040c482131c8e1dcc3454229991a4cb411442bb816a047c31d82bb205e474c291859f1c1e03f4254452385fe195436585be85771b2c15d82df062f001c49141e5a09a079215dc0b5023e035415d859f1c1e434483b8f7f1dea087443a42bb991a4cb408f8229897207949058a1a8227204c551834d20d502d65e18d8b02260b8405a86590a46327c15d837906ca0c5c02482290a62009467e45318a6200ac79684730b550c5e2eb827f048e0c5c2d59270857719640898c9f0a4602d408f8a7d057602546a542bba3d6358c15d919f004a004c0138cfd894e28f215dcd6328120b840a48007019e033448f82ba94fb0bcc1b28a7c85770aec2399056993f18ec64f85d72191327e08980b50ed64762291c113023e148c64f8f63209a391c2918113193e3d8c5224c9f8bae2b2631d874e8a474cb408f85231ec63102291c0b50cb2044c3b586cb030e12942914315a22e31b2089c0b502260c54140879d15920c5e2eb82df048e013432b863b06f20d944cb87c5000e0c5a564c3150bae0b7c05a82810f3a091c13f8c4f041d29167d792fb05890c566c58315022614b405a940908e6358c82d4315a09a4cb408f81e4822702d432c81130bae0b7c140827f0b561e7452241138652044c996811f01ad044e18a8ac9209a323499680b500de047c32c8d6305e616ac08983210132060467e82bf0f1246a444f87808227047c0894ac98d9602d4196876b0a4129f61e78812862b02d432c83150bae0b7c13f920f0b56291693882468953035485b90771dea3dfc10c887487334134996920c862b4cb405a806f023e19642d5839903cb12e472340b58c7602d4296865703ca0b8425485d7048209246f280630d520d943e28997062a29140038f7c948b0cc4519c00711f90c5632b8f89000e3df432b831520463e9472984f28d53195c627837d06961f140f4858e8953079405a84a90d52047c3dd881da65a055a3ddc52d0c76001c82b820d08e51aa617086570a5a18ec00d81871b6e3aec15182fd055247043dd869323922f349ff86a88953362c05a81e50cae18ec32c881d146612a485f4a3383ca18ec05a8657103a19648b1932d05c214b408f84a927ba001c522814b066228cc789854d20ee07b48684a458cae352c018925706fa1d241a582a50b1d20768b182e10036061c75d938b05464f7453e814b00621d220f2c0b50a5a07942eb82df048209243ce881d06ca1f146c5865700fa495c8aa858e903b313c84f41579b22055c7ea41e59b1602d40f28007209a14b408f863b041a11cc82b8d91265a391c6f3881c930b227c72347bb8d9618ec00386a288e70a5464f420d8cae06a410580fd1d36023c56441e581aa313c707820d1d8902d632c87bb016a0b840f285d70482092403184728a931f147969275280a0542239c04d06ca175c17085ab24ea346451e86cb094d079619480b50cb21eec0f2811f057716ac2f784a7208a44220f2c2e10d96006c6db8ebb05460ab415491c10b563464349863b06f215248e440b58cb202d42eb82df2412) (q (ReplayFast.packedGroup 6 0x27823c0cab5163a11060629182862f110496d811f0b72110408f800d062e0172220c6590f1e1e0422089be8f031e3c0ab86590f021eec4f389e1228219fc2e489d68f773d142e48c031356304a3c0cacb162619fc2e487808f1f055c08f878f0d1a3d144cd478f8efa1f0c3b7872b17d217245898c030ef627823c0c7d915991dee0658e588d532a940b98f8481af035c330468b823e450473d8cfb140d055e0ab85cf1e89055e08f8b1302ae1a2c4d0914113151a2e08f8fbc82af2c4c2e7868b0d52055c26e898b1352085e5ed82168d6318f435847138c7a26b44da86b188920c3c88941578d062fa40ab46a98b9e266c2dc468b932a22ac559465b8b9e16e22fec4ab226916e631885b90bfa17ec6bc405d80ba2c2a311cfcd0bf6181c89f45ff819221da2c7ca0313b511ce29a84728a93132c4ee44ad80963d7a215c6331fa50f96171842a873313443bd43538c922dc213bc29519ed07966c390ff199d02d65f382392005016e6c5805a80bb173c56c405b823e02d402d805d1e8a075e2e78c3c816b016c0068cca80b70174006877d0f861e6402d91bb03ae02d452f827683af46ec65b8a5f186102d67438b7280b7075c3be87c3254e1cac02e805b001a07948dd8353016a2de21a9c1870d960b7c94380bf2822051407c895505ce3aec11c80071f1907963be87c30f3219f402e83530732079413b43999d0e06fc8908b4c86a700348dd8c3117d2136463043299b6e0f2c8c941e589b2079218bd2db0b9e32044f18e1f180909de74381bf22422cf20ebc05d001a46ec7a28c3118f6075a0f2c5cf1c45075e320867d2376229a02ec05d1635055e91688a680bb003432c8be100ba3c2c58940d7a25e1f0a02ec00d1615016e006805b00ba035c45e8f4481af2c6c02ec05b001a0174530811f0efa1f0c05ac79907c9017602d8a35023e1df43e1879911b9016e0068ccb001a2a3c585800d023e1df43e1872b27ea2de2006c06d016a016c8a88659001a0de41b289970cae14b4166800722b6415a01ccd070515003605a852d00b601b48a885d71f62195c08f865900ba0034171839901ae450401c84810ed100e61948faf0071035e32c91f906523ebc06b405d816a14b402d85d71f6201b408f800d05c624840f2400d989e195c1a080310d520df4358824106960174145800d03ba163a052c2e31a11016e0eb836d178602d40eb836d00b6047c0368659059a4cb434282850f76055c361882f08c22f3437582b51ce1016e05a81d700b6236c3dd405b823e02d40eb865900da0b349968277195a391c14287bb2656012c026804900ea01fc04080831bce10d402d83090bea02944a484670512380c38980e912850a26424882b05d620b213bc0b503ae18ec3438d910892084e6be905683af02d40eb859f00da196408f8285059a12b20ebc06d0cb224841668285094a42fa06bc31f239e391a05ac21306da0a2432c806d03ae047c05a80d705c6084c13b82cd1a250aee0dd905481af084c1b681d72222047c33087c30ede075c06b8f630c62391c18b91ce8513075c888421383ae02d403686590576084c171828926960de41b282e30bae18ec2d5927506a628f2109c1d72692084a22bc36506f236444cb85488427115c0eb80b5265a0aec32a811f0cc220743e192930e560de41b289970a924e3c10945499b12247c7c4445783ae4cb432c811f0b5647e432c849f1ec639e2109c6311c8e2d8c57c93f514b9075e0eb836d0cb245d403680b504261a1436182d9023e4cb47f7845705ce05c47228b25173a391c26c8b9683af084c0eb848111b619543b441d78426195436185bf05ce075a298c6c3082e1e3c29041d78426047c33087c30e564a4c05a81d70bfe01b434286c305b24cb432c86310b560b34298854908ce39140788f668bff3644224913d1fde115c1cf830508261f722a4cb8d116a2c8c52693f51571075e05a82130d0a1b0c16c811f0cb21fcc5e9938f03ad115e89e8fef286a0c143c7421384260db415dc06d023e323432e87c12526445415d8631178e115c8b688b51961115e3188b2f08ae172c45a8bdc88af323c6558deb17690aee0368659023e084c15d846708c202d46c48fcb01ca16ac16683239ece03a47e442bb97861964036811f0a61084e9df80b506460b8c036865905120dc46d282771e5a247c796861d0bae18ec166821302f615240a880e3057509de2eb83b1059a419c0f1908f02f705ec13b432380da047c5e28c8d064641349968e4709b2006456c4323a65a4802144c92100da047c32c81ef894a14c20ebd32d162e391a06bc68d03ae46fa05ac0b501ae07bc1b6934883df035c1918457016a047c8a08b5306da0a244e588a70c8a07ba144c6310c4619742ff86450c8639ec4fe8b5905123222311c6312526273c45a89cc81af0c8c05a811f0c460db406b46238646115c08f9141271e2612191c323016914c62d58523859a43ca22bc0b506da02d4191811f191a115c33f89df114d115e5fb89d117d10c8e1b68bc70b962fca109c2cd04250c7e31883170f86196c2fd8ca4862f1dbc18f40b5823e196418b832307323ebc8e780b48733110496d4323862e047c32c84570732196422b8121064600e4322914113ee391c70f86830cfe26e222bd2d90883450462c4399890a0e6405a86830cfe2d6a1ccc48517fa) (ReplayFast.packedGroup 6 0x314a12928717ba1cc43098f0526410c0e3818718814b2f5c1818bd114b60292181cac701920a4414e87310cbe1ca491b830317f61b1c31c84871b3619247028da709b2274c5ee8bc70d0e1ffc52c858317220b845f989670f3e2faa2c1c29127c207e45f94303958e080434286c701924a1c398865f17ae38146c58fef13a62e4417382d920a22962052cb910ca2239424c80a50ed22fea052cac7052218dc3288ea70b222f5c36382eb20a20c0c52c89d317e6160c5ee80a51d422faa2c1c649088613a42cc91250a522f1c2a1c37317d5112e7438b2e884b08045fd864117d62b1c2c18b2e87d71dbc39584db0ef50c5e2ef85c9062d0f960da805a85eb03140ba9424845309ec1144289823e3c52114c1bb0367088c17a93f4833f29345d8403980720fac2d081b3031e1bf472086c7093234340cf89f106ea3c440b388d703b318b430f822883670fac2d0828908c206cc1f28284836711841f585a1051200e4225862d0c3e150c46b837f1752275c559817f0ed227c421281d90365275e22684491a1a396c4eb4ba98346385c0e449d79c76021a2a1c28907d61684230837507ca05c42c885a10a851b8e13d8a868a8729845f589d70a861e8433d86e317210fae30f8ea7031e11841ea869b1c210a2601c84610896187c314836d0b3a4cdc226862d0c4a18f41ea86990152253a01cc61f00ea01fc01c859d1d4e064a01cc083010201fc03a8011009a0084312861f0c7a2ea45d793a70d8e317c24c851b0722067c01c83eb0bea1a8c83c82a903160734171894105122b425d7c07f00ea064a5d4c6c1098608025c9c5eb1d6a2e4c0484b8d8b964b9a5bac1c5038600aa5b8c65105991cb6272872c96c709c45d782a50afd293e8698abb0376293a5adcba902ea44345d64b598b3a3cb21a0c03700620d02473c8e717c52d4e024804f07e51fa608f8641114d1de624184e509a610fc74487790fca1fa43b78673270636825a1c63722892cf606a8f228eb3433c6a68fbf08da3ee2238c4710eb207b40f38f9a966f059c94d496d9cb6462c91f85f6929703d44a580ef1df9228e4518f0886ab29b413d8b9c85330d5414c44718eb211c44b64b35a00e3eb2592c2370509219e43383c4964737c42904b179e9e03a47da4af9a2062e82371c6e914b106ce014853503661b8c6cb4aef811e36ca575c35925992b467b580f51e0527fe0a589ff02912b2e487808b24992b2616a80f51cd12ae60099160956f0d641e64ab39cb64982132c26522ed208641081f30de92aa679480e91f2529f6328918894cf103c2fb4a5f852e45ba4b7c04d237a25ba52ec59d0739293613d8a8e948b12047428400807b091c01e8248944b0b8c6214a1b8936463a508d1671cad281ea0192b722ed22be93a802b038a1fda3dac5a31fe9065e16f88af032e477417d87b493cb27945334a038d0e1fba455cef9115527fe0b1890e8a1f1a0428749fd8c7227f222fc45f0c5d27f634286c10ffd27de32886c70739279e46d943493c7076c68549e18c8e2dd24efc4490d0e18f401b933486f30de44cb48c183be4ddc2d847eb86c60ddc4cb478b8c6a18dc57144c58fd61312263c4c70f1623024eeccc113b7134c63549d994de032c4c949d7837e06f45124979837e25e23d8c7b1230a2ce23dac06101210626364899b05be18e403385d90fde218418e874b04fe477c0c446cf89ca192433e92c50f6a1b3a4e8d373160d273e5d684d3173913e631984f8939b09ec51a49cb837a47c24e0c1d1235a34f4161808b01c926fe3168295052e3d6c1e38fd101a1250e0008943043a3d224dec67d258926de1a389449363003c8b480e487a70d641e949ad85c20afc20281970f8a04cc12249ab8d321a8419f49a9a7b64d5a4d0cb810789266e17082fd1f9d265666084d51875262e32886390c5218b47b8498586c20dd451e46038ba2180a3cfc1c105224e7a301c1c1230113e627c86030c0a1e7c2a0458f9406163a45fc8bf20e125265838aaf12922bca2c7c58f0a92306a4a4c6832231247e3618fef060a236c5f848dda49e2c4a46dceb50caa471a46cd4050f8a0b0245ec01100460e02455c309069121de9e89421012121d60268f9490931a6c9a247f380ce0b8c64c87f3028d20be1d683af21e520b6224942090574aa48cf481d87d61d3a3f9c0ad27b91f663c78d3481bb037405991db03351eee97e8ae68f2f02ac9c5478f8052490a3c0c4e515e51ac6943911d12a90ca622483288d53269426d8ae68d1747bc65e8d7718cd188e2e88a348b7316e426584d1142116e664e84d714110c5e5d38d210f2d055e0068157186200340ab8c7b001a055c08f83170b721a2c32288a70d06188c555468b823e2bb4311c0c50c4516e608f89fb0c8a229c34189b6862f00340ab811f062e28542dc86450cba1f0c395943116f116e60ab800d1905085e32c8c451d19055e0ab82170b723d1455289a115a21a0c71a8acc8b73085c18b8157023e00347938f33182a191424481bf1b950c5e006805c842f085c18b8157023e00348dd86a90f021a1432a86b10b72452c34584d10f1d1e0608f89e716860a4483f88d88d532b74342811f154a2b7434186550d622b344c58d5e842f0c5c0ab811f00b600348dd8be90efa1f3433d87c3254e1cac320878f09a21e043548e8f167a085c59b478f99f6)))) (q (q (ReplayFast.packedGroup 6 0xee46c241979f8e1a1c036852d06d218ec32b8db9005e08441bb87eb1a5e0834239406d80da05f60be8801210a2742036d1a3177a01b474f817d005e065c65d85970efa1f0c39593f513a1065e5de806d1d3e46340be84d30f9e12c4625417d93a205f44ee8bbd1f8e1a1c31d82e10d920bdc7b1417d90022ef47e382e10d0e05f45b489dc82fb277401781c123460a4406e81f902fa0b9c386417d82fa09d4165840482fb0a4401781c1040a088a06ecc6709a632f2017c88b005e072c3598bbd1ec6474403a87bb18a100be3598d8b177a1acc7b191d100ce176403a82e11b7200bc30b86970c32184406e81971c2e21848ee8a250f8a472c0be89ee832f019c2ec82e105020cb47878cd5021a0e7c1e4909c81bb019c2ec82e113360374a108ac481bb477419b402f9b722ef435986871ec6474403385d900ea0b84789832f01ba18a4315861d224e453446c8e1706660cac1cf810f005e32a41ad40dd977a1acc8e88f630bb2019c34382e11e260cbc6dc80dd00ea222c0cb808f011a0f2447e849f072e195c9dc4197977a1acc8e88f630bb2019c34382e11e260cbc0d188af032d0cbe19783311449065e6dc85d905c225947878197021a2b124b2c687064a0cac4d089ad078922be2ec82e11e261a1c03384c11e1e052419283311a360d220d1cdb923a23d8c3598bbd073e187c3168451034621844578ac483473d8c8e88bbd0d0e1acc4b281a3115e2b1470b488ba3a23d8c3598a031f8d1ace3598f6283eb05240fa92848d671acc4f689db111527b644589ed23a11eee34687ba93db27b4269868d1e8a2b9a445c6b3111633023ddcf450f75222e8e889ed0d1a3d1458347ed852219844458df30fda1f324f6cbbd030620024ecd2870e5248dc14882e3063a21840fa827505ba491407c81711e1d275e08f913a8d6747445de8f6313fa1aca4e9d2750b46313a457cbbd00ce0b8c08681491bea4f72359cbbd05c6273c8d188af09a6330c3598b06915f0b8c57386b318d9200663084d3196d03763fb826701b91fde4308ced1c2d1ba62ea86510c721a1c1b4852d06ee1fac3178d2f202636122c1c2a10cf603c4374451d8c9e0f5228cc51d0b0611621b1d02d1c75060e31d81830337001c3ff4183830632641718f0f015a066c18e837319d1066e0c18c9905c63c3c056804b0336060c64c82e31e1e02b403a88611002218413082e303063c3c1b1869100ea18ec8ea943a86c71a440c18c9905c63c3c056804b0c76187c30e83770a321fdc331836906c62d842d5480189d6467a28cc18319320b8c78780ad0096066e1b18b7483070d8c0c182e30bae18ec0cd80070a31066e03385d707e6060c5a9819b00ea2bbc452419b830a05fc17185d724a237d45ba909c830701d472d819b06c6060a0cdc19b013620020c1d195030601d472d8df51bbd060e03a8b7521a901d603a854f10c20dcc3f985d70c76274a03ac07500ce175c93a81831b9d01d60278075010636dc400418386c60b8c4578183193202b478741838c76175c0c18e1713a7001c19541838306019c1b188af1f32071493a85d724e2023c40092071bbd20060cd836908711fb60da867b177d1c3e3f680bf250e1ca439592370e9a200438747ed80ce0b8c64c814902e21fb235ec1710d611ace17580670d661d3439592a7250e497c4aa46b3a8021acc0b882751e1e218407c86bc928718d46d148fd8846066a14fc29f25a21cc42a0865f192d157e26f84cb0abe339c33881712729131e24584c691cb18dc6b5487786d247a2238c4711f59201e2ec86c30c2e1a7c30883c519660f640b5827310ee27c403091ff286a026412240bd8c5218ac05e478b8c661e2a3e8cfed0f3f250c643473f802a1cfa24fd1f9093e3b8a18cc6cb063214823bdc0b30a411cde1ee8ee88a87276451b4425839237840c4c1891c3606fc51b41899c362a42052c7d10fb501b6170863b0d0a1b1417b4019814a2fe408f80a517f22b1c5978019036a109200ccb2f014a00645fd806d17222b1c100818913a62fe4006877b0a860b8c1b9883d17a22f944f687370cc202fc78687cc8ef7003414884c91be619dc3e683730cba35144f6454394b206ec563406d80322fec10080a517f218ec342818913a60b8436282f700da06d45638b2f084b132433b87cd1786198200cc0a517f2109456380a517f21df43e1872b003206d42648b2e80332b1c0528bf90c820034597837300322f420c4cac7023602945fc818902ae06d42a180c51786492a225c56125fe229a0c4c0a517f206242254543814a047c5fc41898312150a225c11f014a2fe45e884db089506b60d692868897248470f4189814a14e41008bf908962fea0bac64f14b902965638b2f014a2f940ba8bd101920622367c1792065160e577915289f7134c064849124d23e720c4c4fb17ad05d60ba8a59052202945f2818917f64cf4395874d1b164f7c5c8418982ea296414880a517ca19442c18b91059638242c8818917d635fc5f9418997ae13945be8bef267a1ca488a930317e505d60528be502ea06243818bfb14661b2436747038d0a1b0447e418982ea0a440528be504022fec0c486cf9722160e0bc830317ad06261008bfb17d60b8c31b86510d920b2c704918f17e6201c2c8848117ae1b3c6e084d5036a06245e34175814a2f944e984d702ea) (q (ReplayFast.packedGroup 6 0x2c4c08f8b07092a035a0e5c3731626047c33f8e1503962c1c24a84cb1c8d072e1b98b0b1626047c6a28cfa82c30dcc585863d023e2c4c0ce8b1b02c22afc36691d3146a2abc2ee81f9139616ea0cec11f0c822c4c1b98cfb161505864d281730caa30740ce8b071a8a05848bd87cd0cf611dc188419d934a05dc57981610e3a1f3433d831105ce4b220b0c63110f21a9436186c5160e2afc0fa8495023e19843e187cb0f9a19cc33d81cb134a135c0bb941d1c8a1444189816104a20fec948819d05f235ac1b98e1483971b0c58381f5092a047c32a81ca83eb1b0c5cd8ae7160e047c33086b915e507a65898e150306267a0e5caf30d8a2afc0e582e71ba5072e3628abf02f21b1455f86610f9a19ec3e187a9107e0c4c57f827508922abc234839f0bba1fdc1db8b13146a267c2e041bd82ee11dc722402d805a02b409b80d0832700dc1bf849b10d90636171806703ea0c720adc1e7218905665d387a10cee0a6c3038744829b0e948d34141837a28aa091c1c902462a3c58582cd0299048e0ac81411396048c51a815b20561f0a0adc65d0c8a29e2091c9cb03920a140ad8abf139a048a0adc1411ede056608f8140829b0a140cf82ba82830a1478b81c90312048e16690548203510438e40dda67632f2051d1c50fb901d67d080eb1ff901ce0ac8a6480d31a8434c87871355015e03d8267160500a68ec816b041607a447886f305c6005401489231e3d01560e5900b041a015484683ad0396402c06e8055211a145402b90110319015e0e5900b00aa423428a80691d9203746f7811b00e62acc21c8431011e0fd4206840b081e0f5c844908b212a015c1a186e50dc248443478ca10786424c705820b00ea420a039c055075a4232034c055211a0fb40398055211a10c402a908d0396402c034813d1e7e03d41d6908e80e7072c805814100d30154721908c80ab037405181cb201601cc0348055031501a608090890396402c0b28fa9212211ec051855b01d23cfc06a849717ad015603980a300aa072c8058181024647cc0348f3f002603a40728fa8824737bc6f680dd0396402c02a80a300e6060436586ff236608e47384073820242240e5900b01ba028c0c681651f52424423d81631fca010c0b39087029a455c0c7902707f201546f68def01d23cfc2db91f30ebe0f5c366907d05a2094484a92130bee484403940a3820242241fc80550396402c06e811b027a04cc79f8fe5014603a47d4816502b6064c6f68def02460c9419590870eaa41ec4078e710a9e3982091c03101ba048a0adc0550396402c0a0c13d1e7e03d4847814101ba37b46f785170d4600c4091c6d507e20a34738410180aa072c80580dd1bda37bc0808f3f01ea423c1d18018820316dc09e91f307e246cc0b2838d0ab5015602a81010445041e908838e8203072c805871b057d01561118ec90396402c06e8ded1bde059468d80e517023cfc012801f013e3f94102812301ea095c5eb908f041209342538517212204040ad908b045a0b4c15e9087020e098402a42d3a7ae105c428424d82ca039401380130cce26a471b87610a8a317c1c042098446095c12681cb2016346c79f8ec917023f94091816501ca007c10280dd21260824845822d0ab216245f74257849a072c8058d1b1e7e3b245c08fe50246088c0b280e5003e081406e80f5211e0ec4849811f0412422c11685590b12334435d8761135108261ee8208849b072c8058d1b1e7e3b245c08fe502460594072809f049a0e8c07a908e849b0cf48488101211508b613384130231088e0e5900b04460832114cd710fb1088e738822320fa08a4845834d1a5600dc1d8854f03920dfc8fb8e168453088c08d8ec907ba0fdc1044223a7a6424c00c83b1211e156c07a8f3f015625f2106d08f0ab603d468d8f3e8413107402b420587f642420ffd1a901a9072e0b880f7211e03c479f88f7034702ac82c4107a0f6095c0834055808208240f48211212a015412f9230820f0b4c02181ff05a6010c08387410e0213b206ec0dd0346422403e8205211a424427e832e834701f4848820d2116072c03c807b00fa0814846850120161eac764809920fa068c03c807b00fa0814846850120161eac76483fb083a0162106c205211a1404805809920fa01e403d807d0f563b241fd834307ba083454586e50dc24844347884509be0f02106c07b0347084410e8215044640fa06ed091045a3b240d1900b01320374114908a81bb026483e80dd040a42341fd824d08361d9c738922100b2084410a820c849b01f40e5c3d723d1068e0b881a281bb425406e81ca82bf12ac1c440dd8082081484683fb04a60ff43b286a70496057c06e422da1220bdc848908b008e024c805809520fa0814846822d20f609342b9422d812a01ec738822d0f790bde102908d07f610840498205211a0fec3b282f7012a41f403e8253049a425483d83e7079e00a40f441cba0fa02640e542f784960bdc47b432f8f46423a17bcb811fc908a683e8205211a01ec6c68211042a39c4111c7bd20f5083668f907a840b026c0e5d00b034701e407888f7068e3cfa06ecfe517023ea2036cd491a8e1a8a017c9d123460374036802f0452273a0cbc59d0dd105f60dd87c30f9a1cac2c1406d9ec605f40cb8fc700da00bc10891a50a5a0da431d8db90d0e0ddc0e38b610342) (ReplayFast.packedGroup 6 0xbfc26e84d118160dcc63842ff932227a2139c113090a09cc2688c5509a2227c1b98ca284e727cc44f83731429044e5e18481022609cc25c8369188909ce346824f9e8a035a076c02f0902047c24a80ed154602fc583934918120db488f8c0081db1964076802f092a123463784cf06ce45c2125c4491a4a0e1a113c65506ce10a41eb86c3002613dc34282270c320f6420b8e550a4207fc38d82a304e604a42d28ff3218643bc87b88c107f6015420d824f04961d92158c94b1f59089e72a8429044e1a7c1f383670d0a26c436180130d0a448c19582ff11824eda113c6c31caa089c19a85d90562048a113ce55025216941138e4e87cf1b0c790943487bb3bfc73443cf919607b40f38f3084cf15bc72b426584ce09921e4ca8d04f62eb21e1c0c912850ee62648b72872f255408e9286871f495465c42f985f204cc72043898a4e180a1c0c64f27490dfe1ea8b7122850d6e9a983ce81f718f432b80fa82270d9c089433d8c6e15ac706856104ea06d433c8ee704810cde2e487e88667173c26a875286631e640df88e0865f12645c7432b860a448a192c49d270d00f634c803d1dc10c3e0bc830285f3058c17c42f789b21172169c5350eed0ade2968b5884c3035c58c41ff82d6338a0fec817005d07ee3508b04803f007c25641d18d0221ca0e7c67d0dbd066603f8818832f103c81641538d8e147a095c0c509ae4c82088c631089503f607f86d914e503ee4df862e81e70ef42e580ff284a23d494381530e5e1ca43079173246e446c25d87bf0c12111422381fb03fa16f4204874281bf3d843378f748147317401785fe8053336c1758bb6802700a42f58d7b0026125c40993410401004e07d84150052028c6bd801301e60f12009c1991b161b0c014811f1af6120433087c30e561e6437582e701f636e40cb89e702e2391475a85eb1c5e17b43d58b9301be1dcc31080fd0ca61a1c07c84c102221e248ff8bcd004a004c0958807047e18bc2b68577036a149442582a10a7e2bb2095d25b039e1e7c51189830256292a0ccc19701f603f405180291c5e17b436186eb0bd6362c6dc868703320f1407c816b012227c406f943502e21eac76b81d110ce0b948e080250026259c0e78a1d0f3e292451b8e9714dd07460cb81990d8600a471785ed1b721bac1e2816b0bd603ec0518ed70122037c31080fd0d0e201c2b6857f05a900267b680091e0d066605180291af603ce0cc84a5032e11440148db908520daca1a929701e506660518226832f450407dc0291dca03ec31689c881f700a46dc8ee511b6065c0148ee501fa38bc2f686c30dd617ac3298db90d0e1f8c575816b0d3e03ea0cbc0291af6204c0518ee51c5e17b46dc86c30dd60efc0b588e3094903f60148ef720b235ea079c9e31a21028e34380290ca638bc2f58639033235ec24e8db90bda3ad404880df01e61eac05186212282065c07e871119e2098207ec0291b72194c2f580f301461b0c8a08eb50ee618e46c5868705ca343a079c0291af603cc71785710cde3ad434386391b72194c2f6943513e20c3c007819913160e7c966928303a903ce01486c31c5e17b475a8db9286a27c41878d7b093a18e437586530d0e11f415182a91646162a06fc099013a50d2014c0df005250d407e8a1081bf00a4a1a80f301be36e43438eb50caa3fbc4f391c5061e238c252863d08923e2415b82a303a903f6205840f0db903ce01480df1dee4162014cdb90d8600a40798131078a0efc30f8f8f014503ce0148eb501b607fa014c1d101e6145489e86551b721ebc051818508260b4c1df81350266144c1cf86170d863c4c6c5868700520b644b380fd208e0b3417b40fd8aa20032014c3bf073e19547f791c5227a362c343832501fa1fdc0144325889e048c3fb886d047d0c76901845a83a319548e2913d0f5e17cc0c28413077e04d409985130d0e4a04079849d03323fbc0e889f705520c741bd855108b107463439281227a19548e285f308260e7c31680f30f5e37d433781d10f8a34f411f83250a9a176a192c49d063b20f410042f98266402217bcf171ea10b4e209881285a30dcc00642bd8b3a147215dc2a92535098600a895284af00840088de5038d093630f862d089a2702116c4d91125062e720818b1d6a17e2111c37306ce16a2109ca4915420bac52a420d83c621aa105ca39152606ec587420989b6387a0fac2e719e9058608f865c82030da400640d782022c4c33f8161058a047c06b8ae715b213645f488a71a8a2c6a080caf301ae2e6c5838ae702c22b6426c810083970da400c416182c20da4563416196162bcc32281ca81af047c06b8ad902c22c1c26a82c51291072e589819d823e33ea0b0cc1d02c22bfc0ce81f5039508161758aae83eb1124343863d10f6084a0e5c0d715b2058457f81cb163625c43e187a91622204c1db8b8d1625072e08f816115fe112406b830f078a3fbc32a866101f20b9c7c48aaf0f860a3ca26419d9616058457f844901ae047c0ce8abf0cc21f0c95381cb16360c3c1e28fef0caa03e41738f8912e62aba0e5c11f02c22bfc06b8ad92356182c5578f052815067608f8b0b01ae017402d81b511cd05860b08b1b01ae190456c84cf0d02047c16288a682c3035c56c84cf0d023514162931881af035c0ce8b1a81af058443d81cb15fe20b448f83731616))) (q (ReplayFast.packedGroup 6 0x3c4c17791a9005d08c611686c10456186c0338043008e0114135827d1f1a08c49aa8fe884fb00bc021804507c609f447788a1075621a213ec043008e1a0413e87ac87c7010c02288e9112a0eac42e427d8c6619c413e932310b109f63c286790ce218cc3eb9323111d09ae11686c10456186c0338043008e09ac454894d126e21bc8f687d705de1cf47c686710f5a242a135c22d0456019c38189d30d8219340218047008a4d541358fe8845f1f5c440422b84561b04116c95100860114466897b116229cc17589270cf21312115c133026e019c1718639000e0b643518231045634942188047008a405c85982ef0a0e2542115c22b093608ba115c231045608b4117c02f05dd08b6551932a8457011c0229017216a0bbc0178505154623cc267893282ff010c0238045045a0b8c0039281045608c40bf8fe908ba001c17186c7045d05fe00386390d8e1ffc99586c7000e0b8c94083e302fe09f45b3849487c71b1c28f8521093a0f8a115c6390d8e001c3ff8041008a08ac4b08ec725863b3c76a8b811d5211ec493422f89321252115c041008e113c1718007250208bc761822b03da3b72227c4b10c721b1c00387ff089e3434253444fa7024b3422783c4894f0b8c36384a6896318e436380070ffe12b426084b10f06284c29044b18d8e001c1718c79092912b690f9289233d117636381330a3d08b643c84b1095a1174116803f0086011c41988290fae11dc39e80bf0ce22d9c1e388350c3e12fc3b48846845b22c40218045045912c624c84ad08ba2172256c879019211dc458445d808601144188895045b06ec91e422588ba1b2c4ba918f0932089411682e1094e20c441280c908ee20a2253c007092b18e494087ff05de243426c88f8845b11744ba849510f2001c112918f09021b2c25382df0fde08b425644a7808601043f884a7106508b631c84d905de3c4c021804101921dfc11688110eea19d43ed44ad8086010440288eb094f45e43ed449588ba25d48c7849910ba20240628477112908968c78499121a21e48c78481092a010402280c908ee08943fc82e1094e001c26c82ef2501129e00388a905c21b2c4b3888e892b136c234870922d61dc424a80cb1cbd1256702886288d3136c0218041018e04ba22ec95108ba25d4234849510f2011c02184a7221627546c58930894f1e1433c87d7111a463c24d8894893f001c5ec4495a31e120402180470ed911a6234891a88ef1ce43eb446990d2463c23489050936237a234c4d31b36228222ec97508d2010c0228951103622c44b584d710f21f1c2e685cb08ba2102234c6c90c720b84789895111620bbc43c84d50fae23e439d85d50c1e398a22eca0311f1116e46388d500262322225c6590245111e32c811f1ede0982222cae9090e2bd221ccf5101d23eda20ec0111f01106e17d8bc086970d2c963440d9ce62aa2120ceb1048110269568248880b2b144d543ff85721c6c0ea4191a6960642068c02b269603421fec9cb151d0d8e723860706c50ee61dc8b0687eb15848be867705220a840dd8a4887e34bec9b143638536035a1a9cd6f067d0cae69b8d390d450bfe27f88be853f121c2458c5c853318e4342864d053109ce0dd81bf151d096e0df85951211088e26c81bf0b9e0a7a0cec0ef01ea3bea07dc0fb02822bb207dc1bf01f5062e1d98f648233472c67441138192480a049c48b06a501fe48083d8804b0b7c34d86a10d2a3e340c78025092e0062012c0250d361a8434a8f8d0c7a024c1e3861f0c5a113416f818f0d361a5473a807f02ca059c05482c88127009434d86a10d2a3e3416f818f022639d404986bf06e633fa049c69b0d421a547c6809282271a6c34a86a11f1a0b7c28d818e81270db435f40659ff2335c61d8261195e03cc5c340258d361a8434a8f8d05be1bf472081132352019434d86a10d2a3e3416f86fd031e024c28a8e7502ca059c34d86a10d2a3e3416f80250f8a13ac11f40258e8e08fc1078015004a03448b240a796e23a9a049c69b0d421a547c682df031e479416f869b0d421a547c680651c821bf4089818f24a20d8c0ab8093014e096a049c6a10d361a547c682df06c6029c0498ff8814f126428d409397922cc41ff8bde80cb1a6c35086951f1a0b7c37e8e41031e18f402480930f5604640b3819d04b634ec1b3836100ca0dcc721851b08c23ad4a098b61014e088c0c58eaa833b0b7c34d86a10d2a3e340c78e431a19044e6ab885b01323a4207dc1bb14ed03b69df82ff01da123464140ed891a03ec00c93bf06ce03b408f865b182503ee2f285c90cfe03b408f8bcf114d03b69df80ed04e6004c240811f154602fc07d811305fe12345ab918315d9044e4cc836d17f503ee2408273154602fc07680130d1a047c2c9848d01f6067488f912c81f7044c13984491b221a1c2408c8917ae33bc07d427384e60fc419584cf090203b4089868d091a23b46098593033a304432088d1183109ce1fa827287e309cc1f883f586ce2f0a1f8c32b099e20e4139836d0656133c618432b865603b473d819d091a31ca195c27305fe123463842ff86da2f0a139d3c3099e133460282730cb231141b48bd284e73124076811f04e6133473d8cfa84e7312c322819c82271234089827309a231d2139c273210a2672139c11304e60bfc19589f913f6133c1b98ace8657) (q (ReplayFast.packedGroup 6 0x32740cc8ca306da315427d87b51749066636081ff0986329c0cc8b6a83ff32ac2e4938f193a31543908afe83332bfc29c8ffb06ce0f7a0c6cb0118ee2db46cd8c568273362c09c41619aee315209cc685031a2bfc5b58019033239ec361813902c2328c7a28afe82c300340da84c90cee1f340b041399cf630841ef85d3001a2a1c0da836d05b2047c09c419996d62bfc64e819907be00340da84c90cee1f3438e8c748333308464e84d51c1a06d40068f45194506360e5820115fe2dac5d2817f0522047c1b38c55031a28249e287ec831b35dc0658f2482ff047c57f8a871ede328a09cc65d0f861cac26489b302722d1a0a2c07b00fa257a09dc18d0e6a375a09cc0cb1aee0a8423a8d58825f0324934412b8256086410e8e06825736fc10a8dc2821f4e2c06a4105823e3b5a07ecfdd0b4902d623f82a0812f2e1c08291d9030e0b8407e80bf0296051404b8d8b030e02948ec812f016a04ac9ff810e825f47640c380b5020a029467f412ba3b245746578c91083202d461d825919ad04160828260821f0f2c21a40b59d0a47640c382e10d9610a42528261021e052c05f80b4821f0fbc24f410598d6032405a8b8681fb098405ad2870e62197c394923722e63a148ec80fd016a32446c591d912ee0b9c17e82fb12aa27c407c8c3b235232bc8ae84b719ad02d68ec810f23b21b2c0c38105013a029431e876b033209fc19480070169043e31e881c81fb324463584a51b4210a426c8c3a814b1b2ca1640478b2a4b3a022c0bf0319010e5898adb134e2c04558887f146d0006000803f11621f0c95387d701ae0002020c0d50c7a2caa01fc11f01da1982000c225119a00fc0008840807f00fc0dd8878807f21e413d813b00820114110872322d6031415040018002011c052803f01fa204440a87f5101a010c88540fd844a233407e803f12ea25443dc81770c261d4444240438f0a19e43eb87f8807f02940008043007e043c40884cd1011043e26884db120900fe01f8975065e03f2021c97501fa193401f804309321da2021c043008e043c3829173246e04ac05288690fae2282087c001021e206a095c7ad097a110c481410f88d2243207ec0fd0002208c11288d5014a251c0218047008224c4221817e81fb04e44a8810f12ea04ec02180470082011409584d103fe08ac44d8a7301fa1cf421e8613025e02fc63c890c845704ac021804700821eb43c286750fb621e20ffc043008e110c020817f82e60e6209cc13b044a02940218047008204e44a388d502ee0e6422189308273010c023810f0f721c148b989d5025724f4052c13912f602940098b7312ea1b04326812b014a089444387b90d563e72095c0a500021fe2052c13b027225d409580a502fe255c5b380bf04f905fe0098b0708ee004c0628b06814b04ac021804102fe004c58380a518b905fe09c80430082245c0bf873d0c261f6c440417f827208ba095c1390256010c02287b90e0a48dc3eb82db05ce04e44ba929b110104ae2558001044a010c22d87fd10a61f5c39e86130255029605287d68277000440d413992d6089409c813b008601144268a7310a504ee09c87d7116104e602380450e76183c54285c512c621e4458895d12ea010c02285d7129e06d491e410f844a2332000c00112e9039e24b8fd0800308940bf8000804f032462e40018002010c022802712f623344588b9f0c92249a013c00112a225ec27289268003009c32686c103fe4d4c000929b23fa107c1838043008a25847f387ab05563a62000c6c10c9a009c20f81ff0276043c9a986c10c720104022929b02d63b2c1558ea910563c4c09c81350002039c75e410f83fe04ec177802f26a619343428639007e0104022929b1cae47f40b587631056043c76582a306b20d6c1ba8ca90be504ee9a986c10d0a18e409d86a307d247a20ffc027008e01140ff929b045604ec09b813302d626dc8e08fb31e9a039c80b422b808e010c0228fe9004e1b04326841e83ff1b043268041008e011420f8ed0804f011c0208045045608b40138ed1106e07fc94d91fd0e16501a0ffc1ff0456009c41b8041008e011476882311dd64fbc6724231808e009c020822b04d63bcc11682311de109ae1158041008e009c41b8f911dd607fc1168e531d5a3bc4135847b08de3bb43d18eee83ff08b41158027106e011c02080451da2023c046870b233d009e1168027011e02349a9841306120f8c2184027845a08ac31c8041008a0eac68089610862009c32689fd253607fc55b402792c2113c02080451f223b341e68e1709d6009a1e6c045008225847298ea91daa44d4767847b04d5009e8cf8027015a493464c83cc889f022c41544318456258402080451a0208b431c8e57086220ec0ff8e170ca20f4a218c0410456011476c8e571daa08b41188ecc875708b493c8e57075625a41f1c4ad1cae08b4115804300823adc75c82311d650eae116921e84631ab4135895709be251a116c22b05c600fc11689fd0bb208c41b091a906ea043c015840904ea27fc05f83ab116211dc58388530e5a218a1d5c8b904fb11dc4404231805e08b44b58183008e01142e1422d85c618e4118802f045a1b041778f1284d7230c49882eb113508c6115822d08921a1c31c8041008a193436091b71d8e0d6c1ec835905463b2a115c2e30c7208ac11686c10462) (ReplayFast.packedGroup 6 0x21c06e803f0f861cac08f81e9005e18c407e8217024e154a07ec0dd007e1f043e181e90e5608240da80fd0a4a26ec50b82551401082626489ba840f03b410441a9840e06a481c41e981a607a2039c6890cfe01cc5894277805e196431885530b921a2c13042178d06181c33f8aad059e0a720bfc087023e03740bf41e9807e1f0c395808701ba07a406b81bf11763a542c641e9823e05fe459827682032ddc2a940dd810e040401f87c3005e196406e8261024300fc3e1876f023e0fc47238605261e473a06ec02f173603744728b488203021c32c8401010e362c017812102fe1a24080417f807e1f0c318881e8243021c01f87c30e56047c0178183001a06d40f78362820300fc3e1811f0cb218c42a9826123763a4c09787ed169d021e6c586550d0a004c361812102020b8c16c8da502fa047c75a80ed010e05fc0a2821705ce0c1404884170a62104c0b888fd03d1085e361912283d307a47228b9c83d313348dd831e82ff3ad436180131fc217ac4af40878242021c080417d8026011a043c6850d860b6400982e315720dec9ee8067010d040601f80131b16040406b817f03d205f45d241e9807e13340be8b9c82ff29b42668a86820300fc3e18121002618c40808afd0aa607a45134101802605fc0808b6a82ff00fc3e1876f02022d745a78485233504060bf8013271e00fc3e1872b0c6213240da81011242154c3e1876f05b505fe6c5844a82431b0c6c581210d0a0a6c0bf82e512cd05fe01f87c3024205fc34680d7042e1e4c2e883eb14d905fe090803f00261f0c3188b550aa61a040bf429b81ae004c32c8c5902420a6c3e1803e8537055c0da86310e560a6c12c86070aa50486076812083df0b142648f468243362c009938f007e4a4c08f865905fa034c090836903dd0c062528522824319643188c59024213d217ec013271e00fc3e186590c620bf48dd8c590aa50bf618085d905fa0bdc11343018cb21b0c18084a50a350c062ec88db05fb22f42148b5285ef17ac3618fe10bb23ad40098b9300c249448da42efa20a441c2598ff681fb196400680fd1e59037606e848f26c50b6e99f919b26c50ad63e18b071b8e2dca0c0c18113e2294213ec157036a1cac318855300ba13245bc4277942a035c1048c6084d70a041804259944e13248274127824e26e42e68980824f0a4499e80ed024e26244c387b71319095632584a884631cac34184c9212d08be2d1889880e7047c039422d8d021c9a10cc6371b7907ee8be860d1159070e183929a83731a1499a4127931e082453540d381a60062088c415250d034e1b680d3022204042cf836901ae00fc3e1872b036a13240dc8493024d06e62648a3b163e2c74590829b0ba6181c0dc4127807e1f0c39581b5023e1e9c14d8ce90c024c340da829b0c0e132451f8b451666174c150940d1d5e31744d782e1030e17a45c086f481a7035c01f87c30e5604040da84c906d21dbc1b680ed01a6227444b94431121034e076859f000e14b41af81010386034c1b680430c762d8468a8d0b22920acc08f80070cb20b345ff8e7f094504461858e4b008503ce01f87c3023e18c42a98be916dd034e0e28377001901ce08885fb0c0e48ba038c63b01a50006000874280cb000425a4053800246e2021c0530182167c296863b0cae0d7c1b88997000e2f3403882d3281e316c0ee80b708be4f640218ff508fa4f540ea40438b3e01c41b882d30086071c000836d06be014c0608371132e195c31d852d0b3e01c41698d2f023e010c0038bed281e07745e6855118b602dc22f93d906d242ac603927100e61ad41ff81d505b2279476b806480e70db425181d51cfe4f52038c6570086001c1af805301820dc44cb8bcd0a5a18ec1d190ab01523dc2021c0530182167c296863b0cae3ec41b88f2d06be1a4c4cb8b6100860e8c855891103b6095423940438002014c0608fb10d260d7c31d852d06e2265c2cf8f2d06da086408f83690cae0b4ca0789111a5e06a49ec81fb07a6301c038804300e6298c54c89930a862a240798a4880e73b5c0dd8f3680a7167c039805306da0eb44178195024e24b42438912824f167c116837106be14b41698e510c76195c12c40538a5a167c116940f21c20b4c0938053076908b61d1859f00e6049c1b492c321d20e848778e510cae14b431d85811c6e06541168d1500921cdc47f422d8b3e049c2c08395101e0a1438f8d8b0be9049e039859f0cae2fb401d839306d24b0c1d1852d0b3e394431d819506e225bc5b090ab122101ce117822d0a5a167c169940f21c203b487980538b3e0eb4877805321d2104c43b405387f2167c2aa812706861d5c90884af2442014c13b8627056a012c85890db00e63fca029c36d0b3e3944296863b0cae2f341188911186a01242558ee907822a2c0298cea84633944118425996c22444118c0b727b20c8a116c59f045908be2cf8bed045b03b41d190f2845703242c642258cae503c8208584844748a40ef422199f23c0210ec1bf0b9e088c305860d0a8249ec17b421982ea1a644a74215a8764ddc10740b38166395a100d3f516d507fe3718ba4833313245b541399962011e09c8caf003206640238c55127e0cba023caff03320c9465193a7194e06fc06481ff05421a3439785e3008d07fe0cc8aff064a328c0df85ff18e90666360864d15fe))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc03280e32606012465380d31945019627b8d8b07660134657811f1b1632c43f389d704be019410884f7007e1f2c33987c3254e190457f8b6b141231d42dc829123064f3c17884890876249408e888905b9038e27b8d8b0765019627b804d195e00fc3e1872b1b16038c03281570b1e06d412c80f281c701346578d8b1962038c07f8a811d0e290207fc4f7009a32bc01f87cb0ce61f0c9538d8b1962047c1448a0f16ca281463880f30522460c9e784892466047410d82dc81c728b42238afa80cb2bfc1b9804d195e05845044059825e1e32026c05900ca035457f82cb1bee01340c540659436006202cc8570031013606280c913d5012633e8cab0b720cda005c5b500c9000e0058049000618ec31c863d03e6079c70085ad023234b407a83b11bf1000e001863b0016012431c8de903d638e42d683b11c62000c31d863d01ea04646994049809207b40f38dba8093000c6e181e31bd1002e001863b0c72002c2d281291aaa38e407f80030c761a7c34e81a10091008613982608017043c010800b00b218ec0e4804d0ae203fa026c0190c76072430a86110b0a0ec40f6804d1bb9008602c810f0aea0082005c059001607b40718dd080170164087800b0ae2008607180fe801701642aa802100061a7c34e80e30492219400581ed1bb1002e00581ed1bc5002e12981ed1baa372400582a9055e37340ae8d5280b3043c2aa8021000638e471685750ae2389471e80591a06387415482af1c42357412f815d0016041202cc0031c72038c6e180190c761a7c34b86390c7a1a74028824902460624000805b04160f5c5a983b11c62016410f812b17d209a4017818106a5016602c86e5091a041a087c0e3000607cc087410590ca38a2071c03702290086082802101c6000c087c1f11b8504160f980e38042006407183af1bc1038e00c8003075e038a07fc1ed1bc1038e0f68e38809b18e431e917480931bc40e44021806e000c31d869f0c7a1a740e4878f0f220e0c1f68408800700640018011009a00840248d831ac501b67068b7280071a7c34b863d0d3a038c00180d500da0cb420a832a80db02641ab400381c6000c0368639059a0ec4724869f0d2e1a7407780f51ac2346c195406d8c7218f4196806c81c7043c07f80e31b2a063416740e38006043c31c863d01c604140a0817f037e1112082c003021e18e431d80e30312041409d817f8c7618e431e8c851866318c58684d91b362dea0a0c6970c7218f42408dfd0801038e31c80ff01c60b3402d863d0d2e05fc733810503c205040db897883c318ec34b863d15da2b8c0dbccdf00d62c1a0bfc63d0002164431d81bf188a0414534820b0192460c1034105876232646d6810501d635b207fc69f0c7a40a466a40e381fe038a087c63d01aa18e408784a3080236b40788d42821f000c34b806a820b1a7c31e8b810f2d03fe6cf869f0d2e18f434e817f01e205a419580ab021d038e6cf869f0d2e1a740bf80f1068e0caa001c639000644e408280fe80db061c52288708007000c07f811f1b6a06dc34f86970d3a0d1c078806c800718f407f869f0d2e1a742758003023e038c06a841500d9038e08f8db50d3e18f4071938b02d206da071c11f1b6a038c0dbc0eb1ae5041608f8e4e8007023404586110c32000a07fc6110c320414045808d09d603fc001c32d0642000c161418d9b2a1a7c31e80f104a234a40b480e3021d03fe08281b709d61a7c34b80ff067205b40bf40ff8c7618e409484eb0c320c6c07f8fa503e2095207fc6390c7618f46358be101921a7c30b816901c64e2c1e28b8701aa0a1c4fa8d1d01fe06320dbc6390d3e1a5c31e869d1b6a03ac6b9816901c64e2c06a8ed700d9041631c82770c7604140c481e901220a2c0f08d8b041204a40db42098d2e18e431e839525ee103c3bd8e3283c318e431d86110c321a7c34b863d0d3a0cb41908e4f17c231ac064832b1a360b0a082c63904ee18ec34f86970c7a1a740f081e9051604141968e4f1b922f8463591cb041104160f081e90c721a5c31e81050902147c20041e98c72098c13f82cd03d1041631c82770c761a7c31e8091050232fc8e58ce919aa03940828ed7042d0a0631d86970c7218f46f08ddd0252128c1ca877b25ed07860f082778c7218ec34b863d00f201f404c809d1f4e0a6c1408277053a06246ca82cf84a203c41a38d28853b047c34f86970d3a36d473b80f101d601b40d18d728537026403c8639059a367c078817f068e217a143c6391439078631d86150c2218e48f582f3050e078402b812884ef18ec6b88ac50391095631d82511a9e36540748f191a45094631d863d01e203ac68b81191aa505fe0bf8d60842f03ac691420999d2032419542078c76290c0dd8aaa820b18e431e8d73020a345a0f4c6110c322bc20f0c63b0c7210920dbc6390bde2cb4740417f81d6367a09dc639024f06fc13040fd998e177c66540dd85d61b5a063c0c70f61030e05f813a814f0a442cc4087814e11e2039cf8502e20bac3584001810e03740008539007e1f0c01782770cfe01cc0df8b128003047c0bf80fd0002081c06b40018cb2098401f87cd0cf6021c6c58b9d01fa31740bb8311062609443e485e70f861cac3e0811f03d2030c6338c650a56190c5a784c905d2256c0db81e10aca159c2f08345000103f606e80d713e6) (ReplayFast.packedGroup 6 0xb8c01f87c3254e1cac08f810d161601cc009c10d16f10006000806102ae01446c586850cb2048c09682e300fa1b0c1638013008e1a1436181af007e4a4c3e0810d0c6201e445a8b93167630bc5698c0f185a030a03ec10d196d01860ab8051021a32dc00081570cb2362c091812d007e1f0c32a86850d86004c75a810106ce17648cb85ad00c2023c0cb85f107b10186009806105ee3ad43618091086609c42ee807d11b638ea03ec23b0a31018603e8061085a38ea080c10d0c6246ec421810082af00040cc8157036a06040de8013037106f6000819902ae06d402882b5007d06e60238681000200fc3e1872b0caa1a1431881ef01ae1324389855282af0dcc0ab419980a2000416881b5000200fc3e1872b0caa362c342865907721b0c06982d9059a093408ac0370371014601f87c30e560004076805106e600340da81ef022a000401f92930caa18c41168457008d045601f87c30e5607bc27b811f0c6208c44da836280a304546c5810d176201440cc80ed007e1f0c08f810d0c622c2c5bc81010fda46ea0ccc03f0f864a9c395810d09aa2c2c618804516f101460868a15021a0004076803f0f9a19ec3e586730f861aac32a811f0c62135c06b8199037a50740bb869b0626320c13a864509be2ddc0808b791b96011c0da827d06ce176402882488333362c0c4c10d176104566c58659024600fc9498655000218c40c0800d265a277c08a418186e60002086c10d0b9e093a086c11f021a00fc3e187991b0e30e20a2c181160d01e603c814483031c64566410d803204341b3818101ae00fc3e192a70e56011408f81890c8233ec0cc858d01922d320ccc1bf01ad062606b803f0f864a9c395810d030201141b38001023e2d440648ec119f62e120c0c367082a035c01f87c3037e1632096cd7122a104561168046821b111c01f87c30e56272c52384c901ad04261cf804681c346a402340c38c8a0cea02dcd272201006e070801b00b63aec6db91d9085e109c20d405b800e3a1400d827f030e0b840c08239028e030c02380f9046e215c07f8481092e016c6358cd71e9630ea061cdb7021a0c5200dc0c300360b2c17080c3030e1b2c0848353000e05742d684588213030c11c80028037006c00382390301030e07f8db70d96206406186cb030e0b840cc8f99028e4684a088db71c7e4ffc1e58405158a3aec15682fb04520952061c0ff06f502ce70681b5018501463468051025a092a04ec5d90301008e0088c3d09b2324c6cd8b888023008c0084099831a4f72008d1330022099c0a64011a53600448c786d105520aac04c864d050a11c44948768813344cc00886ec810744845d38ccc8023395c0118083081e004436391fd171e35c415e85f28107008c00880372266153c3c78019010634341c140838022008c899854f022900460088023893a0062008c1890022027404c8958802306241328011231e0a2a008c189002219343638083011a0f6405981090a420c641718e408023127424c8265042a0044011837d043e0a2a10ac2650c9a024413584ea8213395c3268e130d0a1b1c09c849d042a042412e9434842b395c3268e130d8e023438d877a8313004c326868510ea062411f876923fa126410a418985b621d432686850d8e0b7417285d900c2236c1f381890a410b9616d849d093200c41bd8c4f0bae0adc2978a070cde39c216ec49d09321a1436382d913fa0dea16dc875171d0b3e0a092c68567011c34381ae808b132494381b500890a9e9d38c8a8007000c3a741b9800606e210ac00304290a7600187168537000c806424180060902144c00316c50a1e001845e8503000c52f4277800616c2114c003045109ce00191f484d3000c8db425f8006418212cc003204509560018ed284a3000c654422780060aca007c003001d087e00186cc8437000ca1d4217800623ea108c003054d08260018706840f000c2bd40a9800602a2100c00316c107fe001901c83d3000c19a41e180062b020dbc00314ad06be00187fe8357000c71b419b80061d220ccc0030e95063600193d88317000c6be4189800646ca0c0c0031c5505fe00181aa82c3000c0d7415d80061bfa0a0c00306a104ee001914c8273000c351412b800618ba08ec6331cdd04569d38226821f40147ed84b31ffd041e1529190820b43c407b902481ff000c365819a818b19441ce4047803203fc062849d231e011c5d240ff98ea011c5d280c5143600bc62a8b6b1b362bfa079c36506f1011e0238afe81c71d3407b8312808f011c64e8179027231d41818b6a808f006409c804705d62daa023c0470272031432888990b224e9c6558ca7037e0c5a024c2eb0679011e0238a87018a328c0718049000e1f52071cca3193a04e400c836d18aa1b3c63a4047808e32c4108830b03fe06ec64d8b6a818b0314651804901c632bc01f87c30e56060c00681b503322bfa071ca87195e00fc3e1872b04022bfa062c0e30189039e1b780e681c706fc57f40c595fe32bc01f87c30e560662061c0c313b101962d1804d8ca22262024ca0915fe031409c8049174a05cc0fb8b6a80932bfc024804d195e00fc3e1872b04022a1a024c0e300ca01240268caf1b1632c408f8b6508822812071c04d195e362c6588641023e33ec6554065809a035c657404981c232740268caf007e1f0488a8d8b1962)) (q (ReplayFast.packedGroup 6 0x30c014821f004200041b38d99013a194c362841f039216b4829828b1d4603f200dc0290036004c18080dd00d202740cb818b0496098482b8001037e4ba200dc0dd00d209240228261003604842748096808b01e401480a5024e065c130804506e60082022c0dd030e1b2c03482a10e5248dc07e8291008a06ca052c2610492037409084e90149049e0de84cf0ba61a0406e8069057a098206ec0dd024e098406e80ff04e203f415a8e0c8253004c100804b01c103fe1638028813b027406ec0510051036e0098108813b04a404e80c3043e008413082ad0002149c061821f04d6036a04ec1210cfa02740948261000200a40c08333058e06f206dc53d0f4219dc26480fc81a7004c06d404583ea0b5a014c26101fa034c01481b90d060bcc6b2402981fa1a0c014802f01ba034c31a82f30ac219dc33c80ff008a098207fc02901fe000407e802f05e6098413f8e0c81ff0bcc069863501ba03f4014802f03061a0c13085610cee0612014c0dd01fe00a413080d30baa03f41398d9b049103fe06e802901a603f407f82f704ca092207fc00104c21b2c03480ff05c2061c03c827f01fa065c0fc81b323ce06b206ec0d3037a1364179826100fa03f2014c261005209f406982f705e6250a059c2eb0cfa158406e86770cf21af2014c2f301a608a40148121018605f413080fd016600a4090826101a605f41798e0d04c206ec03c402984c208a435280d305e603f401482fd037a136403e42fd81fa1c3c828807882fb00bc266817c85e7092407e80d30d1a09966cd8260830b4fd403c40db81b601ca061c18509ee03f434180c304c20ad431b84f50ee2099406982490802241a132c265030a13dc13080fd056a030c34180130c6e1f4c91b80e1021203e48f4895508260b9c93f4265830a13dc13080fd056a030c34186370fa645cc0de831f077a065a0c2c249037a06040be84cf04c218dc07e86830186453c0c2807904c24fd407e4185830205f422186c301fa09841488637037a1a0c342826505b2065c00083bd0a520614943872f0e52183c27093090c7e4da20c2c1810d8609940cb868505b2000429480c302fa110c07e82610522092c34180bf030a2e4c15681290c9610aa132c18102fa06f426780fd04c2030c132927c830b061446742df8bae0c1c68a8a0c85a33e840748f3685971bc40d08f82822f168400c40db815a045c8e180da84ab172c5da424d84aa093212ec67b15ad096e0c789c30b5d08e60cf8a4f145e05e492282f28287209c42a884f0286220a027c04f061507062e8863303820b449e5823683d315c4738409d84b61694094823905be02740f4825d0bde3a0a11cc129055a0004034826b0471096e0008271055a01a412d82608473149c03c8ddb04c102960348097837203f42be8248812b149c17e838880d301a4052841480d3001c05f86cb030e0b84a0880690596025a034c33f0272025411c8068814b00640528a5b030e099217acb111976285c17a8b7e863f06048858248863718cc1c24127824e000218cc49b00310c0e0bc830316fd0c5e00983c6810f296c04343158956114a189c4ab233d011e1df804686170e1c023430788a2011a180c687008d005600a834085ff05c417f40578116015a00fc04f003d0a66360829884e7115413942fb8d02157a040c4cb0a1d015e0408056850f0a5c143427385ee00bc26682e104e50af631b82bc84e709cc02342f785f60b1c17b42fd8d1a376a17dc1bd09ba06e217bc0d309b606e2179c1bb14850bc606a818f1386268c79541138d0208645ce811326cd0ba651892ed157504765ce811d14510b965838b73145e383216ec13b248d0b6e58388f516e507a62ec81e885a307bc0e08214859b165418b42c786ce0062000c0011991025e0008096857b00041fa4029800200a215ac0011329084e0008212855b0004668428b80022c5213fc001275509f6000921c84e30004505426b80023f02133c0010da50996000841084bb000459642558002200a127c0012361093600088fe849700044bb42498002324211dc00116bd08de0008af484630004594422980022eda10ac00114c507be0008ada8397000460b41bd800230ea0dcc001143906660008ab0832f000466b41898002166a0c0c0011981055e0008bba8243000466d411f800230fa088c001171504360008c94820300045a040fd80022e1a076c001138d035e0008a7a81a7000463540c38002506a03ec0c924f901e60008a9c80e70f1402340619bea011a01fc0fd1989004e224804680072a5413d8bb280030184001803f0f86000406b800d8e5604445a740038006035c01792fa8003035c0098001000600bc0768121209a00fc3e1872b005e18c40c1800d036a07bc2a94003802601e41b48659023e004c06980790b561754076807306e6000c180407380f2004c1b9800100e603b432c8c6d143e234c13040798cb2098401f87c30e56004c00681b500e600042648b8880e70064009836d00e600340da811f01da035c9e78f47235e4bc2039c1cb00250186009805186da0062009c061021a2de4009810d023e1df43e1872b0cb22854a1882608027004c0288061023e043406b8b790efa1f0c953872b279e01141f2401380c2047c3be87c30e5604340098b0b27ea2a3a030c001021a332a028c659024600040868ccb0312) (q (ReplayFast.packedGroup 6 0x400c80090b460a147a9819f0392272c79c4009822200247bc8285043d00267bc821f0222000400c80570d8200247f093a70c9e08a47bc80c100fe05bc794808905c6052a044c11116b5015e000801900124e9c02b8f791a8202ac0f982151ea63ca47bb8cc309fe3dd4336808904230b8c0d7814b0272018c146404d809a0002004c22900ae3de46a080ab001208dc7bd821304223db42ab8cd2842308440e9421380023de47bb821300323c1c2378f75093a085420640098002084c055929b04620a8c14c8008846f08a47bc9137043d08c600082ab253508a60888f7915de087a044c111031e24ec79440578002044400c80ab00ae2dc444c405783de02240498213005e3ddc27282291ea6015c07e8cb6845307cc7bc421f83e63d4a109c1111ef200640f98f5300ae084c27b82151e5205e45d04215822207cc5658f528427320c2ca8c7f054e00020fcc1f907a2324a0fcc4e909be330a0f7c0010032126c1e3844d1eea03bc07a92971e0d07460f38f5280af0064088800103a214b43278f7901823504055828515de345402b924d044e10320e8c1111ef20a142eb8cf303d63d02044c1d1011231740f785c918cd07460e8808918ba07be0008c6100ca00620e8c08918ba024c00c8001274e31947fd8b4e824300344f940898222048427b802f173a02241758b4e8243122c6254093824207e40f781110242024c0fc81d1173a43f41758aa683a304445ce817909ee00bc240893903a21e520fcc1110242124427b802f03f22e84272850b0f1a1dbc39941f9892224e43c6876f0e662bca049c2e7024213dc0178093022213dc0178ba115be124404441f5892207be2458ade83a319eca008aa6839704445d041c18a9e097c89581c8837b078c0f8909a81eb03dc07a8f2882432c1c0008019093a04820dcc1bf163506ce01f81bf189905ee088817a8157006400081110366408407b80f11eba43ac7b0849b015633a41a3906509d607b485e41b3800204440d981651702346c7b080f521d612740c7800102223d8407a90eb093a0ec442480c483673f0c07790eb076200040888fc301de43ac24e8acb217a07cc87741b194fa00020d6c2d906f5066608880010c9e08f416e84630072052a0cbc1b1047d061e18c8000830b0a940a041818002044409b837f0026006c09b818505c6033c0c080010ca200b634c801306020b740164185a4ea1c9209bc00100260b8c00d81370d32198c0c287250a9e00b669f802c830b004c1718301019e0b7401681610303246406d402d848e00b403941378002004c18080cf00360b640d781811fa201cc09b865102222e04009801b060207840b0817f047e26fc41d82c883034c5406d417d8222330c0bc8bb882ef04440e4820b080e0a146e24157822207241058407050a417a0a9c111157d05160888ab5028a2a92090cd05000100360008111173a003462e801102422b9a006c111173a05dc006874d0f1a0c441738111000213dc0c780d5173a05dc3288c4b082a034c14f8b391e5631b433683d8801b0034573412783ee2d3a091c11106a9048620a8c6d1d3a2d3a069c111082a034a08fce0d169d04460008019231e0ec47fa410f8c8e192464540ff89ca32ea03ac1c900ea03fc7c3410d800e06ba013c027160d03fe10584e3145d028e0518c7e81fb06fc2ff40d3831e2d6c59e40a78002164423e80a701a603fc086802f03e2043c07e8c4a821f12449c4410d8002164423e8ae716362bcc46e877881ff00042c8819501a600bc053847d0942010c07380010b2211f407f8af3157e2c6c080c30f155d03fe0008591032a120423e81bf01fa4e2462540fd81fa2e746cd8b2681fb17fc63680ed861e2d3a073cc6119062ec458586cf199503761878b7881af000423e8cd317660c0c64540a7814e034c01740a7814e3174069c0010b22194418c839a814f31fc58380a59b362dca04eccbd19860b3465b40978002193c2ce912880f3016c66140698002463c57c8001231e063c5ad8001231e0f2402dc48b09be40d2027c6811d16017479981bf021e0bfc02d907509663f8a025c4df09c62bda022c1bf16f100a671380008043054c000c02900a2000200dc04b009d000607f804500f2008404b8001099e0854080809d03dd000603c8021014a006c04b824f008a19f403480010c664ad47eb82130d6e0662052c097049e0084022807901fe01a400081cb014a035c11d8237099e0704706409784c2029c1278021012e00043198069014e093c03c867d008a0bdc3e991730042029406e84e9096e065a053c2e304c2008403c80ff000218cc0cb852901a6133c0e580dd0202192422184e9014d034e127804500f2000431980b301f9008607f8271004200a400c80ff01a60bdc12680ed021a039c15a410d8052004c180818a81db0ab407e80011ff60982069c0fd01da06040228079000218cc06982e301660982069c0290032004c1ae880b01fe034a076c0fd008a01e400086330cfa1f4c88a87190491037602280ff00d2047c17581008187173c5fa40a5821a0bac11d409780d2099c17b80010c6602940dc809702224ad411d40a580d20004319801b174203b40ab81d10461027614882eb1189025e2b0867909ea45ac1cb86d680f30484034c0ff0185011600d82288043048c00dc0290036030c1b981970036) (ReplayFast.packedGroup 6 0x56c2b18e6a829b322c1c784831c31041661c8c3d0bbe30da029c5dd07ee0edc00c815704fa430412981e700aa35540829159215e09bc66c814b05da0bac13d80532436080a082d0f9218209f46aa814d1a7a456419b906911ba06ec54b400b832a002c83686e721ce2e8c04d8104801709f400c8157032a002c2f790f8835706ac9ab400b803a00640ab800b032a430415c834100aa09bc0a68279000509be13790d88683158c645848b19750ae600c815704fa09e40a08cd305d62dfa13cc019015609e481285570ac6015415c830da1ee03ac0e4819f139641a215cc01902ae0cf40a6427982ae09f400e8509160e330c63f8077197618dc087846b061a15742cc829116e50656005801d08da065485d82790156102c21b901909fe31fa0cac01902ae002c00e846d19160c940ca80ab04f313f463f419582ae09f48368a67029a01542b1815a829b355469e81ff1f060302005c019001602ac0ab90df003a053427f8333203d055e07b8194829b41b413e8a6704da438a005c01d001613f486f400ba17209f46618c7f00ee09e486f83fb09de002c21040ff88da0c9200ec01d0002065200ed0f104fa007464580ff19a5007600e827d0bdd007687a814d21ba00740ab90d70bbe0ae47e2847b191d055e1a090f302f6055c34c834282af09f40ab834383fe03020bdc0eb0031055e34d8d5502ae05ec6a882ca829b0d040a690f28683164416bc1ff01b102ee16b82be817302ec05c812a826307bc0988e6c867f009c5b98b071e6a3172152cae105c90a3e154824e840f0b3c1a5862b054a50f20a1c17900b5045e22c82a5040d010611980b1022200d42a6854506e60d9409c812b00820b8c1478997054603bc0fe8d69049e45f40a140998e2a151404c41118a9e0782002c0050031029e08880a681cf044407340d78222035a000c1170001050e0888142823b044408e42e982220ba211cc11104710bc608882f084b7044412d41138222044a12ac11104a90046008800080cb0194000412d822204b2001c1110005008e0118000818b0314000422f845e0002043c0870001070e0e1800080df0444037433d822242b2068c11101a10cee08889fe832304440c843398702000201ec11100790cde088840685f3044417c41938326000215bc2b7000100e6000811100710cd60888b70833f04440cf433382224e12197c11115650cb60888aca82df04440b7432b82222bba194c9fd00010c960888af8864704444b643219422000218fcb3700010c6608884ea861704444554309822243920bac17500010c0e08889b685ff044448742fd822235d217bc1111fe10bce08890d485c304444a242d98222270a16bc11127a90b364958000857b412400042bb8faa000215ac1110fc10ab67ec8000854f343400042998222293a146c1110b650a2e088892e850b253c000427f822239f213ec6d1000109ce44c800084e34f6c000426b98460002133d353000109969c3800084c304449a5425f82224d1212bce570001093e94d8000849b11f4000424ba2660002124c1111cb508f608886f28477130c0004195832a000211bc49d000108ce1ea8000845319ac00042238d82000210fc6c70001085633480008427199400041ff8ca200020f7c64f000107ae24d800083a304445cc41c182222e720dec111172d06e608889c4834f044418441a582222ec20c7c111031d05fe0888aba829704445da414182222eca098c59d000103de2d0800081df044414240eb8b46000206fc66f000103661cd800081830e44000407f8222294a03bc1111759015e0888bb8806719b4000400982222c9a002c009000e001402b803300ee01fc06086bf06da0352060c111046a02ac1718b71018202c40f040c186da00040888b2525022b2c66a407f837a410c0f5907280ef044414280338066015c840800503d6433202bc001000a00cc00380090156015c32882af055222647dd807f218e03ac336849b2036035409e8131123a046c09c8edf1fd61f14853807720ba3c642eb91e280af00040888005000e00240558651054a03040588141179a081c1da8e4d0cda0e340d78284800b00040198009015619bc2d0800500ae0abc03f8007018302c40ff407fa19603bc7dd4057800202ac337807e800b00cc00481e3000204442d180d9025a02ac33780050232030482e8acb00ad0366088828503924172002c0010156168c334866f000e0012049cf8d14c10016049878f0a8e0012060c001093a019408c8093a0de015c0778d1b1f45015e83780f7200100ce0f380090066015c000836d01563c643cd81a70f1e35c400381f3213619a40024057806607b482180010156126c02b407fa13203dc077900f1a363eaa038c17f044500ce0008033015607cc0f69073208619bc02bd06f055e03bc7d14033801200040558275000e07cc019909b0cd219ac87685a303c206940e080d8806700040d08f1923c6152c1af80330c9e01c40c682e304ae2442019c001034200cc11186510319002600080190012168c03f924700fe06847a081d10222000403f80570466002459280df1a8203d49408aca80ff000479c80ab00fe024c0f182bb1e81024e7a98093037204440008019001216844978f7b0b4600fa049c0010222006400485a10b4607bc3528093125e06fc01f8f7a80ff07b479c40578222)))) (q (q (ReplayFast.packedGroup 6 0x6c1b683730a8a03cc12c405f81de2cd2021c28f0015007e00580df003e010c05080ef06560adc19040438016037c00f80af00be01d404e9283016240f402187f301de1162057c00b00220cb4050409d8016037c00f809d049d01d6008818f01aa01d2054c231001501d620a80751e5e07c478d40a785c6097a050c28f08b1017e005801f01be0044111868508c2119c021805e813b002c00882230d0a0aa402fc45901de0cb4108809c803f002c34281ff003e118416e83db006f0a8c127401f8016029c01b80df0022088c34284a1075a0e8c00f83690bb20734169815d00bd007e005801109420e8c05480a701be0d3c0c9801f05be0cfc050802f036a088c0ff81131f5e2e543d98f468153002c01b82230d0a07fc09d8043039a04c42a5812b054616fa050c011005e2b9c162843d09020282053c1b500221a140ff811503921e9c6c7843d0c5a118405880a90386093c25080e505ce0da400580df01de0b54008802f0902088c0ff8821004e05c405380c9038246fc10c86070db5029e5138ae701432ab46ad409d81121fea03ac0110111010e005868505520a2493f402180160cd413d8043151a01d40104043861e0c92010c27b033e22ec394911500422a3438c832480430a4417580550db605c40218020812f09ec5234091811e05cc008800d09b602441f581bf0e9a17fc13f8310812305cc00884db16362abca00874d273a2bca047c0111616332c74e8b7880eb08bc00c400f816a072a005c00f049a00641d8800a80bf0fcc1338320801f003c0058043846e0062007c00b003207ac0698019001e01d402f81ff001603dc0218b8105860e8c1dd404380be03dc062869b001607ac03a808f008605941814043801601d40f5805f01ee0314047832d02e2003c0ff869b051a1a64021878b005e120415f8349058601cc1dd86810726265c1b5862723760b2c17280a719ce430c87d90db0d5a0cda047c69b03fe4e2c04782970585003e02f800f0d360b8c062817501de07240f4400f80ea07fc04e82711db6054415f8091000e017c94b800f0632028404b82dd1ce1028600581eb01ee023c062409d8122017c003807503fe002c0ed857900320a1c02181eb20964f749c59297039a0cb416881ed08710246005809102c605a4085801903d64f740ea409180be001c03a81ff012215a42b881aa812301d4003805f013a076c048409d83fe0afc0a8800e8123031402f800700ea07fc00581dd0af20064143804303d603949ee83130692024448a8108812301d41a4800703fe00dc018803d067606dc3e882d10506288410582eb053101d602f801901ee031434d8075060603140d3823d03ba161c977407580be006407b80c50d36002c0f5804303fe022c0b3816d02d636049c5814726ba0a5c8e5806102de23647c18074811f1a6c3cb8f6880bf006400581eb0762031434d805f03460b84069405f801600641d880c50d3607ac02f80b10692034c6c0830a80bf00640058007076203140f5809d00be0cf40478295052e4164069869b27160c4c77080a10211023e0ff821680bf002c00c83b1018a1a6c00381eb011e14e40ff80af016e369402f834d01760dac04840bb818a001c0ff838300623b8413b80ba816f006400581eb01a502464cb821680bf02bc04e800b00320ec4062869b04be017c12481d480bf002c00c81eb0762031434d8da50d320eb404785390122042402f814f062502be0058019000e07fc0f593dd015e085a04ec01900160ec4045800703fe0c6413b880e811f006405b809d011e002c0f580eb005e035c826800b03d6030458d8c6d19b24bac2e590a0818303040e0814b0bbe1de2060c4e50016120418781790a1a1e343b78b4f1b522aba05bc09d00322c1c00581eb005e029462e409d98fe324c64581cb02f20274055c5df191d027608781cb05262d72047ccb70032002c0f580e680a7173c073401d8716072200acda90bfe1dd40f6825c801706c400c80150016007416b80eb07520724029805520c611b4834405592fe0ff200ac0150031014e00581c901de03ec1929054802b07fc06c83a5001607fc06c80eb0b2206c407780ab002a0c3486040158016072400e80ef09fa28bc83180ff20a9002e005827d00de07fc060800b0656023c06c801901d61a6c348869902f63b6c10d8240801700640ff80d9075e027400581ff01b20064075815701821a6c348869902f609f437b89351db60902005c09d028207fc06c801901d6055c06086990d360bf434881e3002a002c009801902ae06c400e817b00aa09f40ad81950299002e0bd81ff01821a64348869b05fa00640ab80d901d602740a080ab03c6005468880b700aa06c413e831506ce002c0ad8195074e014a00ac1ff050209040b080150055078e1238018828300640ab817b048a074a04ec01902ae090c0d8827d03fe030400c8157051602ac06c80eb0d321a6c17e801d02f601540a08f7309fa08340f1878f006e265c16082e7013905060ff80d9003203ac0ab8cc504ea00640ab81ff01b216440d8801d1622050465d83310eb5091e0bd8245901e39c4075878e82f709140bd8319065639720bdc24703fe030434d869901b205ec165424783fe091c06c424583fe030406c86990d360914123c0011aa90916123824500023542101d1810ea6149c588419580aa) (q (ReplayFast.packedGroup 6 0x95c0b883270eba12cc03e8c93098e330a03ec4e907a101b600d83c70c3e087c53f827280c7043c357404786ba00040e983a5059a092200dc35d0002006c0e99131054e0922005c2070015010e157800a808308a400540358426002a019c0df001500ae019800a8037002c00c836706ba0db400d802b04520ebc8f2832c805700ac726401b80320d9c1ae836d003639341b3802b83fe09cc199401b80160d9c1ae800706da119401a8d1b00020854114829b00e2006c14e813f059204e445b812d0bb5006e00581e10b6e000414e813f054604e409585db032e14da000c0010016006c020833d008609240c7804702e2005c015891d026a0bdc031807d055e02042018629017a2eac00c925b00a612040f5836b005e01b498080728103010419e8017049217d203ec1ef1eb1018e020801b04921e8a015c00b003600cc0158007027100ae00581ef0d2600ac0c285330036010412481ef0f46162a015c02b0016010c02381c900820cf469884588057002c0ed82af0b8e006c020818f04c20cf40218d31008e12040b88063005601f43c5802f0392005c02982a500ea339c0308abd09c60cdc10580e91f3d01f60c3801a80c7010c023806306ea176a031c0430036010402380630941008600b9333012e0cdc01089cc80eb0704091933280a7005c029406386d6176a029c67d02ed010e005801b0082063c1718249067a011c01980530322001c09c8017065a17d40cc803b041e08fc09e82f900c60b845ea804280a7002c00d8041031e00cc08680410036011c240817100a601b600b801f038231743c5802f00ea039c033cb4f037e4d32029c01b0082011c240878b005e05c4033806d0cfa01d40298b731e6601f2029c01701ce014c8cc81bf0c121bba03acb0700ba26f4579406d802e2c6c064821d1995019e00b806718562b7460c801503a1019e8dd867d0fa644540a280c903f5011e00d80170082092429680438f460892020c1ef007b09cc00c403983e6433a014c06d160d006e00d81ef0466087c34d8699065a0bf40c7833d005200e401e82f30306019c45281190292058c211403d807207bc119821f031e00a400d869b02e20ccc1da839300822a6c436903d00c600f2020c00b03de08cc10f83b50726046c34d869905fa1a442aa853924ea0a1429681c51222080404f80b9044e0c1c0c680a7029217f46c091d704960cfc568804305de2c5c0c4827f0f4a040c2634039801600a40f78233043e09240c7832d00361a4434c832f114a00e414281c50df2041c0cd4039805207bc119821f065e006c196818f114a0dea014c1ef0466087c124818f065a006c014832f114a07bc119869b0d320bf467786910496010401c83c6808307bc3168209044900a600d81ef04661a6c34c82fd043e063c6778249067a1a4412589bf02560dbc46b85f50075006e0f78233043e1a6c348801b0322063c677801906ce26fc01480b1025500c626584cf1855006e00c81ef0466087c0c78249067a00bc34d869902e200c416983b500821064199809b07da0f843c58d570292011c15280bf24b6020400d83c3189500c60f78233043e063c34d86910062062c9ae803b05c207640b3823c80870a7c2488c4a8063002c0f7823301de1a4434c80410392045c1c9800b016207bc119869b043e0b840778ac905522b4434c804103920a34017824b00aa010c1b5803114c206a4152827f1282039c24584f914d9010e3c581ef0466087c017869b049600ac152827f060e496c24582fa80830dc40e382848073002c0ff82590df2041a014c3c726de04cc01c401f98da005e00f8223002e0ce400c40178052005c021801f04960044020833d04920cb418f87ab00ea0f1c2268e1101ca0b8c37682b080eb0104008832d0086007c03a8b07010a07d4008802f049616447d68dfb036a2b1c132805d04062c2a042c029008200441968043003e092c1118685035e02143768fac810b01040b8807500222c1c00f8ac3092229b41328ae303823374572407580520104008832d00ea0ca400f808501920044017801904ca31840df8fdf023d0216014804100220cb403a8329005e005c021801f049616441e781b500320994042809918c23f7c0ac8c64813300442488b731e663832042cf5503ce3d0a03ac0170086007c125807501921bb41e740758016005c021801f0462048c1ee4041802e007c05488a2806f03d481840298016093c155801f0022063c00b88a280371e2c340822d05d21dc46c9811c802f005c00f801b04ca088c19c868503fe0a6c9ee401b802e007c125868503fe026200bc0b10016005c00f804304960044111868503fe044400d81391f1a247402f401b803607fc00f8223006e0ce41278305002e03348e68313049600a41b38685022209a42ed804100220cb40b78f1c8083010c00f823f010a2cd201bc029003e092c3428017019a033c00885a7006e062c1b089851ace034201bc00b0d0a07fc01b82ce8053002c00d8681003e02fc00882230d0a07fc020401b849e002c00f801b00ea092c0ff86850222005c06680cf017e010c2c8801104460b9c15182ab02560944292802906ce01cc8dd80f90f060b6c37d8b3504ea027447a8044813b054c56b874d0f3214ec5854017802e1cfc00f824b0d0a07fc4be818d0a8a000429b4075803e092c00981ff0d0a) (ReplayFast.packedGroup 6 0xbc0138179002a4d8c03a40158002001c20a800b019207040138179005e003c33e82e3002a31842eb8183169e3ebc02440158002019c0e0400f8002002c00380c9003d001e003800b955e006400b8b1b02a607fc1398b07061e2bca003c001001607040e5843f090e001c00a807e800f0004005800703fe07040e58487087e087c00781a500120ab46cd830109b60aec0dc400f800207040df831c800f000400581c10042001c0d281bf001d001e000800b03820084248802f000a008c0038255037a060c0dc80c70395008e000800b03820084248802f00fe06ec902402180ee002e0008023005e008400580a518fd008e0ff803c804300040038637024200841718b4f03ee0bac943870f02e245ac6028faf11ea22d407c8061271500860008013824629b40dd8c9b169d002e003800b000213dc0178007002e124409786cf0e9a09fc8c3400b800205e409340078002005c6368007002e002c10f8013087e121c01180211712369c6cd830109b606bc50f4021953e00560dd831c8027005c649400b9926000401780151985001e00b8056800b07ec30286071b39000e0908001802e00640f58003000a00040ff801903d601ac1194005803207ac001800100320db41b381eb000e46ec009835d005202fc0ff823b000a008401684cb005600c45b98443001500b606780cd000208cc1808137022201c402f40218c6e000400c836d06ce07ac00391bb005200dc05f81ff0466164411d84f5168600845418137047100868be860d0055001600c836d03d6001c0148037017e00040ff8233075e00141b3823b160e01740a98179005a00d400c8007005202fc00081ff03d608cc1d78005160e0d9c0a98179005a0db402e8037009613f409b8dab004100de340818100a500b6583836703d6000411d8b0915aa140c00d85ef206d004e0038029017e00641b3800104760db421e862500261a04016802b160e132c0258035955e2c1c01a86330aa61f9458d8b110036018a01acb0f02fe0c3c576402b806a00ac5b94035899649f43408045168500b600085c7012500ae943916b052218dc3408f33116a303461384e7184900a600c81eb06ce0f1c001836f089a228c5c080e509e65052003c019000207fc0f582330b220d9c11d836d031e00ac0038317078e1a042a4844d1146010c072808b011a0c642fb802905ea46ec5fa40298a92063c16c825b006e06d48dd803f005240dc27e903a800f00ac0c78019000207fc0f582330b220d9c1b6841d0d7e26fc232836f2542457c01682c900de01cc2a4815f006a001c18c812b04b614940274035831e0ad459a402d80320dbc8af92a1000207ac1b686bf0e7e063c1b3823b03be355403d82630f3a08fc0708069044100ae00081ff003207ac1d78232801718dc0e582eb20a229d438782e3181a31f426785cb016500061638691043e00d401580510016000401c827501de00ec01684e9009a054c0d28077037e122c02d907501120b7411a80b11dc100b601c80ef00a21a6c01a802b00260c5c07080db005a049201dc223043e00ac61e8b1b1996330c02b81d709aa18dc0bc848b1b5e4cca01cc00b000200e2005c22303962bcc0058c928073011c111821f005600e40be80788073011c10f802b09d2013403b848b007200ea026c21f0056002c0a18b06808f01443488041006a00ac009831701c2036c16e8f5b015a0d34092845900e214d40944001843e0924000403b808200ac24584e5220d002e00580511906087c023400b8cfa06fc026800b0cfa06fc01d804d843e305479e85cf063500ee0df804c8003010410f802b000210dc12183b50031002e33e85dd003600ec2e7800a8077087c614830f167d002e29c86910082087c01a802b063605540fe84d5099e32ec009831700763d6c7e8800a809b19248528b3f0b9e18dc10f81cf16e5006e00d80190bbe19f42c88b1302961a942aa80eb007e009454b81bf0082001c026858d05421d3439785e301061a348dd8367035e319c50c806d012209b2026c01b0032177c589814b0d4a1554075803f037e03c49a68b82804b3374078809480370064026801b00ca009403e8b0702022bca012c04d00ca009400d8c5d01da312a03ec04d00ca006c012802f0aaa1a9403e826c80db01b402c404d809a009400d8c6103fe2c2c139802f196e01f60bc849100b204bc3568ce0809b0134012807d160e06fc051407d80360094017807d15ce05e42488781040a278203ec01b004a00bc0df8179269a01f45a7805982f2124402c8dfe80fb1ab42729187189608ac3a6406d8d5a461a023c0dd196d0096043801b0bbe15543528c8f04da0c3c5c1401b803207fc139815300ee009400d836d03960694272848b0b2a441a00dc1ff04e6006a012c1eb0037072c0e0802f1b360022001c01b062e0d9c1b7835d06da0004023806d0492057c00180170645000e18b818f05ee28f41e3861f0c5a000412b800302ce059416481a103f2095c19381b3033a41d2001c3c7062e095c1b38333089a000407283b50b2201f40fc800304ae0412001c2ff078e1134072831704ae063c0008003004a3d5c0748fbe804b133c21e8337007e029c2e7887d03c9000e19e82490f560bfc1e3844d01ca095c0c7800101021d6401f8085000600947084085862e133c34080c2810302ac645407d862e))) (q (ReplayFast.packedGroup 4 0x6e00d800b8016006200dc0030349004600980110002443c00940118002070400d8647214a2d3a001c001003a0704008801b0026191c0df90a5000600842e78b328043000400e81c10022006c0098647037e42942ca80030cfa1d4c00091ae8007007c00e8021021a000a010c001003a0704008801b0026191c0df90a50cfa00042ca81c1004a28fa008c01d0026000c0088021002e000453887df16a10046009801d000231b400081bf0b2a00440178fdf02b10086000832916a216547518c68803b004c064801c803f0104003401d80261654278401580023184665801109f632da009c0130032002c5854013803a004c00a80ef0a7207240a989cd000e00cc02a8b1b20be00442488b06803b001c0208033003a0ce4563401d8002001c0a980150a72015451a867d0c4601042c885a71622080c66e802f02e201aa00ac001000e0104573801d002a1aa426682b2802b001c2c88014803b000457380070b222b6426c80159f7a2c4a009c00115cd003e07b8006801703ac003c00103fe005410f823304e6003c003800b019202fc20a801305c6007400f8faf0002070431b80b3169d0076000818319320c2428a801c803f0004139821f180a133c18081ac80270004003800f0016032400981c0802b0004007867d0016001c06481c10c6e) (q (ReplayFast.packedGroup 3 0xc5bf40018006005c00a8c8b000200240058cb50002005407e80128013002c272801300b2001a000c01100020c3c00440178006005c66940018002317200ac001005d004600081c0801b0004632400980022d2a003c013034a001c2c880091d46052a001c003001a002c0d2400d801607fc00680130022000c50a801f05c6007400d8014803b007c086401ba376006c8ce800118c1006e31b80b316f10036000811b000e00cc00680030016006c65b849105e1006e00080030026046c005800d0196023a008c0030022005c0058cca8023002c00d80110006004c0cf80c9000e03bc0e4801300aa0a8415e872b01c5) (ReplayFast.packedGroup 1 0x19001e000c00680031916006400580010006121c00980c9000e09ac8dd800509b230da003c00b000e004c00b817103ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37640 : (runProg 6 (evenMask 217) (s37640,get4 s37640 0) p37640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s37640 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4074 u36 36),Z7406,(R u1 Z12 1)⟩,⟨Z1046,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5712,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6442,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4311 u90 90),Z7583,(R u71 Z325 71)⟩,⟨Z1222,Z5286,Z1222,Z1222⟩,⟨Z2242,(R Z5800 u107 107),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6710,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R Z4554 u107 107),Z7833,Z615⟩,⟨Z1588,(R Z5395 u90 90),Z1588,Z1588⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z794,(R Z4923 u93 93),Z794,Z794⟩,⟨(R u98 Z1762 98),(R Z5580 u93 93),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2658,Z6252,Z2658,Z2658⟩,⟨Z3738,(R Z7170 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4118,(R Z7448 u28 28),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R (R Z5194 u90 90) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R Z5729 u56 56) u120 120),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2957 121),Z6498,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4391 u93 93),Z7632,(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5312,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5822,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3208 126),Z6899,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z656,(R Z4596 u107 107),Z656,Z656⟩,⟨Z1640,(R (R Z5512 u93 93) u107 107),Z1640,Z1640⟩,⟨(R (R Z2504 u110 110) u111 111),Z6108,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3524,Z7071,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R Z4945 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1845 98),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2700,(R Z6312 u28 28),Z2700,Z2700⟩,⟨Z3783,(R Z7205 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4243 u56 56) u120 120),Z7494,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R Z5227 u93 93),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z5753 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R Z6536 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4434 u107 107),(R (R Z7694 u28 28) u111 111),(R u12 Z443 12)⟩,⟨(R u91 Z1389 91),(R (R Z5352 u36 36) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,(R (R Z5850 u56 56) u120 120),Z2339,Z2339⟩,⟨(R u126 Z3291 126),Z6950,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z692,Z4642,Z692,Z692⟩,⟨Z1659,(R Z5540 u93 93),Z1659,Z1659⟩,⟨(R Z2585 u34 34),Z6152,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3608,Z7102,Z3608,Z3608⟩⟩,⟨⟨Z882,(R Z4982 u107 107),Z882,Z882⟩,⟨Z1893,(R Z5655 u36 36),Z1893,Z1893⟩,⟨Z2743,Z6356,Z2743,Z2743⟩,⟨Z3858,(R Z7248 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4278 u90 90) u107 107),Z7520,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u98 Z2164 98),(R (R Z5776 u56 56) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6600,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4486 u36 36),(R Z7752 u28 28),(R (R Z519 u3 3) u27 27)⟩,⟨(R u126 Z1542 126),(R Z5375 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,Z5890,Z2403,Z2403⟩,⟨Z3372,Z6988,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4690,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1743 98),(R (R Z5558 u93 93) u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2630,(R Z6194 u28 28),Z2630,Z2630⟩,⟨Z3663,(R Z7132 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z971 20),(R Z5008 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u98 Z1951 98),(R Z5686 u36 36),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2837,Z6394,Z2837,Z2837⟩,⟨Z3880,Z7309,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,Z7412,(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R (R Z5033 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),Z5716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4372 u93 93),(R Z7590 u28 28),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),Z5290,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2248,(R (R Z5807 u107 107) u117 117),Z2248,Z2248⟩,⟨(R u62 Z3181 62),Z6886,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,Z4564,Z7851,Z625⟩,⟨(R Z1603 u93 93),(R Z5402 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2472,Z6068,Z2472,Z2472⟩,⟨Z3454,Z7049,Z3454,Z3454⟩⟩,⟨⟨Z804,(R Z4928 u107 107),Z804,Z804⟩,⟨Z1779,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1779,Z1779⟩,⟨Z2662,Z6272,Z2662,Z2662⟩,⟨Z3756,(R Z7185 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4199 u93 93),Z7470,(R u65 Z33 65)⟩,⟨Z1105,(R Z5198 u90 90),Z1105,Z1105⟩,⟨Z2067,(R (R Z5735 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z6510,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4399 u93 93),Z7639,(R u1 Z405 1)⟩,⟨(R u91 Z1372 91),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2294 u76 76),Z5831,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3229,Z6905,Z3229,Z3229⟩⟩,⟨⟨Z667,(R (R (R Z4612 u56 56) u107 107) u120 120),Z667,Z667⟩,⟨Z1644,(R Z5519 u93 93),Z1644,Z1644⟩,⟨(R u57 Z2512 57),Z6114,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z7077,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R Z4951 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,Z5632,Z1850,Z1850⟩,⟨(R Z2716 u84 84),Z6332,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3803,(R Z7217 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4252,Z7500,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R Z5233 u93 93),Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R (R Z5757 u107 107) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z6554 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4443,(R Z7715 u111 111),(R u12 Z456 12)⟩,⟨(R u91 Z1393 91),(R (R Z5361 u36 36) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2347 u111 111),(R (R Z5860 u56 56) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3303 126),(R Z6961 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4648,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1678 1),(R Z5544 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u98 Z2592 98),Z6164,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4990,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,(R Z5661 u36 36),Z1899,Z1899⟩,⟨(R u62 Z2777 62),(R Z6362 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,(R Z7255 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z294,(R Z4283 u90 90),(R (R Z7528 u28 28) u111 111),Z294⟩,⟨(R u71 Z1167 71),Z5271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u110 110),(R Z5785 u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3106,Z6652,Z3106,Z3106⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4515,(R Z7757 u28 28),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1556,(R Z5380 u90 90),Z1556,Z1556⟩,⟨Z2413,Z5918,Z2413,Z2413⟩,⟨Z3378,(R Z6999 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4707,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1750 98),(R (R Z5562 u93 93) u117 117),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2640,Z6212,Z2640,Z2640⟩,⟨Z3691,(R Z7136 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z977 20),(R Z5012 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1960,(R Z5693 u36 36),Z1960,Z1960⟩,⟨(R Z2850 u56 56),Z6406,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3885,Z7337,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,Z7419,(R u65 Z20 65)⟩,⟨Z1076,(R (R Z5039 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5720 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6472,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4380 u93 93),(R (R Z7594 u28 28) u111 111),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2255 12),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3195 126),Z6890,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4582,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z6092 u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3473,Z7054,Z3473,Z3473⟩⟩,⟨⟨Z808,(R (R Z4934 u56 56) u120 120),Z808,Z808⟩,⟨(R Z1791 u3 3),(R (R (R Z5595 u36 36) u56 56) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2666,Z6288,Z2666,Z2666⟩,⟨Z3762,(R Z7192 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4215,Z7479,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1112,(R Z5202 u90 90),Z1112,Z1112⟩,⟨(R Z2077 u120 120),(R (R Z5740 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6518,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7650 u28 28),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R Z5338 u90 90) u93 93),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2308,(R (R Z5836 u56 56) u120 120),Z2308,Z2308⟩,⟨(R Z3233 u64 64),Z6920,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z679,(R Z4619 u107 107),Z679,Z679⟩,⟨Z1651,(R (R Z5530 u36 36) u93 93),Z1651,Z1651⟩,⟨(R u121 Z2542 121),Z6124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4970 u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1858 98),(R (R Z5640 u56 56) u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2723,Z6336,Z2723,Z2723⟩,⟨Z3825,Z7227,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z247,(R Z4262 u90 90),Z7508,Z247⟩,⟨(R u7 Z1137 7),(R Z5243 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5762,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6564 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4462,Z7728,(R (R Z487 u76 76) u90 90)⟩,⟨Z1459,(R Z5366 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2358 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3320,Z6976,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4663 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5550 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2605 98),Z6176,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3618,(R Z7118 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4998 u36 36) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R (R Z5669 u36 36) u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2790 62),Z6374,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,Z7279,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z298,(R Z4292 u90 90),(R Z7558 u111 111),Z298⟩,⟨(R u71 Z1174 71),Z5276,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z5790 u107 107),Z2198,Z2198⟩,⟨Z3118,(R Z6680 u111 111),Z3118,Z3118⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4524,(R (R Z7763 u28 28) u111 111),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1569,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1569,Z1569⟩,⟨Z2425,Z5950,Z2425,Z2425⟩,⟨Z3385,(R Z7024 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z4719 u117 117),Z758,Z758⟩,⟨(R u98 Z1754 98),(R (R Z5568 u93 93) u117 117),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2646,(R Z6224 u111 111),Z2646,Z2646⟩,⟨Z3710,Z7156,Z3710,Z3710⟩⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R Z5017 u117 117),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u98 Z1969 98),(R Z5700 u36 36),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6416,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z4055,(R Z7358 u28 28),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R Z7434 u28 28),(R u65 Z25 65)⟩,⟨Z1082,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1082,Z1082⟩,⟨Z2030,(R Z5724 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6488,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4386 u93 93) u107 107),Z7623,(R u71 Z368 71)⟩,⟨Z1296,(R Z5308 u117 117),Z1296,Z1296⟩,⟨Z2280,Z5818,Z2280,Z2280⟩,⟨(R u126 Z3201 126),Z6895,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4590 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1635,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1635,Z1635⟩,⟨Z2500,Z6103,Z2500,Z2500⟩,⟨Z3505,Z7066,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R Z4941 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5607,Z1814,Z1814⟩,⟨(R u20 Z2681 20),Z6300,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3776,Z7200,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4230,(R Z7486 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5207 u90 90),Z1118,Z1118⟩,⟨(R Z2081 u120 120),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6526,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4419 u93 93),(R Z7690 u28 28),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),(R Z5344 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2318,(R Z5843 u117 117),Z2318,Z2318⟩,⟨Z3259,Z6931,Z3259,Z3259⟩⟩,⟨⟨Z684,(R Z4636 u117 117),Z684,Z684⟩,⟨Z1655,(R Z5535 u93 93),Z1655,Z1655⟩,⟨Z2560,(R Z6132 u28 28),Z2560,Z2560⟩,⟨Z3593,Z7090,Z3593,Z3593⟩⟩,⟨⟨Z869,(R (R Z4975 u93 93) u117 117),Z869,Z869⟩,⟨Z1873,(R (R Z5651 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2735,Z6348,Z2735,Z2735⟩,⟨Z3837,Z7241,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z4271 u90 90),Z7515,(R (R Z270 u2 2) u8 8)⟩,⟨(R u7 Z1145 7),(R (R (R Z5255 u36 36) u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z5768,Z2159,Z2159⟩,⟨Z3071,Z6584,Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4478 u36 36) u107 107),(R (R Z7738 u28 28) u111 111),(R Z491 u90 90)⟩,⟨(R Z1470 u30 30),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2365 62),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4674,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5554 u93 93) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6184,Z2620,Z2620⟩,⟨Z3645,Z7126,Z3645,Z3645⟩⟩,⟨⟨Z956,(R Z5003 u107 107),Z956,Z956⟩,⟨Z1926,(R (R Z5678 u36 36) u107 107),Z1926,Z1926⟩,⟨(R u126 Z2818 126),Z6382,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,(R Z7291 u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7566,(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2206,(R Z5795 u107 107),Z2206,Z2206⟩,⟨Z3123,Z6695,Z3123,Z3123⟩⟩,⟨⟨Z599,(R (R Z4543 u56 56) u120 120),(R (R Z7767 u28 28) u111 111),Z599⟩,⟨(R Z1579 u27 27),(R Z5390 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2456,Z6040,Z2456,Z2456⟩,⟨Z3425,Z7038,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4726 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u98 Z1758 98),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2652,Z6236,Z2652,Z2652⟩,⟨Z3722,Z7165,Z3722,Z3722⟩⟩,⟨⟨Z1032,(R Z5021 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R (R (R Z5705 u36 36) u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u117 117),Z6434,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z4067 u93 93),Z7398,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4076 u36 36),Z7407,(R u1 Z13 1)⟩,⟨Z1047,Z5029,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5713 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z6444,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4312 u90 90),Z7584,(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z5287,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6712,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z620,(R Z4555 u107 107),(R Z7837 u111 111),Z620⟩,⟨Z1589,(R Z5397 u90 90),Z1589,Z1589⟩,⟨Z2465,Z6058,Z2465,Z2465⟩,⟨Z3447,Z7044,Z3447,Z3447⟩⟩,⟨⟨Z798,Z4924,Z798,Z798⟩,⟨(R u98 Z1763 98),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2659,(R Z6256 u28 28),Z2659,Z2659⟩,⟨Z3739,(R Z7171 u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4119,(R Z7449 u28 28),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R Z5195 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2057,Z5730,Z2057,Z2057⟩,⟨(R u121 Z2958 121),Z6500,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4392 u93 93),(R Z7633 u28 28),(R u1 Z392 1)⟩,⟨(R u91 Z1368 91),(R (R (R Z5328 u36 36) u90 90) u93 93),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5825 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6900,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z657,(R Z4598 u107 107),Z657,Z657⟩,⟨Z1641,(R Z5513 u93 93),Z1641,Z1641⟩,⟨(R Z2506 u110 110),Z6110,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3530,(R Z7072 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R Z4946 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1846 98),(R Z5623 u107 107),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2706,Z6316,Z2706,Z2706⟩,⟨Z3789,Z7210,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4244 u56 56) u120 120),Z7496,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R Z5229 u93 93),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R Z5754 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6544 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,(R Z4435 u107 107),(R Z7695 u28 28),Z446⟩,⟨(R u91 Z1390 91),(R (R Z5353 u36 36) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z5851 u56 56) u120 120),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u126 Z3293 126),Z6953,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4644,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5541 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u34 34),Z6154,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3609,Z7103,Z3609,Z3609⟩⟩,⟨⟨Z897,Z4985,Z897,Z897⟩,⟨Z1894,(R Z5656 u36 36),Z1894,Z1894⟩,⟨Z2744,Z6358,Z2744,Z2744⟩,⟨Z3859,(R Z7252 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4279 u90 90) u107 107),(R Z7524 u28 28),Z290⟩,⟨(R u71 Z1161 71),Z5266,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z5777,Z2166,Z2166⟩,⟨Z3102,Z6632,Z3102,Z3102⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4502 u36 36) u56 56) u120 120),(R Z7753 u28 28),(R u91 Z531 91)⟩,⟨(R u126 Z1546 126),(R Z5376 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,Z5902,Z2404,Z2404⟩,⟨Z3373,Z6990,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4699 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1744 98),(R Z5559 u93 93),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2632,(R Z6196 u28 28),Z2632,Z2632⟩,⟨Z3675,(R Z7133 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R (R Z5009 u56 56) u120 120),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1954,(R (R Z5689 u36 36) u117 117),Z1954,Z1954⟩,⟨Z2839,Z6398,Z2839,Z2839⟩,⟨Z3881,Z7316,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R Z7413 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5034,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R Z5717 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z6456 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4374 u36 36) u93 93),(R Z7591 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5292,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 Z3182 62),Z6887,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z626,Z4567,Z626,Z626⟩,⟨Z1606,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨(R Z2475 u64 64),Z6076,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R Z7050 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R Z805 u76 76),Z4929,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5586 u93 93),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2663,Z6276,Z2663,Z2663⟩,⟨Z3758,Z7188,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4200 u93 93),(R Z7471 u111 111),(R u65 Z34 65)⟩,⟨Z1106,(R (R Z5199 u90 90) u107 107),Z1106,Z1106⟩,⟨Z2069,Z5737,Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z6512,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4402 u93 93),Z7641,(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R (R Z5334 u90 90) u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2295,Z2295⟩,⟨Z3230,Z6906,Z3230,Z3230⟩⟩,⟨⟨(R Z675 u30 30),(R Z4614 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1646,(R (R Z5521 u36 36) u93 93),Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z6116,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z7078,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4967 u36 36) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1852,(R Z5634 u117 117),Z1852,Z1852⟩,⟨(R (R Z2717 u84 84) u120 120),Z6333,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3806,Z7222,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4258 u90 90) u93 93),Z7501,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),(R Z6556 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,(R (R Z4458 u56 56) u120 120),Z7723,Z459⟩,⟨(R u91 Z1427 91),(R Z5363 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2351 62),(R (R Z5861 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3306 126),(R Z6972 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z704 u110 110),Z4650,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5546 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2596 98),Z6168,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3614,(R Z7108 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z913 u84 84),(R Z4991 u36 36),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1908,(R (R Z5663 u36 36) u107 107),Z1908,Z1908⟩,⟨(R u62 Z2780 62),(R Z6364 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3863,Z7261,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z295,(R Z4286 u90 90),(R Z7529 u28 28),Z295⟩,⟨(R u71 Z1169 71),(R Z5273 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2191,(R (R Z5786 u56 56) u120 120),Z2191,Z2191⟩,⟨Z3115,Z6656,Z3115,Z3115⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4519 u107 107),(R Z7759 u28 28),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1557,(R (R Z5382 u90 90) u107 107),Z1557,Z1557⟩,⟨Z2415,Z5926,Z2415,Z2415⟩,⟨Z3380,Z7003,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1751 98),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2642,Z6216,Z2642,Z2642⟩,⟨Z3696,Z7141,Z3696,Z3696⟩⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z5013,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u98 Z1962 98),(R (R (R Z5695 u36 36) u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2868,Z6408,Z2868,Z2868⟩,⟨Z3886,Z7348,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R Z7420 u111 111),(R u65 Z21 65)⟩,⟨Z1077,Z5041,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5721 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),Z6476,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4382 u93 93),(R Z7595 u28 28),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5302,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2258 12),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3197 126),(R Z6891 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z647,Z4584,Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6095,Z2497,Z2497⟩,⟨Z3500,Z7055,Z3500,Z3500⟩⟩,⟨⟨(R Z809 u76 76),Z4935,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1794,(R Z5596 u36 36),Z1794,Z1794⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3763,Z7197,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4219 u107 107),Z7481,(R u65 Z69 65)⟩,⟨Z1113,(R (R Z5204 u90 90) u117 117),Z1113,Z1113⟩,⟨Z2078,Z5741,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6519,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7673,(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),(R (R Z5339 u90 90) u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨(R Z3234 u64 64),Z6923,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨Z1652,(R Z5532 u93 93),Z1652,Z1652⟩,⟨(R u121 Z2547 121),Z6126,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7083,Z3570,Z3570⟩⟩,⟨⟨Z859,(R Z4971 u93 93),Z859,Z859⟩,⟨Z1861,(R (R Z5644 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2729,(R Z6340 u111 111),Z2729,Z2729⟩,⟨Z3830,Z7232,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z267,(R Z4263 u90 90),Z7510,Z267⟩,⟨(R u7 Z1139 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),(R Z5764 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3055 121),(R Z6568 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4466,(R Z7735 u28 28),(R Z488 u76 76)⟩,⟨Z1461,(R Z5367 u90 90),Z1461,Z1461⟩,⟨(R u62 Z2360 62),(R (R Z5867 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z6978,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4664 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5551 u93 93) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6178,Z2608,Z2608⟩,⟨Z3619,Z7123,Z3619,Z3619⟩⟩,⟨⟨Z917,(R (R (R Z4999 u36 36) u56 56) u120 120),Z917,Z917⟩,⟨(R Z1922 u117 117),(R Z5670 u36 36),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2792 62),Z6376,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,(R Z7287 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z4294 u90 90),Z7559,(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u71 Z1175 71),(R Z5277 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R (R Z5792 u107 107) u117 117),Z2200,Z2200⟩,⟨Z3119,Z6684,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z559 12),Z4527,(R Z7764 u28 28),(R u12 Z559 12)⟩,⟨(R Z1574 u27 27),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2426,Z6030,Z2426,Z2426⟩,⟨Z3386,Z7026,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4722 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u98 Z1755 98),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2647,Z6226,Z2647,Z2647⟩,⟨Z3713,Z7159,Z3713,Z3713⟩⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R (R Z5018 u56 56) u120 120),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z1974 u110 110),(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6424,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4058 u90 90),(R Z7360 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4111 u56 56) u120 120),Z7439,(R u65 Z26 65)⟩,⟨Z1083,(R Z5053 u117 117),Z1083,Z1083⟩,⟨(R (R Z2052 u8 8) u36 36),Z5725,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u121 Z2954 121),Z6492,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4387 u93 93) u107 107),Z7625,(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5309 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2282,(R Z5819 u117 117),Z2282,Z2282⟩,⟨(R u126 Z3203 126),Z6896,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z652,(R Z4591 u107 107),Z652,Z652⟩,⟨Z1637,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R (R Z2501 u110 110) u111 111),Z6104,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R Z4942 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R Z5608 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2687 u36 36) u56 56),Z6304,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,⟨Z3778,Z7202,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4239 u117 117),(R Z7487 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5222 u93 93),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R (R Z5750 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6528,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4422 u36 36),(R Z7691 u28 28),(R u65 Z431 65)⟩,⟨(R u91 Z1385 91),(R Z5346 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2319,(R (R Z5844 u56 56) u120 120),Z2319,Z2319⟩,⟨(R Z3260 u111 111),Z6932,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z686,(R (R Z4638 u56 56) u120 120),Z686,Z686⟩,⟨Z1656,(R Z5536 u93 93),Z1656,Z1656⟩,⟨(R Z2581 u34 34),Z6136,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3594,Z7091,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1876,Z5652,Z1876,Z1876⟩,⟨Z2738,Z6350,Z2738,Z2738⟩,⟨Z3839,Z7243,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4274 u90 90),Z7516,(R Z271 u8 8)⟩,⟨(R u7 Z1146 7),(R Z5256 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u34 34),Z5769,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z3092 u64 64),Z6588,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4480 u36 36) u107 107),(R Z7739 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),(R Z5371 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2367 62),(R (R Z5872 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3333,Z6983,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4682 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6188,Z2623,Z2623⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u91 Z958 91),Z5004,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1927,(R (R Z5683 u36 36) u117 117),Z1927,Z1927⟩,⟨(R (R Z2821 u117 117) u120 120),Z6384,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3877,Z7293,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7568 u28 28),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),(R Z5283 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2207,(R Z5797 u107 107),Z2207,Z2207⟩,⟨Z3124,Z6700,Z3124,Z3124⟩⟩,⟨⟨Z605,(R (R Z4544 u56 56) u120 120),(R Z7768 u28 28),Z605⟩,⟨(R u91 Z1584 91),(R Z5391 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2458,Z6044,Z2458,Z2458⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩,⟨⟨(R Z782 u8 8),(R (R Z4727 u56 56) u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u98 Z1759 98),(R Z5575 u93 93),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2655,Z6240,Z2655,Z2655⟩,⟨Z3733,Z7166,Z3733,Z3733⟩⟩,⟨⟨Z1038,(R Z5023 u107 107),Z1038,Z1038⟩,⟨(R u7 Z1986 7),(R (R (R Z5706 u36 36) u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z6435,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4068 u93 93),Z7400,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4079,(R Z7408 u111 111),(R u1 Z14 1)⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z6448,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4370 u93 93),Z7586,(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5288 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2245,(R Z5805 u107 107),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6884,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z621,Z4559,Z7838,Z621⟩,⟨(R u91 Z1597 91),(R Z5398 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2467,Z6060,Z2467,Z2467⟩,⟨Z3451,Z7047,Z3451,Z3451⟩⟩,⟨⟨Z799,Z4926,Z799,Z799⟩,⟨(R u98 Z1764 98),(R (R Z5583 u93 93) u117 117),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2660,Z6260,Z2660,Z2660⟩,⟨Z3741,Z7176,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4191 u90 90),(R (R Z7450 u28 28) u111 111),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),(R (R Z5196 u36 36) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2058,Z5732,Z2058,Z2058⟩,⟨(R u121 Z2959 121),Z6506,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4394 u93 93),Z7634,(R u1 Z398 1)⟩,⟨(R u91 Z1369 91),(R (R Z5329 u90 90) u93 93),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5828 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3211,Z6903,Z3211,Z3211⟩⟩,⟨⟨Z661,(R (R (R Z4610 u56 56) u107 107) u120 120),Z661,Z661⟩,⟨Z1642,(R (R Z5517 u93 93) u117 117),Z1642,Z1642⟩,⟨Z2507,Z6111,Z2507,Z2507⟩,⟨Z3531,Z7075,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1847 98),(R (R Z5629 u56 56) u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6324,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3794,Z7211,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4250,Z7497,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5231 u93 93) u117 117),Z1126,Z1126⟩,⟨(R u57 Z2100 57),(R Z5755 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),(R Z6548 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4436 u107 107),(R Z7696 u28 28),(R u12 Z452 12)⟩,⟨(R u91 Z1391 91),(R (R Z5356 u36 36) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5854 u56 56) u120 120),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u126 Z3294 126),Z6955,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z701 u110 110),Z4646,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5542 u93 93) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2589 98),(R Z6160 u111 111),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3610,(R Z7104 u111 111),Z3610,Z3610⟩⟩,⟨⟨Z909,(R (R Z4988 u56 56) u120 120),Z909,Z909⟩,⟨Z1895,(R (R Z5659 u36 36) u117 117),Z1895,Z1895⟩,⟨Z2745,Z6359,Z2745,Z2745⟩,⟨Z3860,(R Z7253 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4280 u90 90) u107 107),(R Z7526 u28 28),Z292⟩,⟨(R u71 Z1163 71),Z5267,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u98 Z2171 98),(R (R Z5780 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3104,Z6636,Z3104,Z3104⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4504 u36 36) u56 56) u120 120),(R Z7755 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5377 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2407,Z5906,Z2407,Z2407⟩,⟨Z3375,(R Z6992 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1746 98),(R Z5560 u93 93),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2635,Z6200,Z2635,Z2635⟩,⟨Z3689,(R (R Z7134 u28 28) u111 111),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z974 20),Z5010,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u98 Z1956 98),(R (R (R Z5690 u36 36) u56 56) u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2840,Z6400,Z2840,Z2840⟩,⟨Z3882,(R Z7322 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4087 u107 107),Z7416,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5035,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z5718 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6460,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4375 u36 36) u93 93),(R Z7592 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5295 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2252 12),(R Z5810 u107 107),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 Z3191 62),Z6888,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z629,(R (R Z4579 u56 56) u120 120),Z629,Z629⟩,⟨Z1614,(R Z5406 u90 90),Z1614,Z1614⟩,⟨(R Z2477 u64 64),Z6080,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,Z7051,Z3458,Z3458⟩⟩,⟨⟨(R Z806 u76 76),Z4932,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5587 u36 36),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2664,Z6280,Z2664,Z2664⟩,⟨Z3759,Z7189,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4204,Z7475,(R u65 Z66 65)⟩,⟨Z1108,(R Z5200 u90 90),Z1108,Z1108⟩,⟨Z2071,Z5738,Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z6514,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),(R Z7648 u28 28),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2297,(R Z5834 u117 117),Z2297,Z2297⟩,⟨Z3231,Z6911,Z3231,Z3231⟩⟩,⟨⟨(R Z676 u30 30),(R Z4616 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,(R (R Z5524 u36 36) u93 93),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6118,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z7079 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),(R Z4968 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1855 98),(R (R Z5635 u56 56) u120 120),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6334,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3823,Z7223,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4259 u90 90) u93 93),(R Z7502 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5239,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5759 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),(R (R Z6560 u28 28) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z473,(R (R Z4459 u56 56) u120 120),Z7725,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5364 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩,⟨⟨Z705,Z4651,Z705,Z705⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5547 u93 93) u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2598 98),Z6172,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3615,Z7112,Z3615,Z3615⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4994 u36 36),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R Z5665 u36 36),Z1919,Z1919⟩,⟨(R u62 Z2781 62),Z6366,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,(R Z7262 u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z296,(R Z4288 u90 90),(R Z7530 u28 28),Z296⟩,⟨(R u71 Z1171 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R (R Z5787 u56 56) u120 120),Z2194,Z2194⟩,⟨Z3116,(R Z6664 u111 111),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z553 12),(R Z4520 u107 107),(R (R Z7760 u28 28) u111 111),(R u12 Z553 12)⟩,⟨Z1563,(R (R Z5384 u90 90) u107 107),Z1563,Z1563⟩,⟨Z2418,Z5934,Z2418,Z2418⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1752 98),(R Z5564 u93 93),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2644,Z6218,Z2644,Z2644⟩,⟨Z3707,Z7153,Z3707,Z3707⟩⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z5014,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u98 Z1963 98),(R Z5696 u36 36),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2869,(R Z6410 u28 28),Z2869,Z2869⟩,⟨(R Z3919 u93 93),(R Z7353 u28 28),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,Z7421,(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5044 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6480,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4383 u93 93),(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5304 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u12 Z2261 12),(R Z5816 u107 107),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3199 126),Z6892,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4586,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1633,(R (R Z5413 u90 90) u117 117),Z1633,Z1633⟩,⟨Z2498,Z6100,Z2498,Z2498⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4938 u90 90) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1797,Z5598,Z1797,Z1797⟩,⟨(R u20 Z2670 20),Z6294,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3764,Z7198,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4223,(R Z7483 u111 111),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1114,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨(R Z2079 u120 120),Z5742,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6520,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4414 u93 93),Z7674,(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R Z5341 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2313,Z5838,Z2313,Z2313⟩,⟨Z3246,Z6926,Z3246,Z3246⟩⟩,⟨⟨Z681,Z4624,Z681,Z681⟩,⟨Z1653,(R (R Z5533 u93 93) u107 107),Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z6128,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7084,Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4972 u93 93),Z864,Z864⟩,⟨(R Z1869 u68 68),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2731,Z6342,Z2731,Z2731⟩,⟨Z3833,Z7234,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z4264 u90 90),(R Z7512 u28 28),(R (R Z268 u2 2) u8 8)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R (R Z5765 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6576,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4467,(R Z7736 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1464,(R Z5368 u90 90),Z1464,Z1464⟩,⟨(R u62 Z2362 62),Z5868,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,(R Z6979 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),Z4670,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5552 u93 93) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6180,Z2613,Z2613⟩,⟨Z3620,Z7124,Z3620,Z3620⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z5001 u36 36),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z1923 u117 117),(R (R Z5673 u36 36) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),Z6378,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,Z7288,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4300 u90 90) u117 117),(R Z7561 u111 111),(R u71 Z318 71)⟩,⟨Z1182,(R Z5278 u107 107),Z1182,Z1182⟩,⟨Z2202,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2202,Z2202⟩,⟨Z3120,Z6688,Z3120,Z3120⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4528,(R Z7765 u28 28),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1577,(R (R Z5388 u90 90) u107 107),Z1577,Z1577⟩,⟨Z2427,Z6031,Z2427,Z2427⟩,⟨Z3388,Z7032,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4723 u56 56) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u98 Z1756 98),(R Z5571 u93 93),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2649,Z6228,Z2649,Z2649⟩,⟨Z3715,Z7163,Z3715,Z3715⟩⟩,⟨⟨Z1023,Z5019,Z1023,Z1023⟩,⟨Z1977,(R (R Z5703 u36 36) u117 117),Z1977,Z1977⟩,⟨(R (R Z2875 u117 117) u120 120),Z6428,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨(R Z4059 u90 90),(R Z7367 u111 111),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4112 u56 56) u120 120),Z7440,(R u65 Z27 65)⟩,⟨Z1088,(R (R Z5054 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5726,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2955 121),(R Z6494 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4388 u93 93) u107 107),(R Z7627 u111 111),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5310 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,(R (R Z5820 u56 56) u120 120),Z2285,Z2285⟩,⟨(R u126 Z3204 126),Z6897,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,(R Z4592 u107 107),Z653,Z653⟩,⟨Z1638,(R Z5510 u93 93),Z1638,Z1638⟩,⟨(R (R Z2502 u110 110) u111 111),Z6106,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3521,Z7069,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4943 u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1816 u107 107),(R (R Z5614 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2694,Z6308,Z2694,Z2694⟩,⟨Z3780,Z7203,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4240 u117 117),Z7490,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5223 u36 36) u93 93),Z1121,Z1121⟩,⟨Z2083,(R (R Z5751 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6530,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z4430,(R Z7692 u28 28),Z436⟩,⟨(R u91 Z1386 91),(R (R Z5348 u90 90) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2320,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2320,Z2320⟩,⟨(R Z3261 u111 111),Z6934,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z689,(R (R Z4639 u56 56) u120 120),Z689,Z689⟩,⟨Z1657,(R (R Z5538 u93 93) u117 117),Z1657,Z1657⟩,⟨Z2582,Z6144,Z2582,Z2582⟩,⟨Z3595,Z7096,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z877 20),Z4980,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1879,(R Z5653 u36 36),Z1879,Z1879⟩,⟨Z2740,Z6352,Z2740,Z2740⟩,⟨Z3841,Z7244,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z287,(R Z4275 u90 90),Z7517,Z287⟩,⟨(R u7 Z1148 7),Z5260,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u34 34),(R (R Z5771 u56 56) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6592 u111 111),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R Z4482 u36 36),(R Z7750 u28 28),Z493⟩,⟨(R Z1472 u30 30),(R Z5372 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),Z5878,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4683 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1740 98),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2625,Z6190,Z2625,Z2625⟩,⟨Z3651,(R Z7130 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u91 Z961 91),Z5005,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1928,(R (R (R Z5684 u36 36) u56 56) u120 120),Z1928,Z1928⟩,⟨Z2825,Z6386,Z2825,Z2825⟩,⟨Z3878,Z7295,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4306 u90 90),(R Z7578 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5284 u107 107),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2208,(R (R Z5798 u107 107) u117 117),Z2208,Z2208⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6704 u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z606,Z4546,Z7787,Z606⟩,⟨(R u91 Z1585 91),(R (R Z5393 u90 90) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3430,Z7040,Z3430,Z3430⟩⟩,⟨⟨Z787,Z4730,Z787,Z787⟩,⟨(R u98 Z1760 98),(R Z5576 u93 93),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2656,Z6244,Z2656,Z2656⟩,⟨Z3735,(R Z7167 u111 111),Z3735,Z3735⟩⟩,⟨⟨Z1041,(R Z5024 u107 107),Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z5709,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6436,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4071,(R Z7401 u28 28),Z4071,Z4071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4082,Z7409,(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),(R Z5032 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z6450,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4371 u93 93),(R Z7588 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5289 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2246 12),(R Z5806 u107 107),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,Z4562,(R Z7849 u111 111),Z623⟩,⟨(R u91 Z1598 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,(R Z6064 u28 28),Z2469,Z2469⟩,⟨Z3452,Z7048,Z3452,Z3452⟩⟩,⟨⟨Z800,Z4927,Z800,Z800⟩,⟨Z1765,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1765,Z1765⟩,⟨Z2661,Z6268,Z2661,Z2661⟩,⟨Z3754,Z7179,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4192 u90 90),(R Z7451 u28 28),(R u65 Z32 65)⟩,⟨Z1103,(R Z5197 u90 90),Z1103,Z1103⟩,⟨Z2061,Z5733,Z2061,Z2061⟩,⟨(R u121 Z2960 121),Z6508,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4396 u93 93),Z7638,(R u1 Z404 1)⟩,⟨(R u91 Z1370 91),(R (R Z5330 u90 90) u93 93),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5829 u56 56) u120 120),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3228,Z6904,Z3228,Z3228⟩⟩,⟨⟨Z663,(R (R (R Z4611 u56 56) u107 107) u120 120),Z663,Z663⟩,⟨Z1643,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6112,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z4950 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,Z5631,Z1849,Z1849⟩,⟨(R (R Z2715 u84 84) u120 120),Z6328,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3801,Z7216,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4251,Z7499,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2102 57),(R Z5756 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),(R Z6552 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4439,Z7700,(R u12 Z453 12)⟩,⟨(R u91 Z1392 91),(R (R (R (R Z5360 u36 36) u56 56) u90 90) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u126 Z3302 126),Z6957,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z702 u110 110),Z4647,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5543 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2590,Z6162,Z2590,Z2590⟩,⟨Z3611,Z7105,Z3611,Z3611⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4989,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R (R Z5660 u36 36) u56 56) u120 120),Z1897,Z1897⟩,⟨Z2772,Z6360,Z2772,Z2772⟩,⟨Z3861,(R (R Z7254 u28 28) u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z293,(R Z4282 u90 90),(R Z7527 u28 28),Z293⟩,⟨(R u71 Z1165 71),(R Z5268 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2177 98),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3105,(R Z6644 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z547 12),(R Z4510 u36 36),(R (R Z7756 u28 28) u111 111),(R u12 Z547 12)⟩,⟨Z1553,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1553,Z1553⟩,⟨Z2412,Z5910,Z2412,Z2412⟩,⟨Z3376,(R Z6997 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),Z4706,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1749 98),(R Z5561 u93 93),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2637,Z6208,Z2637,Z2637⟩,⟨Z3690,(R Z7135 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z5011,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u98 Z1957 98),(R Z5691 u36 36),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2849 u56 56),Z6404,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3883,(R Z7333 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4088 u107 107),Z7418,(R u65 Z19 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5036,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5719 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z6468,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4379 u93 93),(R Z7593 u28 28),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5300 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2254,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6889,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4580 u56 56) u120 120),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5407 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z6084,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3469,Z7053,Z3469,Z3469⟩⟩,⟨⟨(R Z807 u76 76),(R Z4933 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5590 u36 36),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2665,(R Z6284 u111 111),Z2665,Z2665⟩,⟨Z3760,Z7191,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4208 u36 36),(R Z7476 u111 111),(R u65 Z67 65)⟩,⟨Z1109,(R Z5201 u90 90),Z1109,Z1109⟩,⟨Z2074,(R Z5739 u117 117),Z2074,Z2074⟩,⟨(R u121 Z2964 121),Z6516,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4410 u56 56) u93 93) u120 120),(R (R Z7649 u28 28) u111 111),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2304,(R (R Z5835 u56 56) u120 120),Z2304,Z2304⟩,⟨(R Z3232 u64 64),Z6915,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4618 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R (R (R (R Z5529 u36 36) u56 56) u93 93) u120 120),Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z6120,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z7080,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),(R Z4969 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1856 98),Z5637,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2722,Z6335,Z2722,Z2722⟩,⟨Z3824,(R Z7224 u111 111),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4260 u90 90) u93 93),Z7503,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R Z6562 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,(R (R Z4460 u56 56) u120 120),(R Z7727 u111 111),Z484⟩,⟨Z1458,(R Z5365 u90 90),Z1458,Z1458⟩,⟨(R u62 Z2356 62),(R Z5865 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4662 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2602 98),Z6174,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3616,Z7114,Z3616,Z3616⟩⟩,⟨⟨(R Z915 u90 90),(R Z4995 u36 36),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),(R Z5666 u36 36),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),Z6368,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,(R Z7275 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z297,(R Z4291 u90 90),Z7557,Z297⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R Z5789 u107 107),Z2196,Z2196⟩,⟨Z3117,Z6672,Z3117,Z3117⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4523,(R Z7761 u28 28),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1568,(R (R Z5385 u90 90) u107 107),Z1568,Z1568⟩,⟨Z2420,(R Z5942 u111 111),Z2420,Z2420⟩,⟨Z3384,Z7023,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u111 111),(R Z4716 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u98 Z1753 98),(R Z5565 u93 93),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2645,Z6220,Z2645,Z2645⟩,⟨Z3708,(R Z7155 u111 111),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z983 20),Z5015,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1966,(R (R (R Z5699 u36 36) u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6412 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z4054,(R Z7356 u28 28),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,Z7428,(R u65 Z23 65)⟩,⟨Z1080,(R (R Z5048 u56 56) u120 120),Z1080,Z1080⟩,⟨(R Z2024 u111 111),(R Z5723 u107 107),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2952 121),(R Z6484 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4384 u93 93),(R Z7615 u111 111),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2279,Z5817,Z2279,Z2279⟩,⟨(R u126 Z3200 126),Z6894,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4587,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1634,(R (R Z5414 u90 90) u117 117),Z1634,Z1634⟩,⟨Z2499,Z6102,Z2499,Z2499⟩,⟨Z3503,(R Z7058 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R Z4940 u36 36) u90 90),Z811,Z811⟩,⟨(R Z1813 u107 107),(R (R Z5605 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2675 20),Z6296,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3775,(R Z7199 u111 111),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4224,Z7485,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1115,(R Z5206 u90 90),Z1115,Z1115⟩,⟨(R Z2080 u120 120),(R (R Z5744 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6524 u111 111),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4418 u93 93),Z7683,(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2316,(R (R Z5840 u56 56) u120 120),Z2316,Z2316⟩,⟨(R Z3258 u111 111),(R Z6929 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z683,Z4627,Z683,Z683⟩,⟨Z1654,(R Z5534 u93 93),Z1654,Z1654⟩,⟨(R Z2556 u117 117),(R Z6130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,(R Z7085 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z866 20),(R Z4973 u93 93),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1871,(R (R Z5650 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2732,Z6344,Z2732,Z2732⟩,⟨Z3835,(R Z7238 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R Z4266 u36 36) u90 90),Z7513,(R (R Z269 u2 2) u8 8)⟩,⟨(R u7 Z1143 7),(R (R Z5249 u36 36) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u34 34),Z5766,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6580,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4474 u36 36),(R Z7737 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4671,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5553 u93 93) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6182,Z2619,Z2619⟩,⟨Z3644,(R Z7125 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R u91 Z954 91),Z5002,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1924,(R (R (R (R Z5677 u36 36) u56 56) u107 107) u120 120),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6380,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7290 u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7562,(R u71 Z319 71)⟩,⟨Z1184,(R Z5279 u107 107),Z1184,Z1184⟩,⟨Z2204,(R Z5794 u107 107),Z2204,Z2204⟩,⟨Z3121,Z6694,Z3121,Z3121⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4540 u117 117),(R (R Z7766 u28 28) u111 111),(R u12 (R u4 Z564 4) 12)⟩,⟨(R Z1578 u27 27),(R (R Z5389 u90 90) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3390,Z7037,Z3390,Z3390⟩⟩,⟨⟨Z774,(R (R Z4724 u56 56) u120 120),Z774,Z774⟩,⟨(R u98 Z1757 98),(R (R Z5573 u93 93) u117 117),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2651,Z6232,Z2651,Z2651⟩,⟨Z3716,(R Z7164 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z1030,Z5020,Z1030,Z1030⟩,⟨(R u7 Z1981 7),(R (R Z5704 u36 36) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u120 120),Z6432,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R Z4060 u90 90),Z7393,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R Z7446 u28 28),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5055 u56 56) u120 120),Z1095,Z1095⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5728 u117 117),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 Z2956 121),(R Z6496 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4390 u93 93),Z7628,Z387⟩,⟨(R Z1312 u28 28),(R (R Z5311 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2289 u107 107),Z5821,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3206 126),(R Z6898 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z654,(R Z4595 u107 107),Z654,Z654⟩,⟨Z1639,(R Z5511 u93 93),Z1639,Z1639⟩,⟨(R (R Z2503 u110 110) u111 111),Z6107,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3522,Z7070,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z830 1),(R Z4944 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1817 u107 107),Z5615,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2695,(R Z6310 u28 28),Z2695,Z2695⟩,⟨Z3782,Z7204,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4242 u56 56) u120 120),(R Z7491 u28 28),Z194⟩,⟨Z1123,(R Z5225 u93 93),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z5752,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4432,(R Z7693 u28 28),Z440⟩,⟨(R u91 Z1388 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2321,(R Z5849 u117 117),Z2321,Z2321⟩,⟨(R Z3263 u111 111),Z6935,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z690,(R (R Z4640 u56 56) u120 120),Z690,Z690⟩,⟨Z1658,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1658,Z1658⟩,⟨(R Z2584 u34 34),Z6148,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3596,(R Z7097 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z879 20),Z4981,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1888,(R (R Z5654 u36 36) u107 107),Z1888,Z1888⟩,⟨Z2741,Z6354,Z2741,Z2741⟩,⟨Z3854,(R Z7245 u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z288,(R Z4276 u90 90),Z7518,Z288⟩,⟨(R u7 Z1149 7),Z5261,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u34 34),Z5772,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6596,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4483 u36 36),(R (R Z7751 u28 28) u111 111),(R u12 Z497 12)⟩,⟨(R u126 Z1541 126),(R (R Z5373 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z5886,Z2402,Z2402⟩,⟨Z3341,Z6987,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4684 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1741 98),(R (R Z5557 u93 93) u107 107),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2629,Z6192,Z2629,Z2629⟩,⟨Z3661,(R Z7131 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z966 u84 84),Z5006,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u34 34),(R Z5685 u36 36),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2836,(R Z6392 u111 111),Z2836,Z2836⟩,⟨Z3879,Z7296,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4310 u90 90),Z7581,(R u71 Z324 71)⟩,⟨Z1210,Z5285,Z1210,Z1210⟩,⟨Z2212,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2212,Z2212⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6708 u111 111),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,Z4548,(R Z7824 u111 111),Z609⟩,⟨(R u91 Z1586 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2461,Z6052,Z2461,Z2461⟩,⟨Z3443,Z7042,Z3443,Z3443⟩⟩,⟨⟨Z788,(R Z4921 u90 90),Z788,Z788⟩,⟨(R u98 Z1761 98),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2657,Z6248,Z2657,Z2657⟩,⟨Z3737,Z7168,Z3737,Z3737⟩⟩,⟨⟨Z1044,(R (R Z5025 u107 107) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6440 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4072,Z7405,Z4072,Z4072⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37640 ok37640)
