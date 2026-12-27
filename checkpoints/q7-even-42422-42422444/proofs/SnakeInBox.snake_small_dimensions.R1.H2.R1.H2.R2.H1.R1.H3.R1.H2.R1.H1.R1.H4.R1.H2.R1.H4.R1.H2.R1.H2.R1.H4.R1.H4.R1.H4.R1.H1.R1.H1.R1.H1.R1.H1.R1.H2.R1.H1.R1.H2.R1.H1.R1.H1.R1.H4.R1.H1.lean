import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s39332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 7969687071156861091852) (lf 57349)) (node (lf 3422904355) (lf 900814488306286616) (lf 909834889216999492) (lf 3422904355)) (node (lf 7047028807) (lf 12482723892) (lf 7047028807) (lf 7047028807)) (node (lf 991337) (lf 1035940071327039564) (lf 991337) (lf 991337))) (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 7231844334202947633172) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 119852807929880) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1117015860944044084) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 126450951569494) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 918820090991050763) (lf 1044936278686892054) (lf 29139004465171)) (node (lf 12550824083) (lf 9371810766343270563868) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 15435874390) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 101165002874900) (lf 1007725) (lf 1007725))) (node (node (lf 1279038238836817932) (lf 102263910383674) (lf 8560081973902582349860) (lf 1279038238836817932)) (node (lf 106115288670369) (lf 139649520484396) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564909216) (lf 9150503900445091135552) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178773) (lf 101166881923120) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3162443) (lf 8191102043237306908684) (lf 1597573)) (node (lf 3557138469) (lf 125351036878872) (lf 1071984267011932264) (lf 3557138469)) (node (lf 50032947060803) (lf 1116994970222805044) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609034) (lf 9371954907919625748556) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139275) (lf 3441009) (lf 828755799856988180) (lf 139275)) (node (lf 792728653582860428) (lf 1035953265466703896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 119859250413626) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 1144034160576118874) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1008900880973791243) (lf 7305631313796454940698) (lf 1237015)) (node (lf 32439015923739) (lf 1144000075715477532) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 15301689444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529118) (lf 765696606900404250) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128799) (lf 1008918473160097803) (lf 828759099599880230) (lf 4228128799)) (node (lf 15235326147) (lf 8486367059599694495788) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 9150566950839874437184) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244315) (lf 1130512370872401982) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3490133) (lf 909828289194442764) (lf 1220741)) (node (lf 10847144907794593103878) (lf 1008908577555300376) (lf 8781650087062056714310) (lf 10847144907794593103878)) (node (lf 5167996941) (lf 109958276907060) (lf 5167996941) (lf 5167996941)) (node (lf 15906676909) (lf 139646433149012) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 3219847) (lf 7969876226739257507860) (lf 1433759)) (node (lf 11879702699) (lf 85767678754844) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 136352327729216) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 1144039658134257764) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853262868) (lf 125351036878859) (lf 8560027928508030550048) (lf 1261056275853262868)) (node (lf 69823350956091) (lf 1026906484061798428) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 8486403096093294919738) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 1130507970812559392) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966579351) (lf 136347495612427) (lf 8560289140584953397286) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 9150503889449974857772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 918844282260521032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 1130534361910591562) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1638544) (lf 3539291) (lf 8781650055176219508748) (lf 1638544)) (node (lf 90067113590792198824411146) (lf 1117002666804314136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 136347495596084) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 136347495776340) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879587985) (lf 85771235328024) (lf 6493992586751244533782) (lf 11879587985)) (node (lf 401453) (lf 10469851164) (lf 401453) (lf 401453)) (node (lf 53332287332377) (lf 125358016593996) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 1130491476795719692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120409073901723) (lf 14630469643) (lf 999900283084193824) (lf 120409073901723)) (node (lf 1144019871287689374) (lf 1035922479140732972) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 1116994970223198266) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 134702523793446) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 1144050653250650123) (lf 7305793455477668479024) (lf 123708011454623)) (node (lf 56630687883331) (lf 8265123224305089069100) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 981894677043822664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 7969660049559096819724) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 6493974566855176880140) (lf 548869)) (node (lf 12013838499) (lf 981879282806915096) (lf 1071964475802632260) (lf 12013838499)) (node (lf 119310502125765) (lf 688180) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 1008918473160179788) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 3424615) (lf 8560009907512451268628) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 7114244120) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 794703) (lf 1144039658134208564) (lf 794703) (lf 794703)) (node (lf 811091) (lf 1144050653250650198) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 1026906483658555403) (lf 8191210135125922136086) (lf 46732801155093)) (node (lf 11363716796102272647188) (lf 9150485866255372320796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002698) (lf 123159932829786) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230805) (lf 918839882200645643) (lf 972878685588357156) (lf 121506572230805)) (node (lf 1153027620231119024) (lf 8043618180232095678508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 1008911876090396736) (lf 7181475939) (lf 7181475939)) (node (lf 3326229) (lf 972874284790382640) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3342667) (lf 7453250294686092181516) (lf 1335443)) (node (lf 29140078338053) (lf 12482723864) (lf 8781541996272953114686) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 981890277923356724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 9371972922318135263308) (lf 1941613) (lf 1941613))) (node (node (lf 385035) (lf 3391859) (lf 8560081965106489327636) (lf 385035)) (node (lf 1062946280693858444) (lf 94568469331996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 12483117114) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 9150612004428334268512) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1144008871808172043) (lf 6494019610548032061466) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 1035913683047989276) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 136354877866086) (lf 14832853149) (lf 14832853149)) (node (lf 141304358953199) (lf 138001058578458) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6375596059) (lf 1117004867103031372) (lf 909828290939273254) (lf 6375596059)) (node (lf 14161633475) (lf 7527172396562072010796) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 1008911876761583680) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375389) (lf 1130531062570352702) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 1071957875780075532) (lf 11074117765)) (node (lf 15436464295) (lf 105558888153112) (lf 8560289168072744091736) (lf 15436464295)) (node (lf 12249124496039062568972) (lf 981896874993221684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960551) (lf 119853881704532) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 3441021) (lf 8560181044298291658772) (lf 1187857)) (node (lf 11745452199) (lf 1116978477548339228) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 13422477384) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 137998105485324) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 12482723851) (lf 8560036935707285307424) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 1116978477548781596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202833862875) (lf 102261695610938) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249018081) (lf 1130534359092019232) (lf 17249018081) (lf 17249018081))) (node (node (lf 53328528793625) (lf 119853881704459) (lf 7453277332776530870314) (lf 53328528793625)) (node (lf 125907840311491) (lf 1008900880974118956) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1008916274136907848) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522857) (lf 5534689831825006821388) (lf 3522857) (lf 3522857)))) (node (node (node (lf 221195) (lf 3277151) (lf 828744804740546580) (lf 221195)) (node (lf 102816082665643) (lf 1008918473160097816) (lf 102816082665643) (lf 102816082665643)) (node (lf 909391) (lf 125351037157428) (lf 909391) (lf 909391)) (node (lf 909421) (lf 1026940568519524438) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 102258473893899) (lf 828753600967917590) (lf 1812127763)) (node (lf 106114751766673) (lf 7527109337371195686940) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 139651667968076) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360888) (lf 1130500272888872972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539944263818) (lf 15435874315) (lf 7453367399271520305184) (lf 8043618172539944263818)) (node (lf 1581121) (lf 102266124582956) (lf 1581121) (lf 1581121)) (node (lf 6510288929) (lf 900825484362317888) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 1130512369261789222) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454609) (lf 918820090991050776) (lf 8781541988576371720240) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 8412724198492798189612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 8486511190180933402696) (lf 7047274597) (lf 7047274597)) (node (lf 3391803) (lf 5682272791614206427148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 7453205258689818394636) (lf 548875)) (node (lf 15235080355) (lf 1116987273641295896) (lf 1071965575314260038) (lf 15235080355)) (node (lf 14564270279) (lf 15301640244) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129425608) (lf 8486484170782192386124) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 3441003) (lf 7305649324896429572116) (lf 112710479093893)) (node (lf 11068532857727317475340) (lf 1026940568519524376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 630801) (lf 136347495776308) (lf 630801) (lf 630801)) (node (lf 2023669) (lf 9150593986731289870426) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 1144000075715018763) (lf 8191327228716233981974) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 9150503880653881835548) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 136354072559706) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007277) (lf 138001058545686) (lf 2007277) (lf 2007277))) (node (node (lf 720662262378037388) (lf 105560230330379) (lf 7305793448880598712356) (lf 720662262378037388)) (node (lf 1597507) (lf 9371783753541599313964) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1144019866924777536) (lf 15369789603) (lf 15369789603)) (node (lf 3277079) (lf 134703329247300) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8781415867995595816972) (lf 1089541)) (node (lf 125905692565637) (lf 704536) (lf 7969885260326791331908) (lf 125905692565637)) (node (lf 120410282221763) (lf 1116998268757737524) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 1144026463994724428) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 3375481) (lf 909828289731313684) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 112163071557696) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 9371981940512506298464) (lf 991349) (lf 991349))) (node (node (lf 10604437650) (lf 109955995041803) (lf 8191120065332397817882) (lf 10604437650)) (node (lf 102816351084699) (lf 8486484144393913319452) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 139654620758136) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 1130525562596212762) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805829787) (lf 125351037141003) (lf 1071957877524906022) (lf 10805829787)) (node (lf 46734412128323) (lf 900814490588217388) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074085041038983332) (lf 9371981922920320254016) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 1103509465208782916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 8560172032700990390284) (lf 13221798021)) (node (lf 7046832167) (lf 1116998268757737496) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871693) (lf 1117004865827602484) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 123152416637012) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 3359103) (lf 8560262109091584475156) (lf 3288604689)) (node (lf 16040452263) (lf 109961632350236) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 126457259802696) (lf 53332287348809) (lf 53332287348809)) (node (lf 139654621749478) (lf 138000521404464) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 85232590957989897410068490) (lf 13422362635) (lf 7969786161343779700768) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 837764092583641132) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612367) (lf 8265123232001670463546) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162371) (lf 1130511269615927332) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293661) (lf 123152416636939) (lf 855785096081817648) (lf 53330676293661)) (node (lf 125907840311429) (lf 1144008871808499756) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 1144024264971288648) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375405) (lf 6124985642184786214924) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1269899) (lf 3408225) (lf 8559964871516177481748) (lf 1269899)) (node (lf 783720904639398026) (lf 5772050456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1008926169741606964) (lf 6375989319) (lf 6375989319)) (node (lf 860209) (lf 1026943867054456918) (lf 860209) (lf 860209))) (node (node (lf 14161191059) (lf 5771558923) (lf 828759098526138390) (lf 14161191059)) (node (lf 864788446912544912) (lf 7379562406379015110684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103971162662587912732344344) (lf 15301640276) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056315) (lf 1130514566540247052) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236565) (lf 16643981323) (lf 8781695102167609573408) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 11543412780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490649) (lf 8486403099391829803072) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260685) (lf 1130500274902138922) (lf 3260685) (lf 3260685))) (node (node (lf 8265006124671624773776) (lf 1008892084880637976) (lf 8781650074967428808752) (lf 8265006124671624773776)) (node (lf 1035941177416278210) (lf 9371954890327439704108) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8121032807) (lf 1026930673317609544) (lf 8121032807) (lf 8121032807)) (node (lf 3522875) (lf 828744804203675660) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7969732107153134878732) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 5637570584) (lf 1044953873154637912) (lf 1351717)) (node (lf 15638012101) (lf 17046683700) (lf 15638012101) (lf 15638012101)) (node (lf 59930564976683) (lf 8412724216084984234060) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 828753600833699860) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 1026943867054456856) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 109963645616186) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1035947768177016922) (lf 2007219) (lf 2007219))) (node (node (lf 10470203538) (lf 94563771711499) (lf 6125039693076896153626) (lf 10470203538)) (node (lf 1531963) (lf 1026906483659014172) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 15033253984) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 1130534358420930582) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489035404) (lf 1026930672914726923) (lf 8191327236412815376420) (lf 990879889489035404)) (node (lf 5570617411) (lf 864785692227010604) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 8265123235300205346880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424537) (lf 138003608961118) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 8560081960708442816524) (lf 2483200005)) (node (lf 1026915284114751620) (lf 15435874328) (lf 8781560015069509140550) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 109956934729780) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693645) (lf 125351037157460) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 3473785) (lf 1071957876316946452) (lf 1695889)) (node (lf 7449468971) (lf 10469408796) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 123158187999296) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 1035953265735155812) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 5771788299) (lf 1044936278955327514) (lf 18143619768341)) (node (lf 1126002723126591642) (lf 8486511165991677591580) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701911) (lf 9150449853951027707962) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 1130494776672829472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579287) (lf 139646433132555) (lf 7969885243834116915238) (lf 10671579287)) (node (lf 55531042086981) (lf 8043699245025388494892) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 918844280784126024) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 1130531063107223622) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1179780) (lf 3391835) (lf 7969903243938975268876) (lf 1179780)) (node (lf 58826892337187) (lf 109956934729752) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062962225558880396) (lf 123151745450036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773452495) (lf 1117018059967332436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715085) (lf 3473791) (lf 6125012669280108625942) (lf 10805715085)) (node (lf 35737416622125) (lf 119857237147676) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106505241) (lf 13690896460) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693419988264583256) (lf 666609718919331852) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102814874558611) (lf 688139) (lf 882806692772347936) (lf 102814874558611)) (node (lf 140200551866543) (lf 94563771777068) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 9371954898024021098554) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227907) (lf 1130534359360454692) (lf 3227907) (lf 3227907))) (node (node (lf 87046201075363972919820304) (lf 125351439925259) (lf 972878686393663536) (lf 87046201075363972919820304)) (node (lf 1026932878448541828) (lf 1035922479141011500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 109958277021768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 7010429357724455305228) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 7969687075554907602964) (lf 42333143965709)) (node (lf 1417261) (lf 126450682986520) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1144034160575987764) (lf 14966972619) (lf 14966972619)) (node (lf 958547) (lf 1144037459110920278) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 85765396856843) (lf 855785094336987158) (lf 12013756563)) (node (lf 3959857203) (lf 8412580074508629049372) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 17046683732) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007675) (lf 1130491477332590612) (lf 1007675) (lf 1007675))) (node (node (lf 10477894764999764770828) (lf 1008908577555300359) (lf 8560054952304818077732) (lf 10477894764999764770828)) (node (lf 141300197744825) (lf 125355869110316) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 8043699256020504772672) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244303) (lf 1130514568553513002) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 1116978477548142616) (lf 972881985465417790) (lf 2617548835)) (node (lf 1646665) (lf 1035922479409578028) (lf 1646665) (lf 1646665)) (node (lf 860261) (lf 9371981927318366765128) (lf 860261) (lf 860261)) (node (lf 3309887) (lf 7010456379322219577356) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 8191048000041778364428) (lf 90117)) (node (lf 6644129827) (lf 918828887084204056) (lf 972885284000301124) (lf 6644129827)) (node (lf 5973286981) (lf 12885426228) (lf 5973286981) (lf 5973286981)) (node (lf 860233) (lf 112157300260940) (lf 860233) (lf 860233))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 7305631310497920057364) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 123151745466392) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998051014) (lf 1144037459110920244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007715) (lf 1144040757645852758) (lf 1007715) (lf 1007715))) (node (node (lf 46732801122323) (lf 85767544340491) (lf 1071957876451164182) (lf 46732801122323)) (node (lf 102266595197074) (lf 900805693018800156) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909905995) (lf 868438) (lf 52232909905995) (lf 52232909905995)) (node (lf 208915397509228) (lf 138001058529300) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1279039888305586188) (lf 1116994970222804999) (lf 855785095276511268) (lf 1279039888305586188)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691488) (lf 9371864829330008408128) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195157) (lf 1130507971886301232) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3195211) (lf 828755799320117260) (lf 1204363)) (node (lf 6778363941) (lf 126450682724376) (lf 7969885257028256448574) (lf 6778363941)) (node (lf 58829979623499) (lf 900825483422728244) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 8486529206778466173004) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 139271) (lf 3457393) (lf 8781415872393642328084) (lf 139271)) (node (lf 1062946280693907620) (lf 125351439925272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 123157785346106) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 9372063002007264231514) (lf 2056419) (lf 2056419))) (node (node (lf 47830433718291) (lf 1026915279751708683) (lf 7969714100451206758426) (lf 47830433718291)) (node (lf 11585104751532957909034) (lf 981870486714236956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956382669815962) (lf 136354743648356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529086) (lf 765696607303057434) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612447) (lf 1026932871938015243) (lf 855785095410728998) (lf 6375612447)) (node (lf 13624729795) (lf 864785693569187884) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 9371927879724791709760) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277083) (lf 1130514569895690302) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3539285) (lf 972878683977744396) (lf 1351813)) (node (lf 11678310562) (lf 102261695397912) (lf 8781623067663315697738) (lf 11678310562)) (node (lf 42336231399437) (lf 1144024264971190324) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1008926169741606996) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 3375485) (lf 8560172037099036901396) (lf 1695903)) (node (lf 11879702695) (lf 981870486713958428) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 139650862661696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 1117019159479009382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056276323049492) (lf 7113965579) (lf 6494001599448057430048) (lf 1261056276323049492)) (node (lf 69823350956079) (lf 9150611967044938924060) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658228184424664121374) (lf 8043699252721969889338) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067257) (lf 1130512368859136032) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966841503) (lf 139646433148939) (lf 8781650069469870669862) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 9371864818334892130348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 9150503904843137646664) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 1130525566756962392) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13422952580) (lf 3162463) (lf 8781695091172493295628) (lf 13422952580)) (node (lf 90068884478223274941366282) (lf 1144024264971190296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 139646433132596) (lf 647243) (lf 647243)) (node (lf 139654017433774) (lf 139646433312852) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1204243) (lf 94560952975371) (lf 828752501456273430) (lf 1204243)) (node (lf 4362477613) (lf 136349911810076) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 126457528238156) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185273) (lf 1130493675819008012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073868947) (lf 14630871130) (lf 1044936279357980704) (lf 120409073868947)) (node (lf 9371810785588751483038) (lf 94565113954348) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510338137) (lf 1144016568390074426) (lf 6510338137) (lf 6510338137)) (node (lf 3350935) (lf 101166210834470) (lf 3350935) (lf 3350935))) (node (node (lf 106113677893777) (lf 774704900767711256) (lf 8560172052492199690288) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 981879283881033772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 9150566955237920948296) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 8191020978444014092300) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 828750301761896460) (lf 155655)) (node (lf 15235063971) (lf 1008900880973791256) (lf 972886383511928902) (lf 15235063971)) (node (lf 128106595147973) (lf 704564) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1026932871938097228) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479126669) (lf 3457383) (lf 6272631656766815633428) (lf 112710479126669)) (node (lf 11068532859376786292772) (lf 136347495612440) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510190665) (lf 126450951569460) (lf 6510190665) (lf 6510190665)) (node (lf 811059) (lf 8412724223781565628506) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 85769020735499) (lf 8560181045397803286550) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 918820091528314908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002650) (lf 125358956118106) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105589) (lf 1130488178931875862) (lf 2105589) (lf 2105589))) (node (node (lf 121506572230797) (lf 105558888153099) (lf 999900283352629284) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 8412553061706957799468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 1035933474257272896) (lf 7181492323) (lf 7181492323)) (node (lf 3162391) (lf 1130525564072607792) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3457357) (lf 7969759128750899150860) (lf 1597587)) (node (lf 55528894341157) (lf 13422362648) (lf 8191327250706466537534) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1008911876090232884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893035) (lf 9150621000632472748108) (lf 893035) (lf 893035))) (node (node (lf 385055) (lf 3424627) (lf 855785094202769428) (lf 385055)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 136351925076026) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 9371972933313251541088) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044749778950) (lf 425995) (lf 7010528444612839030810) (lf 10256777031044749778950)) (node (lf 105015911276715) (lf 1116978477548617756) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 139653412798566) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953183) (lf 1130507970409906202) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228112407) (lf 1144026463994478603) (lf 972878685722574886) (lf 4228112407)) (node (lf 15235375299) (lf 900814489246040108) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 9150593972437638709312) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440925) (lf 1103512763341062206) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 7453340366678639755276) (lf 13221601413)) (node (lf 126455515504802) (lf 981890277923356696) (lf 8781695132953935151192) (lf 126455515504802)) (node (lf 130305886871749) (lf 1008918473160097844) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735147) (lf 1117012562409111636) (lf 8523735147) (lf 8523735147))) (node (node (lf 2214731789) (lf 3473789) (lf 7969903248337021779988) (lf 2214731789)) (node (lf 12819226795) (lf 1144000075715215388) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 119860189937736) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114800375) (lf 137999045009434) (lf 17114800375) (lf 17114800375))) (node (node (lf 85231410240267290920763402) (lf 12483387450) (lf 828759099197227040) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 1144000075715657756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195679) (lf 1116994970223018042) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018049) (lf 1130496975964553252) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342732825) (lf 1117012562409111563) (lf 7969786166841337839658) (lf 35736342732825)) (node (lf 125907840344261) (lf 1026915279752036396) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 1026930672914825288) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195179) (lf 5682263784414951669772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 352267) (lf 3318163) (lf 7305586274501646270484) (lf 352267)) (node (lf 102815948431523) (lf 1026932871938015256) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 7114244148) (lf 5302214727) (lf 5302214727)) (node (lf 909417) (lf 1035947767908483158) (lf 909417) (lf 909417))) (node (node (lf 10134659219) (lf 112155286503435) (lf 7305658333195195957270) (lf 10134659219)) (node (lf 864788446912544912) (lf 8043618171436002656284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287234073) (lf 704596) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445854497302812229816) (lf 134702523580428) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618171440365453450) (lf 868359) (lf 7969903254934091546656) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 105564659515436) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 8043681241621995257920) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178765) (lf 1130514568285077542) (lf 3178765) (lf 3178765))) (node (node (lf 864779649745649808) (lf 85767544340504) (lf 8191327243009885143088) (lf 864779649745649808)) (node (lf 113812943986883) (lf 8486511174787770613804) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121032807) (lf 1008916274808094792) (lf 8121032807) (lf 8121032807)) (node (lf 3440955) (lf 6051207673089068548108) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 7969714092754625363980) (lf 286739)) (node (lf 12013887651) (lf 426008) (lf 972888582535184458) (lf 12013887651)) (node (lf 15638012103) (lf 15435874356) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 981896876067078220) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835717) (lf 3457387) (lf 7969732111551181389844) (lf 112711552835717)) (node (lf 11068532859376786243596) (lf 119853881704472) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 794697) (lf 139646433312820) (lf 794697) (lf 794697)) (node (lf 2056437) (lf 9371954915616207143002) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 94561490010123) (lf 8560262110191096102934) (lf 83418980840614172431630340)) (node (lf 2031801) (lf 85767679016988) (lf 2031801) (lf 2031801)) (node (lf 122610245066955) (lf 139652607492186) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007261) (lf 1130507970141470742) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489084564) (lf 1116998268757737483) (lf 8560172045895129923620) (lf 990879889489084564)) (node (lf 4765294659) (lf 7379562415175108132908) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 981890277923536960) (lf 15504007331) (lf 15504007331)) (node (lf 3293463) (lf 134703463465030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 828759097855049740) (lf 1409392645)) (node (lf 94569074278532) (lf 14630469656) (lf 8560181070686570725444) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1144019866924613684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893029) (lf 9372062994310682837068) (lf 893029) (lf 893029))) (node (node (lf 1187979) (lf 3408249) (lf 972878684514615316) (lf 1187979)) (node (lf 7449485359) (lf 8412490002516081475612) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 12885590080) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958565) (lf 1117015860944126048) (lf 958565) (lf 958565))) (node (node (lf 1237138) (lf 112155286732811) (lf 8781415875692177211418) (lf 1237138)) (node (lf 1126004372998078634) (lf 9150566931048665137180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 864793388808405050) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310388959) (lf 1130531060154433562) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805829783) (lf 7114227723) (lf 7305766428382346068006) (lf 10805829783)) (node (lf 46734412161093) (lf 9371846803936382615596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1116998268758081600) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 1130514570432561222) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3277145) (lf 7453376395475658784780) (lf 188423)) (node (lf 7046832165) (lf 1144019866924613656) (lf 7046832165) (lf 7046832165)) (node (lf 130305886822541) (lf 1144026463994478644) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 1117015860944044116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 270353) (lf 3383707) (lf 8781623037976501747732) (lf 270353)) (node (lf 16040583343) (lf 112160655638556) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 13422641224) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 138001460928574) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769747) (lf 13690830855) (lf 8560081971703559094304) (lf 87421711769747)) (node (lf 140200686117051) (lf 900814488306352172) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612319) (lf 981886980462428218) (lf 140202699612319) (lf 140202699612319)) (node (lf 3187075) (lf 1130514568150859812) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 1117015860944044039) (lf 882806693846089776) (lf 53330676293657)) (node (lf 1026932878649893058) (lf 981879282807259180) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805726941383) (lf 1008916274136924232) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391789) (lf 6272559594774731063308) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1400971) (lf 3440993) (lf 828747003763834900) (lf 1400971)) (node (lf 837765199746654346) (lf 119852807913496) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1026940568519524404) (lf 7449731143) (lf 7449731143)) (node (lf 1657385143260479536) (lf 1035951066443415638) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10403111059) (lf 123151744958475) (lf 7231916392896497319958) (lf 10403111059)) (node (lf 105564995960976) (lf 864776895999770652) (lf 105564995960976) (lf 105564995960976)) (node (lf 103972048137830297584074776) (lf 15435874388) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 1130525561656688652) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 864793387331960843) (lf 828753601907441700) (lf 18143888236557)) (node (lf 175926222913568) (lf 11543429164) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179297) (lf 900825485704495168) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 1130507971483648042) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453079184) (lf 1026906483658555416) (lf 8781695110963702595632) (lf 1008911880453079184)) (node (lf 126457260597442) (lf 8486529189186280128556) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274569) (lf 9150611991234194735176) (lf 7047274569) (lf 7047274569)) (node (lf 3162431) (lf 7453160222693544607756) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 8560027917512914272268) (lf 1138821)) (node (lf 3557072931) (lf 5771788312) (lf 1071975470918910040) (lf 3557072931)) (node (lf 15638143177) (lf 900822184887795764) (lf 15638143177) (lf 15638143177)) (node (lf 61030076801099) (lf 8486511192379956658252) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046280383705464964) (lf 3309935) (lf 7231871355800711905300) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 1035951066443415576) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 112162668904506) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 9150621008329054142554) (lf 2056439) (lf 2056439))) (node (node (lf 10000416900) (lf 981879282806915079) (lf 6272613645666841002010) (lf 10000416900)) (node (lf 34638576115755) (lf 1035913683047972892) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029675210) (lf 136354475212896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826975227967) (lf 1130491477735243802) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302559) (lf 109958276907019) (lf 8781623046772594769956) (lf 1302559)) (node (lf 13356277955) (lf 8043645201829859950636) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 8412697187890150195264) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522841) (lf 134705745166440) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 855785093665898508) (lf 4630683653)) (node (lf 125355869642884) (lf 868376) (lf 8560262136579375169606) (lf 125355869642884)) (node (lf 981897982089117834) (lf 981894675969933364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 126450683002964) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 3506553) (lf 7969849205141493235732) (lf 1302667)) (node (lf 4228243495) (lf 900805692213329948) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 125357211287616) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 9150621013826612281444) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346069) (lf 119852807651339) (lf 6125057710773940551712) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 1008892085552283676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 9371810782835944980538) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 1130496975696117792) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819095707) (lf 123151745466379) (lf 8191246172719034187814) (lf 12819095707)) (node (lf 46734412128261) (lf 8265060173910305767468) (lf 46734412128261) (lf 46734412128261)) (node (lf 56631493189671) (lf 8265060189303468556360) (lf 56631493189671) (lf 56631493189671)) (node (lf 3326241) (lf 1130534361642156102) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13422952580) (lf 3440987) (lf 8191264172823892541452) (lf 13422952580)) (node (lf 58827831877675) (lf 1008916274136809496) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 125351037141044) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 1144039658134208596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456909) (lf 3506559) (lf 6125039690877872898070) (lf 11879456909)) (node (lf 401455) (lf 123155772080156) (lf 401455) (lf 401455)) (node (lf 66526426882073) (lf 13690912844) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988130267224) (lf 1130484879725854732) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120407060603027) (lf 1138772) (lf 891813892027105312) (lf 120407060603027)) (node (lf 140200551866527) (lf 981879282806980652) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 9150611983537613340730) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3252619) (lf 1130496976098770982) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919787536) (lf 1144039658134208523) (lf 999900284157935664) (lf 87046201075363972919787536)) (node (lf 1026932878649892996) (lf 94565114232876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 1117002666804428872) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42333143932933) (lf 3375461) (lf 8559982885914686996500) (lf 42333143932933)) (node (lf 26941055131685) (lf 7114227736) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1026943867054456884) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 1035953265466703958) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 85771235524636) (lf 891813891356016662) (lf 14161240211)) (node (lf 3557187619) (lf 8486367050803601473564) (lf 3557187619) (lf 3557187619)) (node (lf 15034163400) (lf 14630469718) (lf 15034163400) (lf 15034163400)) (node (lf 2089211) (lf 1130493676355878932) (lf 2089211) (lf 2089211))) (node (node (lf 10477894764999764770828) (lf 1026922976333217803) (lf 828759099465662500) (lf 10477894764999764770828)) (node (lf 106115691323553) (lf 126455380754476) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 8265060184905422045248) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260687) (lf 1130525563669954602) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 1144000075715018776) (lf 999903583229689918) (lf 2885984291)) (node (lf 4899528773) (lf 1116987273641803820) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 1144024264971468872) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 7231817308207136849932) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 8781343810401557757964) (lf 155653)) (node (lf 11208532131) (lf 94563637493784) (lf 999906881764573252) (lf 11208532131)) (node (lf 7047028805) (lf 13422362676) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 1117004865827668044) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098442) (lf 3539301) (lf 7453205263087864905748) (lf 81000834017453136398098442)) (node (lf 59926672416781) (lf 125351037157400) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231113) (lf 125351439925300) (lf 5302231113) (lf 5302231113)) (node (lf 1007699) (lf 136347495776342) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 85771235786780) (lf 7305766419586253045782) (lf 29139004497941)) (node (lf 1387172460461703204) (lf 900805693153017884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 16643981398) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105595) (lf 1130507970007253012) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397525) (lf 1144016568389681163) (lf 882806693040783396) (lf 88521223397525)) (node (lf 141300197630113) (lf 7379535393577343860780) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 105558888316992) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 1130512369932877872) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3244363) (lf 7010528436916257636364) (lf 1335435)) (node (lf 3557072901) (lf 136347495333912) (lf 8191246185913173721150) (lf 3557072901)) (node (lf 58829979639883) (lf 918839882200645684) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 1026932872340865100) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 253969) (lf 3482023) (lf 828759098391920660) (lf 253969)) (node (lf 1062946280693907596) (lf 136347495776280) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 125356808634426) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8486529217773582450784) (lf 2056403) (lf 2056403))) (node (node (lf 47830836387863) (lf 94565113888779) (lf 6272640667264605274138) (lf 47830836387863)) (node (lf 11585104751532957909018) (lf 1008892084881113116) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 139653278580836) (lf 15101305051) (lf 15101305051)) (node (lf 14093884496544902398014) (lf 1130496975293464602) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080595991) (lf 112157300195339) (lf 882806693175001126) (lf 2080595991)) (node (lf 14161600707) (lf 9150449846254446313516) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 8412724209487914467392) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293467) (lf 1130522266477199422) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1613957) (lf 3359063) (lf 999900281742016524) (lf 1613957)) (node (lf 126455515504802) (lf 900825483422728216) (lf 8560289160376162697290) (lf 126455515504802)) (node (lf 7315497029) (lf 112155823800372) (lf 7315497029) (lf 7315497029)) (node (lf 130307430383788) (lf 1026940568519524436) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695919) (lf 3391869) (lf 7969885233938512265236) (lf 1695919)) (node (lf 12819243183) (lf 1026906483658752028) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 112163608428616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 9372063008604333998182) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 136347495333899) (lf 828753601639006240) (lf 1269787)) (node (lf 69823350956063) (lf 9371972895929856196636) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424395685918) (lf 9150503897146556252218) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249067233) (lf 1130514567882424352) (lf 17249067233) (lf 17249067233))) (node (node (lf 8191210140627843104918) (lf 1008926169741606923) (lf 8781695105466144456742) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 94563772039212) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726957799) (lf 109956934828104) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408169) (lf 1130534363252768862) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138699) (lf 3211615) (lf 6051207677487115059220) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 112155823800344) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 647239) (lf 119852807929908) (lf 647239) (lf 647239)) (node (lf 1144045712428351662) (lf 1144050653250650196) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1543675923) (lf 9328558104) (lf 7969732112650693017622) (lf 1543675923)) (node (lf 532529) (lf 139648446742556) (lf 532529) (lf 532529)) (node (lf 48933972287513) (lf 13691076684) (lf 48933972287513) (lf 48933972287513)) (node (lf 136904835801273) (lf 1130494775330652172) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6862900449933387776138) (lf 15033171979) (lf 7969849211738563002400) (lf 6862900449933387776138)) (node (lf 1144019871287591070) (lf 1116987273641361452) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690018337) (lf 9372062984415078187066) (lf 53332690018337) (lf 53332690018337)) (node (lf 3482023) (lf 138001058676774) (lf 3482023) (lf 3482023))) (node (node (lf 123705863938193) (lf 10469212184) (lf 7969885249331675054128) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 9150566939844758159404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274597) (lf 9371927884122838220872) (lf 7047274597) (lf 7047274597)) (node (lf 3522869) (lf 8559955859918876213260) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 7231844329804901122060) (lf 155659)) (node (lf 11476983971) (lf 1026915279751708696) (lf 999907981276201030) (lf 11476983971)) (node (lf 13490512069) (lf 14630469684) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093924) (lf 1035940071327055948) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 3359083) (lf 6493992585651732906004) (lf 112711552868493)) (node (lf 90673421184014633310388236) (lf 139646433148952) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630857) (lf 1117019159478976564) (lf 630857) (lf 630857)) (node (lf 679987) (lf 8486511200076538052698) (lf 679987) (lf 679987))) (node (node (lf 46732801122309) (lf 1116978477548142599) (lf 8781541974282720559126) (lf 46732801122309)) (node (lf 1573049) (lf 8043699236229295472668) (lf 1573049) (lf 1573049)) (node (lf 12765696389844702937114) (lf 126458467762266) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105581) (lf 1130493676490096662) (lf 2105581) (lf 2105581))) (node (node (lf 88521223348365) (lf 1008911876090232843) (lf 1044936279626416164) (lf 88521223348365)) (node (lf 1153027620231053472) (lf 837764095804915756) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504023779) (lf 105560230494272) (lf 15504023779) (lf 15504023779)) (node (lf 3211543) (lf 1130534360165761072) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3490125) (lf 8191120057635816423436) (lf 1597603)) (node (lf 55528357404677) (lf 13690830872) (lf 8560262132181328658494) (lf 55528357404677)) (node (lf 113813212455107) (lf 1035933474257109044) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742821) (lf 9371981929517390020684) (lf 7315742821) (lf 7315742821))) (node (node (lf 647199) (lf 3506547) (lf 882806691967041556) (lf 647199)) (node (lf 3288719403) (lf 7527046286976412385308) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 139650460008506) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 1035951066711900256) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 1138740) (lf 7305676349792728727578) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 8265123215508996046876) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 16643981418) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953151) (lf 1130512368456482842) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6375596055) (lf 5772050443) (lf 999900283486847014) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 8043681230626878980140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 9371954901322555981888) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473693) (lf 1130534361105285182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 7305793435686459179020) (lf 11074183301)) (node (lf 3288653861) (lf 1026926274868150296) (lf 8781695136252470034526) (lf 3288653861)) (node (lf 112713566560397) (lf 1035940071326974004) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 1144034160575987796) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 3506557) (lf 8560199058696801173524) (lf 3288473613)) (node (lf 16040452267) (lf 102265050841116) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 123158724870216) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 137999716098084) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 12885426187) (lf 7231916398394055458848) (lf 85232590831888008332066826)) (node (lf 11732696719070832476190) (lf 9372062967922403770396) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862863) (lf 1008908577555529786) (lf 140202833862863) (lf 140202833862863)) (node (lf 17248821441) (lf 134702523777060) (lf 17248821441) (lf 17248821441))) (node (node (lf 53328528777241) (lf 1144034160575987723) (lf 8560081977201117233194) (lf 53328528777241)) (node (lf 112713432342661) (lf 94565114216492) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288167) (lf 109958277005384) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244331) (lf 5903624713299868942348) (lf 3244331) (lf 3244331)))) (node (node (node (lf 614411) (lf 3342687) (lf 7969669061156398088212) (lf 614411)) (node (lf 102816082649251) (lf 112157300195352) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 136347495612468) (lf 6375989323) (lf 6375989323)) (node (lf 7449944113) (lf 119853881704534) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403094675) (lf 5637341195) (lf 7969741119849947774998) (lf 10403094675)) (node (lf 105564995961004) (lf 837755299711893532) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769369) (lf 14630469716) (lf 66526963769369) (lf 66526963769369)) (node (lf 9187586568371679461560) (lf 1130507969470382092) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618172539877081226) (lf 868363) (lf 8191264183819008819232) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 109962706092076) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212121) (lf 8265042170506912530496) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 1130525563401519142) (lf 3195149) (lf 3195149))) (node (node (lf 1008894837821505680) (lf 85767678558232) (lf 8560262124484747264048) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 1008900881645305900) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274569) (lf 9150593976835685220424) (lf 7047274569) (lf 7047274569)) (node (lf 3473723) (lf 6272568601973985820684) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 828752500785184780) (lf 548883)) (node (lf 15235113123) (lf 109955995041816) (lf 1071967774337515594) (lf 15235113123)) (node (lf 128107668906181) (lf 868404) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080077512) (lf 9150566957436944203852) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112711552966797) (lf 3506539) (lf 8191093040436098662420) (lf 112711552966797)) (node (lf 97318390292645) (lf 1117012562409111576) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644405983100600336) (lf 1144050653250650164) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2007267) (lf 1026940568922259546) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 11543085067) (lf 8781623039076013375510) (lf 85771907383428)) (node (lf 16644571321) (lf 981870486714220572) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 125359358771296) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941725) (lf 1130514567211335702) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489084556) (lf 1144019866924613643) (lf 7969885242734605287460) (lf 990879889489084556)) (node (lf 5033730115) (lf 7527136367765052981292) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 1116998268757917760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326231) (lf 138002266783818) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 7453277316283856453644) (lf 2483134469)) (node (lf 125355869642914) (lf 15033171992) (lf 8560262135479863541828) (lf 125355869642914)) (node (lf 927853687049044106) (lf 918844280247222324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893005) (lf 119852807929940) (lf 893005) (lf 893005))) (node (node (lf 1302673) (lf 3424633) (lf 999900282278887444) (lf 1302673)) (node (lf 3154468903) (lf 774704904928591900) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 12885606464) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958549) (lf 1144037459111002208) (lf 958549) (lf 958549))) (node (node (lf 1294487) (lf 5637570571) (lf 882806692369694746) (lf 1294487)) (node (lf 1126004372998078618) (lf 9371927859933582409756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 8043645209526441345082) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310257855) (lf 1130534358689366042) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819112095) (lf 136347495596039) (lf 8560145025396877279270) (lf 12819112095)) (node (lf 55530505183301) (lf 918828887621337132) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 1144019866924957760) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211553) (lf 1130525565549002822) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3342681) (lf 8191246158425383026700) (lf 319495)) (node (lf 162734700625956) (lf 918844280247222296) (lf 162734700625956) (lf 162734700625956)) (node (lf 1062970472097464516) (lf 5772050484) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076833839) (lf 1144037459110920276) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 401425) (lf 3408255) (lf 8560289130689348747284) (lf 401425)) (node (lf 8781505959783715651750) (lf 10469670940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348761) (lf 136352864600136) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 138002266234954) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008792731) (lf 13690830859) (lf 8781442900588476366880) (lf 102815008792731)) (node (lf 140200686117039) (lf 918828887084269612) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479630) (lf 9371927876426256826426) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195139) (lf 1103500666968145956) (lf 3195139) (lf 3195139))) (node (node (lf 87045020344130017658339344) (lf 1117015860944044043) (lf 891813893100847152) (lf 87045020344130017658339344)) (node (lf 918844288368394372) (lf 1008900880974135340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 1026930672914841672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 6493920523659648335884) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1663115) (lf 3490145) (lf 7231817312605183361044) (lf 1663115)) (node (lf 837764100167843978) (lf 123151745450008) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 119853881704500) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 123152416637014) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 7113736203) (lf 7305703369191469744150) (lf 12013723795)) (node (lf 105564995944592) (lf 864776896133988380) (lf 105564995944592) (lf 105564995944592)) (node (lf 103972048137830297449857048) (lf 868436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007723) (lf 1130534357749841932) (lf 1007723) (lf 1007723))) (node (node (lf 15944730714125) (lf 918836583665713163) (lf 828755800930730020) (lf 15944730714125)) (node (lf 106115691389105) (lf 119858310889516) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 9371846814931498893376) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162383) (lf 1130511270018580522) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453062800) (lf 1035913683047514136) (lf 882809992917844030) (lf 1008911880453062800)) (node (lf 126457663258823) (lf 1026915280154820652) (lf 126457663258823) (lf 126457663258823)) (node (lf 8121032805) (lf 1035937872572366920) (lf 8121032805) (lf 8121032805)) (node (lf 3244351) (lf 6272586616372495335436) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 828753600296828940) (lf 1204357)) (node (lf 29140078338083) (lf 119852807651352) (lf 1044957171689521246) (lf 29140078338083)) (node (lf 1044953874296258756) (lf 1008908577555300404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076604459) (lf 1008918473831350348) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 3375473) (lf 7969741118750436147220) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1117015860944044056) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 12482936890) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 9371981937213971415130) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 981879282806915083) (lf 828750302701420570) (lf 85771907383428)) (node (lf 34638576115739) (lf 85769021194268) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675162) (lf 139653010145376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826975096895) (lf 1130493676758532122) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214846491) (lf 981896874993221643) (lf 8781695104366632828964) (lf 2214846491)) (node (lf 13624713411) (lf 8265006130714777223212) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 8486484164185122619456) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 138004682702958) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 882806691430170636) (lf 4630814725)) (node (lf 6912532515) (lf 16643981336) (lf 8781623065464292442182) (lf 6912532515)) (node (lf 1679437) (lf 1008916274136809524) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7114244180) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 3539321) (lf 7305793440084505690132) (lf 1433739)) (node (lf 7449468967) (lf 918820090991247388) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 126456722931776) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 9371981942711529554020) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 123151745187851) (lf 6493992592248802672672) (lf 48930482233367)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 7527172404258653405242) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099733975230) (lf 1130500274231050272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579355) (lf 123154631229526) (lf 8191327237512327004198) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 8412634126500250615852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 8412634141893413404744) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211559) (lf 1130525565817438282) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13422952580) (lf 3473755) (lf 8560199054298754662412) (lf 13422952580)) (node (lf 58827831894059) (lf 1026930672914726936) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 126450682986548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630414) (lf 126450951569492) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1319057) (lf 3539327) (lf 828750302432985110) (lf 1319057)) (node (lf 4362477615) (lf 125354795368476) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332425) (lf 119860458373196) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956300009) (lf 693631316683603980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120409073885339) (lf 704523) (lf 909828290536620064) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1008900880973856812) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144037465621381278) (lf 1035930175990972474) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260675) (lf 1130500274633703462) (lf 3260675) (lf 3260675))) (node (node (lf 106113677910173) (lf 136347495776267) (lf 1044936280431722544) (lf 106113677910173)) (node (lf 1630279) (lf 1116987273641639980) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1144024264971305032) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 6051252713483388846100) (lf 42334217805837)) (node (lf 26941055131661) (lf 136347495596056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1035951066443415604) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 125351439925334) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 10469212171) (lf 972878684648833046) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 864776897476165660) (lf 3557187603) (lf 3557187603)) (node (lf 16644833497) (lf 15033172054) (lf 16644833497) (lf 16644833497)) (node (lf 2056411) (lf 1130496974890811412) (lf 2056411) (lf 2056411))) (node (node (lf 1279039888305635348) (lf 102261695397895) (lf 7231916400593078714404) (lf 1279039888305635348)) (node (lf 141300197744817) (lf 11543593004) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005191840) (lf 8412634137495366893632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293455) (lf 1130534359763107882) (lf 3293455) (lf 3293455))) (node (node (lf 3422855203) (lf 94561490010136) (lf 1071961177267748926) (lf 3422855203)) (node (lf 48933166964805) (lf 1144008871808679980) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 981896874993287244) (lf 8121032805) (lf 8121032805)) (node (lf 3375425) (lf 7305604284502109274124) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 6272613637970259607564) (lf 286725)) (node (lf 11476967587) (lf 94563771711512) (lf 1044942878038360132) (lf 11476967587)) (node (lf 7047159881) (lf 13690830900) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 981896874993303628) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017453136196747268) (lf 3408231) (lf 7969714097152671875092) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 126450683002904) (lf 59926403915789) (lf 59926403915789)) (node (lf 647245) (lf 1117018059967332404) (lf 647245) (lf 647245)) (node (lf 1007667) (lf 139646433312854) (lf 1007667) (lf 1007667))) (node (node (lf 46731190542357) (lf 1008892084880637963) (lf 7969849206241004863510) (lf 46731190542357)) (node (lf 1387172460461703188) (lf 8412616103305648078876) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 17046683734) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056429) (lf 1130525562193559572) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397517) (lf 918839882200645639) (lf 891813892295540772) (lf 88521223397517)) (node (lf 869299194036617376) (lf 7527109346167288709164) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 981890277923520576) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 1130514568956166192) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3293515) (lf 7305676342096147333132) (lf 1597579)) (node (lf 6778429477) (lf 139646432870424) (lf 8560181067388035842110) (lf 6778429477)) (node (lf 58829979607107) (lf 105558753935412) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 9150611993433217990732) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647185) (lf 3359091) (lf 7969786154746709934100) (lf 647185)) (node (lf 1062944631225090188) (lf 774704901304713244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119860928987282) (lf 126456320278586) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056371) (lf 1026943867457142880) (lf 2056371) (lf 2056371))) (node (node (lf 10256524826167014998022) (lf 1116987273641295879) (lf 828753601236353050) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 1026906483659030556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 15435907174) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544365527102) (lf 1130500273828397082) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112411) (lf 1117004865827602439) (lf 891813892429758502) (lf 4228112411)) (node (lf 15235342531) (lf 9371810775139363586092) (lf 15235342531) (lf 15235342531)) (node (lf 128108474179749) (lf 8486511185782886891584) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326235) (lf 1130525565012131902) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 1044936278015803404) (lf 10000375941)) (node (lf 15436406946) (lf 918839882200645656) (lf 8781695125257353756746) (lf 15436406946)) (node (lf 5167947789) (lf 112155958018100) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 1035947767908483156) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318986) (lf 3416479) (lf 8191246162823429537812) (lf 927837191354318986)) (node (lf 16040468655) (lf 1035913683047710748) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 13422461000) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 1144050653250650218) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 139646432870411) (lf 7969741125347505913888) (lf 50031738724379)) (node (lf 69823216705583) (lf 1035913683316555804) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 981886979388637242) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249067201) (lf 1130525562998865952) (lf 17249067201) (lf 17249067201))) (node (node (lf 1318945) (lf 1026940568519524363) (lf 828759099868315690) (lf 1318945)) (node (lf 125907571876035) (lf 981879282807242796) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 981894675970031688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457321) (lf 1130534363923857512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 106507) (lf 3244383) (lf 6493929535256949604372) (lf 106507)) (node (lf 90068884532267569981440010) (lf 981896874993221656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778319) (lf 123151745466420) (lf 778319) (lf 778319)) (node (lf 1144045712428351662) (lf 1008926169741606998) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812111379) (lf 1138712) (lf 8781388851895389683734) (lf 1812111379)) (node (lf 106114751783085) (lf 7084387479601361141788) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 136353133035596) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812360920) (lf 1130496974353940492) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043492070650799079562) (lf 15033524320) (lf 8191210140623480274976) (lf 8043492070650799079562)) (node (lf 1144019321196232862) (lf 1144008871808237612) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510338081) (lf 7527172407557188288576) (lf 6510338081) (lf 6510338081)) (node (lf 3514795) (lf 1130507971215212582) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454621) (lf 900805692213133336) (lf 8560181059691454447664) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 9371927868729675431980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 8412724213885960978504) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 8781316788803793485836) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 7305631306099873546252) (lf 286731)) (node (lf 12013854883) (lf 1035922479140667416) (lf 1044943977549987910) (lf 12013854883)) (node (lf 128107668906183) (lf 15033172020) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 1117004865827684428) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 3391851) (lf 828752501322055700) (lf 95118293049477)) (node (lf 11068532859376786292748) (lf 1008926169741606936) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 794701) (lf 1144040757645852724) (lf 794701) (lf 794701)) (node (lf 111830139851395718072385586) (lf 1008926170412744794) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 1116978477548142603) (lf 7969903249436533407766) (lf 83417800140907063963435012)) (node (lf 16644571321) (lf 918820093004709916) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 14630600794) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105565) (lf 1130496975025029142) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 1026926274868150283) (lf 1071957877390688292) (lf 121506840682637)) (node (lf 1153027619828400288) (lf 9150422824656682041388) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789635) (lf 1116998268757901376) (lf 15369789635) (lf 15369789635)) (node (lf 3227927) (lf 138001461477438) (lf 3227927) (lf 3227927)))) (node (node (node (lf 873787397950750852) (lf 3178833) (lf 8560054939110678544396) (lf 873787397950750852)) (node (lf 125905692565667) (lf 688152) (lf 8781695118660283990078) (lf 125905692565667)) (node (lf 120410416455883) (lf 105560230330420) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 1117004865827848268) (lf 7315742797) (lf 7315742797))) (node (node (lf 647215) (lf 3252619) (lf 891813891221798932) (lf 647215)) (node (lf 3288719399) (lf 774704903452196892) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 109964048269376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 9150621011627589025888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10604437650) (lf 105557411659787) (lf 7453250302382673575962) (lf 10604437650)) (node (lf 105015911211163) (lf 8412697168098940895260) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 17046683754) (lf 14832738461) (lf 14832738461)) (node (lf 141304358887615) (lf 1130514567479771162) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375858207) (lf 123154631229524) (lf 1044936279760633894) (lf 6375858207)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 9150620994035402981440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490077) (lf 1130514570298343492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 7453367388276404027404) (lf 13221666949)) (node (lf 7046750245) (lf 1035933474257109016) (lf 7046750245) (lf 7046750245)) (node (lf 121509793849485) (lf 112157300195380) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 1026943867054456916) (lf 7449927727) (lf 7449927727))) (node (node (lf 139277) (lf 3539325) (lf 8191327227616722354196) (lf 139277)) (node (lf 12819226791) (lf 105563585773596) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 125357748158536) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 138000118751274) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897477251082) (lf 13422362631) (lf 7305703374689027883040) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 11543150636) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862815) (lf 1116994970223034426) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564758855778496) (lf 1130507971080994852) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 35736342732817) (lf 1026943867054456843) (lf 1044936280029069354) (lf 35736342732817)) (node (lf 125907571875973) (lf 1116987273641623596) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608413863) (lf 1117002666804412488) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309867) (lf 6051198665889813790732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155211) (lf 3375457) (lf 8191029990041315360788) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1144026463994478616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 139646433148980) (lf 7449731147) (lf 7449731147)) (node (lf 909361) (lf 1117012562409111638) (lf 909361) (lf 909361))) (node (node (lf 12013707411) (lf 9328820248) (lf 6494019608349008805910) (lf 12013707411)) (node (lf 97318457409680) (lf 9150422815860589019164) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426767385) (lf 15033172052) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854496202495295672) (lf 1130512367516958732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286173) (lf 1138794) (lf 8191327234213792120864) (lf 1286173)) (node (lf 175926223028256) (lf 112161729380396) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212065) (lf 8412616123096857378880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244301) (lf 1130534359494672422) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079196) (lf 981870486713761816) (lf 8781623053369664536624) (lf 1008911880453079196)) (node (lf 113263121064130) (lf 9150593961442522431532) (lf 113263121064130) (lf 113263121064130)) (node (lf 860263) (lf 8486529204579442917448) (lf 860263) (lf 860263)) (node (lf 3506491) (lf 6493929530858903093260) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 7453223273088327909388) (lf 548899)) (node (lf 8338730055520019054755) (lf 112155286732824) (lf 999917876880851032) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 16643981364) (lf 14564270277) (lf 14564270277)) (node (lf 61030211084363) (lf 9371927886321861476428) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 6346382602072256233604) (lf 3539307) (lf 8560027921910960783380) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1144034160575987736) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 105565599039546) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 9371972930014716657754) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 918828887084204043) (lf 8781695096670051434518) (lf 85771907383428)) (node (lf 16644571321) (lf 1008892084881096732) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 126458870415456) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058959936815324) (lf 1130525562327777302) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 990878240020267148) (lf 109956800512011) (lf 8560181053094384680996) (lf 990878240020267148)) (node (lf 5033746499) (lf 864785692092792876) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1144019866924793920) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 134704671424600) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 7969786150348663422988) (lf 4630618117)) (node (lf 125355399856260) (lf 15301640216) (lf 8781695121958818873412) (lf 125355399856260)) (node (lf 981897982156300426) (lf 109956800512052) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 892973) (lf 123151745466452) (lf 892973) (lf 892973))) (node (node (lf 1433745) (lf 3449251) (lf 1044936278552674324) (lf 1433745)) (node (lf 4228243499) (lf 9150359765465805717532) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 119859653066816) (lf 52232775721031) (lf 52232775721031)) (node (lf 958517) (lf 9372063005305799114848) (lf 958517) (lf 958517))) (node (node (lf 10604437650) (lf 9328820276) (lf 972878684917268506) (lf 10604437650)) (node (lf 1126004372998013082) (lf 8412724189696705167388) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034719) (lf 864793390150582330) (lf 53332690034719) (lf 53332690034719)) (node (lf 140203773386943) (lf 1130493677161185312) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966595743) (lf 136347495596043) (lf 8781505954281794551846) (lf 14966595743)) (node (lf 55531042054213) (lf 918828887755554860) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 9372062987713613070400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244321) (lf 1103509465343000646) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3359067) (lf 8560181039900245147660) (lf 581639)) (node (lf 1400875) (lf 109956800512024) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 119852807913524) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110621361574202983892762670) (lf 125351439925332) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187981) (lf 3441023) (lf 8781695095570539806740) (lf 1187981)) (node (lf 1450033) (lf 10469687324) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 139651399532616) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583272) (lf 1103463281961631756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120407194837147) (lf 13691347020) (lf 855785095008075808) (lf 120407194837147)) (node (lf 140200686117023) (lf 94563637559340) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008928926708908190) (lf 9150593969139103825978) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 1103509463061299236) (lf 3219847) (lf 3219847))) (node (node (lf 87046200935750735069642768) (lf 1144037459110920203) (lf 909828291610361904) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 1026915279752052780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 1035937872303800392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 828743704692031500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155085) (lf 3514795) (lf 7305604288900155785236) (lf 1155085)) (node (lf 837765199679471754) (lf 125351037141016) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198023) (lf 1117012562409111604) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 1117015860944044118) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 136347495104523) (lf 7969786155846221561878) (lf 14161207443)) (node (lf 1466419) (lf 8043645193033766928412) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 16643981396) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007707) (lf 1130488178797658132) (lf 1007707) (lf 1007707))) (node (node (lf 18143888187405) (lf 102260353220619) (lf 7969759141945038684196) (lf 18143888187405)) (node (lf 106115691389089) (lf 123156845821996) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 918839882871832640) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 1130512369530224682) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 85769020735512) (lf 891817192172601406) (lf 1335331)) (node (lf 126457663250626) (lf 9150611975841031946284) (lf 126457663250626) (lf 126457663250626)) (node (lf 7047258185) (lf 9150620998433449492552) (lf 7047258185) (lf 7047258185)) (node (lf 3277119) (lf 828747003226963980) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7453232280287582666764) (lf 1335429)) (node (lf 55528894275619) (lf 123151745187864) (lf 1071978769453793374) (lf 55528894275619)) (node (lf 1663051) (lf 102261695397940) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 9150593979034708475980) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046286980775231620) (lf 3408241) (lf 6494019607249497178132) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1144037459110920216) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 12482953274) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1117012562409242714) (lf 2023635) (lf 2023635))) (node (node (lf 10470203524) (lf 981879286095626284) (lf 7231844337501482516506) (lf 10470203524)) (node (lf 34638576050203) (lf 1116978477548601372) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 126459138850916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826438225983) (lf 1130494776270176282) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 981896878281670732) (lf 828755801064947750) (lf 2214846487)) (node (lf 14161584323) (lf 8412580083304722071596) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 981890278997311552) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 1130511271360757822) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3473749) (lf 891813890684928012) (lf 1155205)) (node (lf 6912598055) (lf 17046683672) (lf 8560289158177139441734) (lf 6912598055)) (node (lf 5167996997) (lf 1026930672914726964) (lf 5167996997) (lf 5167996997)) (node (lf 15906676941) (lf 136347495612500) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 3187075) (lf 7453367392674450538516) (lf 1695883)) (node (lf 7449600047) (lf 85767544537116) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907527) (lf 12885770304) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523817079) (lf 1117018059967381604) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233365) (lf 123154631229492) (lf 828752502127362080) (lf 48930482233365)) (node (lf 35738356244527) (lf 9371954881531346681884) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664186958) (lf 8412616119798322495546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099197104318) (lf 138001058627616) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819095703) (lf 7114244107) (lf 8781623047872106397734) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 918828889097732140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 8486421118188385828936) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227943) (lf 1130531063375659082) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1638532) (lf 3490139) (lf 8781559983183671934988) (lf 1638532)) (node (lf 58827831861283) (lf 109958276907032) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062970472097415308) (lf 7114227764) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139654017630382) (lf 1144040757645852756) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1450129) (lf 85763786211339) (lf 6272631657866327261206) (lf 1450129)) (node (lf 4362477613) (lf 126454307012636) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 123158993305676) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 1130488178260787212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102815008776339) (lf 1138774) (lf 972878685319921696) (lf 102815008776339)) (node (lf 1144019871287689390) (lf 1026915279751774252) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144036915530023070) (lf 9371981919621785370682) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293443) (lf 101166210785318) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954589) (lf 139646433312779) (lf 1071957878195994672) (lf 123705863954589)) (node (lf 56630687899719) (lf 1144008871808516140) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 8412697192288196706376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 7453151215494289850380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 828750302298767380) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 139646433132568) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 123152416636980) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 1144039658134208598) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 864776894657298443) (lf 999900282413105174) (lf 1220629)) (node (lf 12550824099) (lf 9150449837458353291292) (lf 12550824099) (lf 12550824099)) (node (lf 16644776136) (lf 15301640278) (lf 16644776136) (lf 16644776136)) (node (lf 2056379) (lf 134702523645972) (lf 2056379) (lf 2056379))) (node (node (lf 1279039888305635340) (lf 102261695397899) (lf 7969786163542802956324) (lf 1279039888305635340)) (node (lf 141300197744801) (lf 136350985551916) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 918839884214009920) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326223) (lf 134702523875376) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 11543085080) (lf 891820490707484740) (lf 2886000675)) (node (lf 5973286983) (lf 9372062976718496792620) (lf 5973286983) (lf 5973286983)) (node (lf 8121032777) (lf 1008918473160163404) (lf 8121032777) (lf 8121032777)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4db61cb84c107d14dae37e86fb0abd4da60148276a6cf079c2ad53658dfa11bc2398f8725923e1299dc07126754d8e0208058a6c33c241215355a6aa02c29afc8af0f1d4d763c788af0ef14d563bd92bd024d4d3e034806b1e494d2e3298b608f1722fc3c5533f859e090a99bc0b51e13007c02c47a391321e8a3abc6ff0df60dd41af423b84764cc49a24753830e4d1a11dc23b01764d2a11dcef504764d5c9a78f4901960b1403387070ea63df415393552696070c0df81bb1f8a3c6479a81730eae04e4784475780a64cdc99f875701620ad41218f6ea69708ec9ab82c50dfe1bec9a54f099e120134966535584764d5c16286ff0df64d549a5d34b06c54d5677a823b26ae4d3c7a4802926663cd40b987531efa1c1c15382051ede0ad402a802d01964cfc03386fd0186070c0df843b1f8a3c647e0933701d214149aa535b91821e7a3a9cef504764d5c9a78f4901964cfc162806704f21bfc37e86fb052a09dc7ac8029005a00d49998f3502e601fc3b587530f3a4d6c1b180c3038606fc21d8fc51e323f04074850502994d6e11d934b26af1c1c37f82a5055201cc1659356a6b30aa49abc20704ed205645f8814a6ab053405893538f3e4d464608776a69f06d437f86fb058a0dec1b1423b84763e729a4c7b303ad1d5e07480530ead4d1e37f86fd123701c40b4475b8e0a1bfc37d835f06ce0b141c7423b8dfe1bec48d823b1f1a0dd41b180b505d508ee9a08f7d047609ec7ac827d268e3bd23abc7750eee1de43a987570eb61ecc3cf878f03ae05342998128a68f012499cc0d700b14cce0dd931a8f8303ac09747918f2222643e0491f8f6a1e0e4608782847708ec37f86fb12360d9a11dc23b268e4d2248dd333059e0b147b78f8d049a08d47ac423b8dfa247c48d823b26823df405a81c3037e06ec0da8fc51e323cd407493391f824b247dd84c117a54d3646988a6a6931bf437d81c3037e06ec7e28f191e6a14147e092c926923eea9a5c3751f394d262608bdea6831bfc955c07326811f0e03a92aa8ec31d843e153478e121c140e181b51f8a14ec29a857f17a94d1601f8058a6872354447c8c7111d4cee37f86fd26754d06165827284774cfc7a493411f3908d611a801f04754d0637f86fb06ee0d7a99fc19b0dfe1bf40ce819f1e6a3c6499ec071267703cc0b653399e6a3d2499c933700d21bfc37e850517c62e2412e814d0f3e1d5c3bb80d301614ce60b7817102e63c2477a8047012d4cde37e847108da4cd67dd92c91f814cce998932900b14cc637f86fb265f02d405b8366a65b0b3c995c2050485228e33987658eca228a994c7070d461a4c02180450b5d4c9e35f872324bf497c36a532587360fca991c021005a08ca990c6c5263f1c8c3b4c8d10ed24c764618702a6371bfc37e930180e205b21b0c47d0abd0d7e1b080c106bd4b9698087e68423083c10886ae917714bc97246d9895e210436c87678ece22ea98cc1cd0ad54c5e045845ea62b051c0be53138d7e4c0a3eec8c70fb94c4635a8499095d4c3e36483df09854c36062855ca61720141b75309a55e00ba439c56b0d6a1264439883d095d4c1e0e9836ea60b20ec4638870a6071bcc392530191a61f6a958c3070fbf1c0c95887dea5ff1ac436c48ab91561a3a97ec7ab107b22dc41e485790ae234c3d452fb8df61b2c39d52f990724bde4698856a5eb215c46988b0a5e7079c2c1484591a62112978c6ff066a0cdc17f8270a5df1eac976c8b70fbd4bae014802b0b294ba6297808b03ca0652973c215059a09c2972c1e301160652971c6a30d2a49ea970c2cb04dd4b7e1648270a5bb126c25083bd0032202c45f8750a5b722d445b8872a5b31d0c37452d7803a00ac1ea52d58412081c19c52d3866a0ce40398207059609c2968c47d253d4b3e1a98334a59b037c02c52cb8836017a93fc3a324fd4b2603a8477074610ea711ce230bca17d47154e239c4e17ac71146ef8e921bba19cc6ff06714b1e05a80b90aad1fce45f87f2a58b1bec3a38716a58702e406181ec80b7037402d52c180120014000846507fe12ec1f18129257f206c95ec8990f214aee0e08136a57302fc01752b78c664ad635985a125671c0c43f92b1916e2322957c20904161aba956c47707dd4aae23c843aa5531b2c2aa52a78dce1b341fb52a581ba06cc0f552a38902031a950c0f1094d431e295845aa0df433c83784bb218d4a7e0db8556a53b1d2c377529b8d9a1bb294cc02b02394a5e06e81b303d94a5606e8058a527037420b805a90c722fc431529181d6045a0fac52b08bd07be0fa80b503dd4a3e27b86eea51b1ae4377528b8d721b2c37552898c2a183c36686eb0e0a1aba943c0df00b94a1620c805ca50703841c082f2a5030b1c332527f80ea11dc2194559836e07ac0f6874d0ade1c5a2aac5590186155293ec70306da231446387fea4f714bc38b52798dee108c31792778a1249d6381885724e7234c4615271859a09ca937c6f70c5e108c312526d8d621b5c2ce88b310fb231c43e526b8dee18f4934c28b24cf1c0c3eb88a51195499635286970c86498e2958716a4c31bdc211850ea4bf22c492ec8d311a1496e35886c309b61b6292cc0fb02cd495e1688242a4ab1ac436c86810609092e10682c90495494e37b8533093a1422928c2e30c6e0a2a36ac6b10da9493e24684931c3d) (ReplayFast.packedGroup 6 0x4e5aa1bcf6d1f8a1a8c34d86ff1f6a17842df8d5ca7db0b049f654358c3649ca7d6c66f1f0508ee11d8faca86719bc7b8543181720bca6acc7090df61c1437f857f1ab23d125c1c27d170550be1698662a85b1bfc03982cd04ee00b437e847b087550ae16686628eff1dfc05854299e2e141478a53359f8a141499a5427915e1d6299ac6fd2669509637e8fa11f4e4b242828fa2a7434e842828f7aa84702d406082eea76305a49d88f34a8430c74939541fa8223e9c0da8f46a8031beca004427856e0c7c00a801702a2109c133541d89824e5a9bad3751f7611ac7e0541b9f4e070478947758eea02c25c1c36b063e2e0aa0cd40305623dca25fc4bf057a0afc7b344bf9ede0aec7d644bd897e12f493954178dfa1bec7b98f790e3e141474e4d598ace3562a0ac61d1aa5504e0608662a82306dc0e18f409153231c454868ea81f1bf465b4d338a7634caa06c39b07a9502e3258d2aa8130c7c1a453a9818603049d453c1818202ec37f81f703fe4f02a03cf7d27c23d62a02c7090e0a01ac0368f3b274213042bf85671375500e15b82ad1f0550062ea8666a7ff1bf437d86ff1a260d0465053fd91321fda9fdc0c105e54fe69af87a0a7ef4ef469b5351803202c49a887548f9f21ac3e740eb81d64aea9fad3f51e694f8610393e0a7eb0c7c7be53f381d64fba407c8af101d4fc610382a4a7df06cc098481f8ff6207a9f6c06f0dfe0a5c13953eb858e198a9bed37d01614fa61038232a7cf23049f2c77701614d4e18f80b126a6052a9f1cf71063e3e0a1a3c073068d4f8637f8073052a09d29efc31f04c14f7624e85330a154f6e2998eaa9e0f030478353d380d609829e8c6b127a54f3616282a2a78f4c6c0768198a73b0b7c1b9538586820db2999c7070dfe0aa41539329858209da1a3c6ff068d3cfe46a8f29918e1fa2786d35f0f6d3c1e05a82f29def0384179496b906e1fec3b947fd809a046a3f3c06f01b60a749c24421916a20021a3c20d059209da112c225020a042458e422594f6042c4fb4169a73a071c384933302d2064c77b821ba78e2b820b4c7050fce4ef49df833d273a071c1c693330e121bf437f8071043606f40b4819901b64ca210dc7e70ffa4ccc9ce821b279a3c1c09c8a3a84371bec69783470dfa343c99d81c7043608940de8f3f1e2d089638293bd277e0cf40e393d10719086e37e8d0f12da1bec697896b267601c438293bd277e0cf41c687090dfe3c3460a821b044a08845be82e71e5205a498d8199012a00ac071829719ca10e47878f1504c610843e7801910d61d7a794d33b0df63ca29ecc29d05dd4f5e1618242a7ab1b5c9e5c7031166231c46247c7914a1f1a9ced39d2666037499453c7982a042c67a53299476016402193291a42305467a822702123bea9cec96f26661f9c9de93bf067a1c2437e87050dfe0e3478d80df00b24e6600e803f033205aa9c9c0ed25b64c6a79fc5351e7e34629b3c8990ef54cce3f393bd277e0cf4382804100b2037c06e838ca5b702d49b14fa581d604ca79fc7090e0a15fa794c0c3037a3c5c38f86631e311b66358849b09ce1b623b3c76710813c46161932a91634b6c2b547fd8dfe32a23f3c6ff19521bc43f38219273a30523f3c7e70df61bfc3fe88b11e2206ec1b382cb197e0dd43788707054630545be86b705f208849c94f11997e0dd478882d327313c4637e8d0f0df634bc37f836703864f2c79848b18fce1ff465f86fb0dfe28ec7888f29266606ec9e68f3f06ce03149b347e79f1e305476993c70df634bc34986a30de21c1c17c83250fce234c3ed88b1060a0c1c10c82271a4216ac2f193d31a5a1b9451d813b1f494f4e35f86d6a7334e6479353d180e21bf437f816d02d21c24014801d01da08cc14e8198a79f235442cc8c710b14f3637e8d0f0df634bc9e5c53b1a051ff63788c1505f20c943f388d30ffa4f26172836c916b22dc45a477d8efa02c29e3cf2b26763c4a788cf1126763ca29e2c84b10ee236a41dc8c710754cce09c8f2926663c0a9e1c6b705f20c1a9e0c2771ee54ef61b486ff277a32a29dfc6ff1a6e4ef637d8d2f068232fa9ddc1e707191c9636385390e494ee617c8304a76f3e8c2378faca76b01c437f827504e600a4060931aa76706c43a9533b83724cea9d8cf250c3a3cba9d7c6fb0902198a9d6c1bb06cd4eae06b937aa7531bec331533381da4cca77ccef927523b6c0b88edea75305dc0b98ef69df33be478d81751dc14e7635b939ca74f02e4331412f837e04ba9d2c6fb0cbd4e8e1bb80dd03d54e7617c9392a71f4e749c78ee6a597010c96553a18dfa3de49648f76a73f07fc2df82408f7f22bc3df539d850209f47a54f37849a3cda9cdc1bf02694e66337823aa72f014c058935d02594e5606a80b0a7270c149728324a723234c3f353678dfa1bec79493671f314e3e13d8ee2a71b1bec697864d1a4d4d9e9b39346a7173dac2df8fb28edb23043b652738d1e1c0c93988a6a7131da439253138d621da49895387a4ba21ea9a6c59d0d1e4d3443d53858092025a9c1c8c10f954e0623e936aa6ff06740b980b101024df63ba88bf0ed54dee037803f012d357e37f86fb1abe192c6ae53798e124dde01f8041032d4dd623784731f651d8e40f80b10ec61dfa9b9c77901614dc61c980b107ca1de49b7c8af10313da602a80571ed1)) (q (ReplayFast.packedGroup 6 0x4dfa09bc7090df61c1c37f814900e64fb41608277003e3b2c09b8f2b1e5e3c7c79a8edf01be031c76a9381283a503c798845b1e66110438f85b71c593b560a481371d963cd478f8f2f27da1c24351869b0e0e178479685bf08b64e8209bcecb0dfe052403982c104ee3b5411d8137283a19ac7d441378292095c76a944f27c23d3c01a8f6700aa3b2c9db8fa300d212fc37f8073058209dc0fb8fa1072e04dc78980e9034a00643aa88c10eee033c0584ed59d961bfc0a48073058209dc00f93ed04ae3b541ee938101be031ca07941d26fa3efc3358fc0a6fb1c1c384845b26fa4e369d086492719507606f801f282b104c02e540f81be0fb402e537d8dfa50e499a83609e2b037c7844ed59d9612fc0a493ed0e121bf4351869b0e0e4dd42f0813726fa14c422d940f1daa3c547e0938b1de234346938ce3019e3b2424e9278a81f1c1c38493ed08b601cc16086ff04e609e413b869b0d4617847b481f704ae35666ac93ed04ae1bec9d08eef281e51429d0c6fd27423432777c6fb0b7e3bbca07c44119ca194c67453a19a4e108c6714d5980d23c64a1c94071f7603a46ac537d829201cc1608ecb01be3f0e24180c69e2f0c7438d927295cb1bec37f8acd95ca2b341a08ace826f1bfc0a48073058204dc13b4ecb82924fac05c86ff00e60b0478482769ab30e5c01a8441019e020c4abc019284e1dba1b0c44119b904de0148136863700d422080cf04cb4df404141498d461a6c37f826506364ec40d394591f463d9c7b9823b270218742f08fa128ca16fc0a48d5c86370c6c795947b1e2d0c6ea3d945884cb4d3c37e86fb06364ec44ab8ecb04ca3e8c11d861d1f1e0d846ac855f1e170f74a12948a9ab311f46ac436181be0e04a0a81ea84cb1bf437d86ff063e09947e08cad0e3e0d847de426587ba0c7c37e86fb0dfe328465485050c3a09947e24ecb92ae0c6c9d8869b0d461bfc2f08ecb1f463d9c7d0823b01be16fc30e943728c93b2e34d831b0d4617844ab93b10dfe0c7c7658fc12716329a765c95706364ec44cf936b063e1bf437f8ca1063e02e434d86a30bc21c2438386ff1952329c30e84231ede3eec64d85b908b611547e3803f2509267e18f940f0a0a52247e2495786364ec437e86fb1ee63de47be850307ba0d843c7c6fd0df63dec9d0871f1a25140e7be8ecf0dfa1a8c34d86f10df61bfc7bb85e128da329c6868d2b1a4e0c74283871b28c10c6e09a87090e0e0b1c3c781691e563cbc79280df063611fc063806f12ae51aa18dcf0b02d2187c30c8ecb0dfa1bc437d86ff28f63cb479884c11a0e327c67d871d0636140a3c7c135291e1e3c1ee847f27020b1c38486fd0e0e037c063806f08b63f0c7d19425133e3bb27e1c6ff063e252a3c7d469269e1bf4a3d878f1f463e847d3948d1e251e3ea3d93eb0dfe0c7c3c7940f28523f0c7d98fbd0982327a7e1c7090e0e1bfca1485051f6a32a464f84230976326c7e1845b08aa00fc949478f88c23da438487050afe503ca14878f01d23ecc7de94832839503e37e940e8f1f118437f850528523d1c07480d3194602c43bb8779118222bc3cf878f02960734093548f858e1c2437e87071ef2037ca47847f018e01bc4b7896312af116c2118956a91f3c3c37e947b1eee3deca46c4c10a0a33eaa45cfa71e821c2437e87050afe159c7474d558e121c146aa54379aba051c5a39415a6f201629f3c31f0df61bfc9f3861d1ac61c7ca1b53e78e121c147e285051aab15fc6aa4d5989060f749f38fa31f7a3f0418f871f1ab14f9e38287090afe1184a34948b1f4e3db47e28f47282a015406993e70401522e37e85051aaa3d0411d85670c3a3a3a6aac6fd0dfe0c7c6aa8d510ace3d22a44c61d286d521e0989485803a4a52a41c0d31e8952060698f40a82f3df4351869b1eee1784a36941680c70114031547f807e4ce2a34d469056e0ad47b35469a8d23dca7cccf950a0a3e62a3ec2c705e51e1e44c8786a8f712049f5547989023b32a3bc46108d650047d054759e6a19bc793547386d60752a37d46f1e3150667c38f710c3a3e32281c50324e5500ea0194191ee151c60359396a8df1874787546d9efa16fc7ad546b8e121bf4383807100de01d476f845b133e3cbaa34c2bb1eb5519e01493d6a6d301c49b4816c9e2f06ac0d78f1726763cc2a32cf6704761bf4351869b0bc23e842df8e98a81f1bfc65053ffa7fe503a9b2d3651f19518e3378f7ca86750cc7be4d558dfa1bec37f831f0e3e3552a30c61b0c2e49caa0ac6fd0dfe3ed47bd8fc525920c7ca0a8fbc933f11044cf545f9e1a076aa2ec5391cd9516e0278116a8b3069c0d48fa690472304411545780e60b04063443780ea10daa2ac0e103d9514e3258e8ea8a33d6c9f68ee4a89f3bb49f68f72a6bb02c49ae8128a89b036ca23544b8dfa10ee03a843a9abf1bec37f8d5f0c9a358aa24c61d1951511e16180c6a8733df49f68ef484031e7c3e58823040150061689400a7d71bec9f5426584ca157a766c6fb28853b260d380692871099623e84811f75080e05c80c505dd080618f82b7034e01a437886fb0dfe141c213861d0856099c4c082651ac610f431e801303f6080c10082790e36052c0b7807d24e63b247668049013d5116240944385a2198aa20c0c50abd50fe15882bb1eb950f637e86fb287712042af543981d2) (q (ReplayFast.packedGroup 6 0x3f12100c121026e08047c3866f1f810c762b381d88403048409b8201090a07143de831c92fb186c30b8c971e2e330a3dec7bd0cde3dba3dec66f0dfa1bec2af80730dfe031413982990e3709347ac41c5824204dc382838d0e1215fc0e2866f1e9107161b5866f0dfa07147e244858e0a0e34a1f81a700d21bf437d8f5d26ca3e346a18f8b063a00fc06b855f00aa11f47c28503072e16fc3bc88af103201741fc83e4863b1bf437d944104cf01cc38386ff26b209ca130c54301624d9c4344201824204dca1f81a700d20b543de8d5d063a01bc06b80c708c211f47b49463063e267c3bb88c10f3e1f2c130801303fe05441008f6e84c3035c01f806f0e121c1c130826704f2187404d8455250a19c47e3431d824204dc382838d0f7a1c2438386ff054a065418e8485024204dc382838d0f7a1c240ca831d063e1c1c1528b891aba1bf437d855f03fe0154a1f81a700d2118438d88c10eee140a38dc31f00d21f2c100826104fa3bd218ec707054a1bf437886fb0dfe3df47678f3b1dce0dac0b98af715562b9c5808afd0a0e18c418e871b28691ef6a1f86fd0df61bfca0c8f5d1ee24f8c9b28f8d12fa358c6a9871f04023e2c46087bd27024e7c7c241378e0e048409b8073059a1bfc1398277040e0aa400f9338970b09347a94b838e121bf437d87050dfe3cf47c585050afe159c6cc8d5106823a4a09bc6fb026e030ca09414f8242053a242cf3917063b9209bc121287e069c03481371ed63de402a81ff063e3b7c1b08f791f0e1c2438386ff054a3bc413e80cd04c21f2c46087770162116c2328b871f6612142238b85081a3eba76fcf79063e3e1c37e86fb0e0a0e347a2836b287634ce37e86ff1a6a1bec69d8d331f793b563bd80b09abb1c14090838d28fe1e3a6accf8b1a8714149ff478f8e121c1c37f82a5032a1e3c18f8d43171214147a38b831de52e2637e86ff1a6a2e241b5827d1dc1350e37e86ff1e7a3ba47c581730a0a2baa3c7c6fd1ee23b9c79d8f7b02e60dac2828af6826f048409b8f5b063e1e3c1b08f5d1eb61c2438386ff054a116c772844104fa2e1a3c7c1371eb60c7c0908f5d0dfa1bec38286ff071a3ce41b58d350a0a50ec7b64137824204dca1e878e933f118c9ca478f829e0d8601f9294829f1c2438382a508b6053c18f83610e0e0a9437e86ff1dd23bcc2828b89271e12fe021929486c31bf437f8441170e350c13e85051f15053e37e8ee71ef614141b04137824250fc37e86fb0e0a0e3409b943b01ae01540d3806906360c7c0ff85030eee23043cf87cb04c209e49bd84bf02de053c0a580e92851140e23180b101aa034c79e44bf81ae1c249bd87c103250c6e38287090afe1bf47b88f3b1ef60dac0e2c5050ace366209bc70502420e3438486fd0df61c1c22d819528761c1c15287090dfa1c1437f857f026e0c7c281850515d6350c6a88d35171201f40e88ee0826f1c14384857f1ee23b9c79d8f7b08820dac2b38d7a82431bfc09b80bb0182066c0908f2b1e5e3c7c036805505764ea49d88f3527c24fb4139846f1e3a3b7c13c831a824304dc06080bb0dfe04843c78f67038a3dcc9f082771e9e50741278fa8838b04dc3c781211ece3e8c6ac823b0c3a267c34d81c5282206dc9db84bf27820154034819b018602d405d87090d461c1ca4080b10eee23043e5826304f2357401f809b282a11542ec8e23873610341f84d5d9f461c243838eed08b606542208173161d07160e28f8f07020c324cfc1b303823c2a3c7c121026e030405d86ff1ab21e3c7e0899f1ef209dca0e866b1f7d267e7e086fb0dfe0c7c656864b19511e3e37f8137018202ec3c78277005a1c249f693e10d36356409080c30d261a8c382870708b650742ec85ab07e21044373938d1dea3f1c2208e228f1f04dc4cf878e95a718749fb499f836e2b4c4cf478f9ab204841ee8137018202ec37f878f04ae4fb413b83dd0d461a6ca0e85d926f91e3e3c7831f1ab91e3e3c78f7c9abb1bf437f8ca91942187499a4d558a0a35526acd3a9026d2b4e05a9344933f1c24383845b032a267c18f8148933f3cec5698ee68a071bfc7798f4702e6110457441498dfa1bfc6548ca10846326a090c069026e066c0618f6927d64dd425f81491f463d9c11d8fa127820e5c2df81211e2603a4281861d1ee6513c9f08f4f006a00643aa88c10eee205c058936d0196507a281c69b1ece030c9f5823b1f4216fc35185e10e121bfca328d5d0a0a051c7d38b47036e4b6c0c941219ece030c9f5823b1f4216fc34d86a30bc21c2437e81210366506c7a0850528ca18747b9944f27da05cc0ca8b3082931a6c09b80c327d61a8c2f086fb02923f049c5940b1a4d052609b80c327d612fc0cd8ed5133e06dc0a493ed1ab21bfc2818ecb863e51226acc69b0d4617849ba80690e121bf438386ff1ede3c647dd8f4927ea03a40698ca91942329c9cb84230b720f7c64d8fc71932106422a41498d361a8c2f093751ed21c24383845b032a05246ac8ee51e722b4e220817315a53566383870908b63bbc9d041498dfe3bd40a48441063e326a4cfc69b1daa04dc06193eb0d4617847b480c101761c2438386ff133e3b2c9f6827304ee116c13c81f71ab13b5609b80c327d6030405d86ff036607049f38ecb1e2a09da765d4171ef505260349439280e3d2422080cf006a) (ReplayFast.packedGroup 6 0x233c38148c9919a1c0a462c8c50e0522b64658702914f2324381468f915a1a3a3afc8a70d1d00663af80188ebb1d7400c47598eb200623aac75500311d463a8801895db0c7c0d382b706912bae026811495cf1adc9dc4ae58dee4f72392c6f30e492b4e0da93a2955701cc973499f80e64b7a4c0c07325c125f635c92d88ddf1ae437749798d724a6a468c6b9253910ce03a8432813f01bc04f409b80de026a2d5c6bb0b5510d603a8434887301d421c427780e609da137c07304dd09c6039827084e701cc139427580e609d23a0c6fb0e811cfe37d873e8e771bec39d43358dfe0cd239cc6fb0e711cf637d873c8dcf1ae4373451d8dfa147228fc6fd0a3d148637e85208a371bf428d409980de026204bc06f012d0276037809c8b531aec2d445b18d7616c22d6c6bb0b5916be35d85ae8dd31ae437446ed8d721bb2375c6b90dd50cee37f833a866f1bfc19b43338dfe0cca461c07124b1059e038816682cb01c40b2416b80e205aa291c6fd0a4508ee039823a90530e8c956481980864a1a3fcc04525251fde3a287168feb18fc38b47d78fc21f2e45287d68f7b190c151479f8366521a3cec64308a91e3e02381148ef70634023811e8ef306dc2b981ec8eef15cc0f74753a6be1fd2378c1b70ab91a4e961855c8c3f21ac3fc41c58e1e0e220b6c53917a505a63fd8828829f010c96641498ed604de45f879c8163053c7ca80b1029e3e3a058c0b1028a053c0b48705038a0e240a481b10ea61c24383845b026d05260a480b0829f02c403886fd0dfe053c0d8948502d918660148242829f1c140e2838d061905269c9814f0e12016499c80b50291140e0728139024d12f615380db05e50c6e014933726350b5605a805884771bfc99441c58dfa1bfc0588071038a06c40b6801d047504de09b93fe8477038402c41c581624b340a7c04100e21c2437e86ff273105260cc9346826f108c0a48cb08243089c93640b182420d1c05893b1029e0b449958f2705a23c749d282530b923cca058c1c5024202c409b8f8301ba0d1c7b98fa30e121c1c25f80591e9e0a8c020803f26f2011413d8f051dda0b547cf41c5863602c409081c5097a140c11d8f9c8a070b449ff93af1f3112f606e87090e0a018402c937903de07ac18b84f7084f06dc2bc41c58162037409081c50e0a0e240308059003e109c34986a30d361c1418982470c121b9c20885d6884f048405880dd00b2007c92b4321840a495a18dc0b102420d1c0e280dd1ef23dc43848707097e01641518041007e4de40228efd1dce4e3c7ba82d588ba05d42218aac838b02c40908137868e1c1c0708f11026e071211dc2d51f29071607082c305dd02c618d8fa302420d1c9a7814f047651dc7a0819d1f0603441a39403038a3e8402b80b10ef622644348f731da61c1438486fd0de21bfc76684810afe3e9c2828567291635442a086190c3e0c8425e431b8e0a053c1c68121068e1bec37f831b1f0e3d147bc836b063e34ec69b8d3328f2192c7e0431b8242053c382838d068e109ca19831f0a060c6c02c86fd0df6121605a80b90abd0c6e18d8d55063e3e2c7a3836b0909140e38486fd0e0e1bfc020803f26f2011477c845d15d62bb42118ae8884f04840e282d1029e1c141c681a7068e500c9a786fb1d9a02e4240878f06361ef45c1803f0a061ddc3bc88c1115e1e7c3e58819084e197c1a381c50f7a16cc2e487f707f201723fbc46307ca19c47dc47e9808a01620a7c14f02411ef638287090afe1bfc02b8f771f6a3d0c18f856712f1071623f9400829f3c4406f82c3068e1c1c1778137a68a0a9a090c14f026e048478f8f27097e093478e414f826e04840a781c528e91c6e0399270829f048409b8f2b0e0a0e347938f1b06d63cc478d8f2f02d21c2437e87050e0e15fc2b38d99084635eca3f845a826f048409b814f1ece3e0c25f824d1e9d053e09b81211f46053c11dcfad0475053e7b381c5029d186e16686668403010c02e41c589021beca09936a829f3d040ce80691f06034402a82af1f4e11b4058877b113221a428286470e0a3b4c38486fd0de21bec37f857f2916159c6a88e930a821b1c39188d111aa234c46388c30fd2053c19182f918e1053e30c870282931bec0a4834119d104de0908137038a08040a742d58dfe0c7c569420184020b52283c50724e50b5630d866f05aa06dc351869b0dfe50649f180dd1302031c6af847d0bc1186e30d8f8c829f0714090814f1ed63e1c25f8b84829f04840e2814f06c201cc38386ff04ce02dc25f82a91e1209d230dc4bf0e35080603986ff01ba12fc02c801f007e4ccc13a414f838a0d840a781c5826e048437d8705071a07147c38fc11e8a0dac3fb93be838b080406080bb0e0a04841c681370dfe071429881c10c3609cc13382990f7a3ce479b8f3c8f7b1ef41b5871b277e1bec3fbc64b19851c6e38d8f6e8f7b4ffc28386fb0dfe3b447c687bd277a49e43fb864b19591fde9ff86fb028e0d04572809519d11ef69ff85070de21bec37f897d277d186e382838d287e1bfc3de861b1e763b2c7a4461ba7fe141c0d380690de21bec37f836b01a24efc212946f00a602c43bd88990fee267c30e861b0c2e3b3c7648c9719861b1ca10499f834e50247be47bd8dfe50649f193f6838b1c14090838d038a3562242c6fd0dfe34d469b85050c3a)))) (q (q (ReplayFast.packedGroup 6 0x502e07280e91f95502607c9300a6bb014c9ae53f9834a052c9fc8128a80f07ec13f93d2a80b1d1439c5403817202dc39b8662813f16bc31f8641013d50060dc80f302614ea623b93a8a7ff06ec19782cb06b94fee1978980a7ef188c9fac33d04ae0cca9f6c85f11b62174446864b0c4219f439042f5853e036c04d42ed85ea02dc17653eba5da20029f3c52f012a06629f1c6010bf2321a9f0c48125014f7e2f786729f8b0cf47e253dd8b0e16729e0c499099212ba9dec49927794d362c3934ca77f15ac43a88daa77b132439284af107a235a08fc74b0e2d046608f801d02314ee63258722a76f18cc98e53b185960d929d7c6b511594eb62408664a7530e8c1f853a58f6206029d1c87711214e86184868b0b3d0f6e35b88ac87a70f4c01083daa73f225c3ec9250a733012c2269395873a0f529c9c6e70d3a16aa9c7c84111914e3629a856aa717126441d84aca6cf18ac9b3538986820c9a9c0c06700d64b729bfc15d032d4df6318931d10da18929bdc74d0af14dd641e84aca6db22b44468626a6d721b43e847eb8fd64bb49e153678c9618929b2c1e707154d66294935382ba14729a7c2f7060d4d262c8802ea68f14d4286534580d201b47dd849b2673216c99ac83d095d4cce1658362a6532034418532791664bfa989c8b5095e19fc97f52e78cfa166a971c5910b1e00ba970c4df095a0ebc22f52df83ca077c06352dd85c60a3a96dc10b03014b66266928aa5a7223445652cf867a0dba956c7030cf64bfa953d31d05f24e44194529da7961b5294dc2f906514a661038270a52701b40358fbea51f22d4448528ba7964bfa942c06900ce07440bf527195ca49667e0885a9f8b071c1c54fc1916a4bfa7dfc5890c4d3ef623d86609f77126c2874fb985960cbc9d64fb580da11bc3ba4fb380de03640634faf803a08ca7d6c52f1176031c03781949e6f149c29041d5873610241f7407f83aa3cdc03f4fa9809602627d3c43708760e740fa4fa3809a08da7d0c76d102d22de02984c1116e4afc0964f9f85620dac1a44f9d8d7608da7ccc2b106d61df430f83489f2b14b40cc4f8fa0be16fc8294f8d807e02627c5c0f327dd230e321845c8b031454461457b8b021c3c2bd4f87858a0bba7c2c07f1e6e075a468c8d10dde07c27c1c0df1efb01149424f7781da06c40c281649eeb033c01b844701053dce0b2891b01f6146a7b8c0470235174e28085568ba317442e986ae9edf1c642af4f6da8fe06427b5c2c505e13da69fd81ea874f0e9c1d286ae9ecf01ac15b9352870b0e1438b4f5d88ce1dd27adc0df26c53d6600e805885d70b1c1754f4f818207aa7a4c37b058a3bda7a3c1c306b93d1618f81a702953d0e1a880c69e83070c7984f3d8ad2125279dc39307c53ce60eb80811e6f1db43da4ecf89023b3a799c47d07ed3cc616992a29e5711f41fa4f278f0a1dba78dc39b1e3311f41f74ecf8e6e3b3a78bc02902353c5617c83229e27111c0404f0d882e017a785c0b7016a0d72782c3d70c7e431a77ec56903ad3bd609492bd0eb93bce42f85089ddf4e4498e4eed87360fba774c63f08a93b9637284fe9dc3203421e83be9dbf159425c81d71e1a04a2769c4c102593b463ba93489d9f0b4c3324ecd89560442765d2d5046535666ac835c9d9318d41d04d638b660fda6afc04300b1357639b83629ab30b4c39c4d558b72354e1c983e49aa34acc2cf4d43879618fc97185a89a774bdc2844d3787360f5a1d0c703100e0dba1cfc3a1073e1aba699c1a90ee91cbe169872f06c9325e3a1928a97131da43904b8781ba4d8a5c2c41304012e0e24d83b30959234e3728612919f008494c426580ce0992466c6f32711232e065937e918f127c96e48c580d64f7a460c531280922fe15d8ec8916f11b49b648af8de64c4a455c6b9254d229637f92d28a07067c281489b8de64c9a44cc6ff259d224e35c928e8c4b1bd431246278dea189a311c6f50c45188637a86208a1b1bdc28645098dee14222cfc6b30b3d052e034814a8107019c041408780ce021a131c06b04c50536034814c82a301a40a843e580ae0f9203fc06700fd10ae036842a87c7015c1f143e980ae0fa21f3c05707cd090602a8240825b014c096412980a604a2095c0530255049e0298126885301b4214408180ce0202042c06701090c2635b8308860f1adc183430b8d6e0c2a258c6b5096112d635a84b489671ad425944af8d6a12ba182c6b706091b5e35886d68e431bcc39043238df20c8a287c6f70a1d142e37b850a86531be419443278df20c9a192c6f906491b6e35886da895b1ad425647238de61c8a393c6f30e4d168635985a08b371acc2cd459d8d661672444c8b7115521fe45b8888909322dc4244799916e1e6243bc8b710fd214646388c48fa7231c3e94759915e1d62410c8af10a11e1645787848eeb22fc3ba4751917e1d42404c8bf1041201e40488068fe320243f847e590121f923ecc8090fb11f2640487c88f6320243d8479b90121e6a43ac87710e9217e43b885e909721dc425484190ee2102416c87710591ebe43b87ae911b2294449488b914a222a415c8a51055220645288808ebf234c3af486d91a622323fdc7fb10d921563fd8854906f1fec41b48138ff6204a435c86b113521a644c886890a7226442947b991321ee23aac8c10ea92036460880c8e07) (q (ReplayFast.packedGroup 6 0x17d46fb4def9be617ac6f748a1914219caac3c0fb2a113cc606b8f309f1b035c7c6529180824a42ac2c6af073e164c017525f8d7e497c3905583872a10fc214558186720d9aa88c5c72a21267e106899eaaff0374a8d4ac5807a10142cc83be956711e428b855a8cbf197c55382271565197e11082231589197632e80c50cbd4ca62018447006e033c23283932652545440b936f101a20cc1de84e109294ca62018447006e033c26784d5077a4ca424a557d899e135426d8e528ec701a402b84b703521d8ca8a557b8726119422380371eea09943b7812526de0f8aabcc0df2a3555de030805f017255d601083eeaae718e42cd54ed8d82161ca7686d6aae314bc0cc556f830e0262ab6c49b09593ce60198f38aad718cc2d055698a2e059aa34c2330b5d4f4e9e987cf28d101fe0bb80cb00fd40060bb81712001559e0d684c1025155960bb80cb01013ce60bb8f389e4f00cc0658f26aac70a0404155618b1a16a2aafc5410ff61e521c1c3830e2d557632685c0aab71f9418555598f2a1fec2a255578d864bfaaaac30b2aa7529c2d055518d961b9aaa7c681060d55363b386d4aa97206c9b792bd26e6003409455498b1218b42ce55478b1a16aa890c6150c2616342d748cb80d2232a2efc7dd0615176e2ef869d0bb544660cf91189e4f05dc793500faa8e44840ba900eaa8f05dc0b88ffcaa8b1afc39055438c522142aa0c643012a117aa9fc397085154f6459953b8fba0c12a9cc22715cd3c9e0408f27022125f6365897caa6f126498755359f420202a99c633282154c632092c4aa5f190438b5241893212b291fc2e506e5470ea1a91c1a94e0c123c8c2410f2204b28ddd23f238246ec2da91c2a47f54bc91f85b7248154be2dc85bf249954b690685bf243d54ae326872091bb0db440388dcaa530d4c1c655278a521c5aa92d49b2785548e32085b0aa4316342ee551f82124f02a8ed2fb0d960dd44be551b88360182a8cc01f04853e7e0d08f9eaa2f14a40cc551587260ff41f154fd807e53f2786c0451e19544e231843f08520ef44078824aa2311fc1f8550f818602e40f9550d889a542e1ce8432aa13145498055078422090aa82c50502a1540e1d586aeaa0302cc1ce804f005d53fe15a8240a9fb035c02e54fb809a16baa7cc10706de12bc41e8800a9ef07a42bf54f588f60eac21a54f3883e147aa78d2df29b553be456888d0c412c66446885c94ef53bc53b89f302122c6253bc105021629daa77ca21158a041c62d5091a122424c25d9064a9db22cc43e859a90af215c0bf54eb8dfe1c5aa74c6cf0e71539e36086d4a9cb1d3438b53a18082017a258c3b7274212c4344868d0b3e529c18353a1907e210c44087e52741538e3458308a9c30edca6fc5890b35537633f8681293d536e296857ea7771c349dd54d9836a503aa69c62b0a6a534c344867f29af1884a6ad3430e41534e29a862b27da5332a68c6bf0da9533e38a81950326011c04d54b98b1a52e2a66c5350a11532e324858b0c41532632180950549531e1e383cf005d53161c482d70ce5528e35b94a2a987467c8d4861d2361228643b88a0a9831b34a5fc74b0dd152f645392ed0609473e8e7904704fa4772782c07500de009c00d8f0508ad52ee08394a0a973181c2d450238502408a9bac3af26e95046a08856aa96f210425654b580de008c00d80712967046c0cb54b18a5e116aa57d07f20e605cc7eb49638a4a258aa56c3070fca22f497f48e581fe2392a55c06f00e60a941508641291d52a62ce94a791021f824a5c06f00e2252aa52c0ff032d4e969d28702a9471f7c573531391661f7457349678b1216724b1c07500e2152428f495f8d624f2c4adc6010dad252e29681e70329239635884df1192229c420931291c32384a4c81e711c924de2118620925b17e42ce490582120c1ca4d88ee91f7108c28448ef89c2239e24d84ae91cb01bc011801b00e2252c473892d12ce0be447283070fc6210408d895b032e138429484af0936258a472c10912b52386470894b11ce24b44ad82f9060e1f8c42094a112bd238647088fb11ca042c47748fb820e041449b48e191c223ec0848904a943126426784aea93f12bca4ec30729371f94421549980de008c00d807102360642a4bc01b004a08caa4ac5310a153e767ce82a69147228c4565493915a22042cd5491817a02cc179548f8036009411b548da5a6188aa45c6f910a152262fa859ca8df1be4a37548785f24ac2a41c5350a155206325921ea8f702f405982eea8f31d944565335a66a229aa3bd38f0959404e0ba9012a8eb012c04d42878d6e1f74428828706154c8637986310ca64c82a37c63104b64c749c883228427084c10a86aea8db1c2c38282ff28d71abc10a8338a8d301ac156877ca8cb16fc1f354638ac61512a30c0db052e026aa2cc1bb065e0592a28c6c50e45513e0709449836a031a225c52b08961c5aa20c0e1287f06dc063543d88fe0fd2a1dc2c1052a081c1375439a08e00cc85b543786de1ffc40087dd116a4952a1ac63327b950ce24d850aa85316242cf5427a81e031c0388338a84b110421f8fdaa8430b8c93e541fa79e142a886c30d0dd5442e885910d0b6e43aaa0ec5050851506e2ea8244a833187421554178f461dc40405413834a03a40a5541190ea2322766c03b1d99503e03982cb018d) (ReplayFast.packedGroup 6 0x569ea4d830aab4b1acca7055a18bee4fe2ac8c4dd099230e2ac3c73f0e7a1b3cacb5583816e02d413b802902c95596365873caac7137426f84c91bb5557626e84c914b155462698a70a9db18aca765541840e08daa70c6f50c5a5382a89d0870ace433aa84c4af2a0b1a3418352a78df24a9aa76c633168153862c4936ca74b1ad408593a4a9a71bcc35f928aa99718cc75f53cba7961b6a60fc6f90dea307aa32c6f30dea324a8e1c4df09c228927c2c5e523853d9e0658f849dbf068c76f41a7834e3d9a3b1c4710ec5179e2f394ec9e73032c79c4f9d8e223e72a31c6c52ab9513e1ca9512a86b119ca3148b7835a22da42ec63310b950b631695909e6301bc7985429806a558a9b0c2c326c1506e32594d29e0b14ac7825415835254129fcc62d29c14fb631593eca7bf11cca324f13819e3c4a9c0c2c5289d4df607493f8918b0adc46249978a52265a9a9c4632b052ace0de8ab2a5f706f4ab4529380665592941c52f2a813cd616392829e5f18b4a144f2d8c56532a792c5e528693c7e168941a8a07014c281489381be5052415c74911250d1e03486fd00da3cbc9648f2d00d63c941a38f1f285a3cd4351869b105505ae37e86ff02d600ac48d80c3087606ec0584f23837a561a76ec7432aa116060de8580939f1d0c97d4925924a271c04d49c9886e10d401683a926a609d24e3c01f004226ce13880c50869268e38a870d0e721cfc34f832f0a392666344850e932f057428f49418e2a24ce0ae851d0d5a0ce2498c06900d64a6a492c0b7017209c4016843491eb120416680c6905716fc2f08968865311f40ea428d851a0ca44a047d18302042c4d943298fa201a403685311056249428689c906521adc38a870d0c52019c24789d111ea15242c189df038e079c379890b0e061ec40bf49258fa20ca438a870d00d2019c43087b1091e274447a8583038e079c499482b9056268c3e883291216249437986f713be27242a48996924b1f4435b87150e1a18a403480670e061ec40bf9285038e274447a858290571f4419486b70c5201b4033892512622664456882b08920ee44d9499980d2019c03586f70df227244bf815d1e460a6c76e492593461f4419486b70c5224949c087d90f961c0c4cc848f0de627442a489de93471f444c8499b8de61bdc4e649998d6e272437b88ac92830a343e883291282265e24789d092f71adc37c88ac92871a841994941851a1c5438688f50af124ce0bf890a91eb1f4419489b3091a266c27b89dd11ea26fc496876724b524c632089d8923b079ca6d47d18c520ca43e886b70e1a01b40358931252618949b394cb0c4e191c4b48689126653a448e853124f2271c2478549139d247638694e90a62190493c891d091e1524490493d8c0a1b9c2ec85d7059e11f40ea932b0b5924ce494864113b524c631486f50d6e4b4a48bc4f713320ee44cb47d18dea1adc036806b26fa019c03592670cde0a3a194c6b70e1a18a4036806700d60ca4320863f134a245c37a92d30c4a4d9ca6586270c8e26ac4b4868b0d9e1cec3e88923a4ce0a3a3e8c33d05c62624a3787d0865324c435b870d0c52019c03589a30c86248c4ec86f512660a3c171898f25a61bd4034806d00d618949b394cb0c4e191c4ed89690d164c7436793910e760ca41a9897a92671bd493349318c5224f449986431262269249ec62900d6019c11582910faa4bb43ec86b7060a1a1c38149338c522494498d2930b12224443b885c925b0424a50485d844e24b23e8c97506a626aa146c28d27be1f444988643091a24ca3e8d509128218a40368067128624cc247893d0fa220ac42e4943851a19bc359806d00d6190c489894312b71bd49be47d191b222e4146866f0ce21f4438a870d12b55426146864127bf0b84489495b92b615e426384f7128a24e436186d492b714c42a48947127224ee363872090bb542422447d1927624d4314806900da3eec42e888d0fa201a40368fbb10ba2234146806b0cde49bc4a147d1926618fc4a0929312850a364a195a5112e1f64ad2888f113e256c4a2870d0c524f7c4b486cd051a251c32595a10ce6244c2f187d10dd14f7ead2888f113e18a432493de851b569444888770c520a3448986410c86250449985890bf254242cd428d92b62514314806700d61f44146897d044618144a055a592b62514314806d00d6532c9b3929312d2251c4a086050c8225f43e88912aa130ee449a495b9286542444888b512b61b0c49c55098c5201b4033806b2526189c4a0867d0c82256cad289128fa318a4036806700d654244a2828f0faa1f4445a886d12b619f431355a591661f4c14755a386a61ceaa84c2790c52019c035830d2a12547644b87d9051d5426388870d0e0e18a4034806d00d61894a6593672526189c3238969128e25042c286050d9a53a4a8e873b0bb2070c1a98355133e090c108912900525422ad0c6290c8225044a192930bf2223c44f8672ab3f17a4111863b27b956761618248ab3700a400e8236ab330814123528fa51e4bfaacbc47b059a1982acac48103861cdc2ad54ff83fe53faac9c7450e7956461dc9428a24718ac31a86331c49404e31b8bcca00340048099122ab1f17dc2f685ff1d755636ac68df90c9237eaac6c64d0c9637d2ac5c0df05e52c1e61f8dcb02162c1aac4c6030c0237ca6fbc5e50bee))) (q (ReplayFast.packedGroup 6 0x3a1ab89c6c32cc5570eae1867b0d0e52b2b88d3d12a7749b4459868b2a755c3e34091c0ae1b1bdc98e92f72dc95c2e35b87ab0f624bb43818687060d5c26a5393dcae0f134c2748dd8ae0b127428456478a6a591ab81c58b1d755c0697694e2adff14ec29a8e76adfb0ce419a82cb04e1570e35895c2a53b1ac494e56fb828a5be619e83368843074421056f78d560ccab7ac8b125fd5bce1119658ab87598c45386812b854c2e3d7930aa69f03fc9a756838ca65a0c9a19450ade31adc72d96bf17a15766aec8270addf12745e256eda4a638fab75c8c910be494c72056e9893a38fab73d68326865b32740c6c10d863a02b72ceb31d0a494c74f54b7a9be52dc44156e38936126473753178a5e4c5ab70c6b510a15b7e0c582a6a5674acca6f56058de61ad45f1960517d95b7637986b51c3a581470956db8de61ad474a96051d4d5b6608484aeabb31644aec5259883e4962b6bc6b524b25842b6ac3b928ed5b4e37f927aada318c446456cf828a095c19c56cd8ca61b1439056cb893651dab64c53b1ce15b1e111926cad8b4bb43408304ad870424b0c533997c64ce45f656c1828a0cdaae2d5c50c415afe1159658ad7b1c7c93e5361820e289a4e4c6910d2a175a4d1c0df26c1250638a8941139211ec4d156bb84ae3efab5cc3532cb95ade1268fd0ad6b229c9769684ad67007c9eb56b18dea5a22b57c5390e415ab60b0835b0a3a1a7c39e4b5f8c5a18c45af53498b6216ac1e89348ad57529c18556a98de61afcb3155ed9096210436384990a7257b2b53c5272cda10bc0ae89330a3a1aa435688a5066a16bc22683d1032a52cca6c56a58d562292b51c80727395a8610c85aaad3f1ad467e8d19093218c499a479990021e640a1569d89f61b9ab4dc4cd09c6374aa3bc6b528ed5a5635a969511915a6608489e6acff1bfc0ae967ea967022ca595697a7822f6ab4ac84112595a4ea4e892cad2305140be53f990861e6c0a145fb8bf64fe29a5d34b16cd31f6641865318f95a3e3658738ad1b1afc35b86f310a222ccb3193d1098e178c20e568b89563cbab44c3b90c5e1ad446488a729c220b443b844904fe50b2499c5291265540e1d49502aab7556c3815687899a137c738568584560c2a5dec62d17795a0e2c586530c415a06318862f16a926ce4d989c7124a0574a59567f8a3a1a5c38b4e2588f6031a31cce250c7618e45df4e2597ea18f47124bbd8c6218bc5de567d8d3e14724d9c029005626cab3dc4df2cf3042cb0c567789a62c4ab3ad4a706115866a6e9618ace70eac2ca5671867a0db2b37c219060959b625281630a3959ae11393dcacd34f0473e56678d422262b32c7e30fca210438186850965541608595050965598e35b928a90e714e443956618a725042b2fc045083959764a1873cacb7133459256598dea16243169657a5661672a77c6f50b1218b4a7756558d9a1782b29c0b9087559460e881cb153157c6af892feac9f14cca08564d8d8e14ec4664a4d949a2be2b25c0c306c9497e325853b24bd4bd697a850eac9300ac21d56478a7239a27e0c6bf1f81591635886b3190d590e3a19564ac830b0413b563f805200ac13b80c50875588e06080c32c4558f646d952aac77051494d560f8c66583ab1cc02b2c6f008408d56358d721d2438b563389a638e236cc1090db13efe3168fbeac6305540ca562f875610ea970c52f116620ec970562d8e8a53a2b15c7470e714b969728f14a90f1be435b9486ac5312ccb13c84111054db623d82cd2c4526664cc86770cf2189c58c850e93334c749b692f7133158961d5839d0b51085610a82070b55588e13b802d087557fe62b95ff18bd4a3e360928f1e59496635f84df24b257bab10c4cd1ce9539e2f594e6ac3f0f2ca5c561d837203cc0b3561b89be4a2ab0cd2ff2c2f22cc3ee883b2a11585634684aea93f131ca4f56138d9e090c2f0553daa7a1b6aac3c3532b0d56de37995b6ac233b1c74f86f32c094ce6af7849b09be4ce2affd5ff18c5583e2fa93caaa9f214445388b325da553c36b560d8c0a1634afd560b8a7639d2b04c1d10305524e2c385e50c66524aab0c6052ac1581e9c784b2ac0b49d4af74889828a0cf4444960385ee0cd2b00c5352bde4f3ca95c6c52a5557fea0d8c58abfb162442e45c39e4a19cc12685c2abf71b342eb55f98c9a3972afbd2ed061538d629a85391c6957d6085810913f55576270955cabe7494c71e55f18bbe22caaf7c49b299957b625683fb098557aeac884cb18cd4be624d8fbb25f212b2739c53b1ce557a69f58372824317f4090442186e6108436b55e7804208daaf2c6910e2d578e2fa926cabc30ba415455878e8e561a08fc6b9023d577e94d92e515cd57763248e5eabb70f7c2e055d9840e16baaebc5e10bb218241f755d5892637eaae9c4f70af1226e325889aaba3014422f55cf879a117aae6cc930e4a31aaae5d3670c96572644688d90e45571e1e882310b5d42ae85590b90e3e42d2ae2c68b060d4b4e37992d2ab874bb418355c18d621ad463055bf8c9a5142adec1b1018d56ee1e8845eab73089c2fc92b6ab6f214445993d093e3042408589f0ab6b1324742536d8dea4db2a68c6f310a222cca6855b38cf62142ad8c6f32b5f1afc4af52d3a6ce18ac96955ad85820bcaad5c83b111e12b43448626949b073452655a9896a) (q (ReplayFast.packedGroup 6 0x371e23f83ee956b03040e192f08843047420f960108422f1c5e4941b17a1108608e86310dea1adc20f92c919de10846e388ad111a3cb472f86cd1569371e31886b7083e49646764421823a33bc31886f50d6e107c21096eb1c99108608e8cef0c621adc20f92591c96391c2c684931b8e181ca218421005a00841ce82330b59510e31f961e9c8f391c2f595b6a7db1aec31f96d2956b16343028ab4a68f178c33952598dea4c7497b88ad111a14d49a394cd028a1a2433f8627119a2d2e12b96f89683127429d93ed0a112c7629d8720956b58342ee847b288524ce32586210cfa1c8a1b8c33d038e0dc208ec11d2e2e24cc55a8d1919ea2df435b8d2104562b8408595f7114e1a0c342868706121f843f18881108216749e084af0bc617d42638edd1d092ad6499811d2e2e33d458e8b4117fa1adc3798ab50216229c41e9696968304744998cf5163a5c5c35b8b410456496445386f30d061a1c5a5810b06124ce63f0888110b9496641e8ae102164f046814b418d6e3b045a086f30216229c41e96689d431bcc37b8ea0963b5c5c35b8bed1d6a2cec75386f302165ad2499c11d163a561c68c925902ba24cc9ac82570d5a0cd419e933916f94ef62948197032624942178fb2a673348499c8cbea69f52cc06352b58d6e229c45692ed0f960c2495a8290a67308ac171925110071f2c401836ca56b01dca525259883e5c5c68786b70dee4c7497b92531a05395e07f8e31838e064a58ec11d1a32395c92c842107524d6408e9717083e2c7471896db07725b72718cec1077238c292cc52f1a32047472b925902ba24ccb36842f0a3a1ab419a96fd067a007ca5994d9032603fc68193bd1a5d496620f811d2e2e346472b86b72b661adc379931d25ee57bc6874b1d823a5c5c20f8b1d083e4964b8d8ea0a4b31bccb6d822b0bf24ad272bd7170d6e2f347318e5704564ce4294893324b226ca99cc6f3083e57cc72452598a5e2f340ae8933085e59b428e8e3d04ae1ab419a96fd067a007c39294b311aa503c3e9835124a2363208ec11d1a324b841e5849319a53ef62498de09beb1bdcb654b1dac0a2ff257ec85111731ffc1b94421887214a44d98932823b496408e8d1908424b823a0c1d10cf75c2c0c14421ab0e18fc7de8421202618dc5fd967b156910862108d2d09be19ec08595c28cf718fc55a8afd05c62c7433d868725fe22cc45c88bd0fba1d94403830506da086419e85af0b621a742f18741168f191c3394b1d8c7e1adc4539663116a1b0436d8b472c3e37d2210c63f179a2c746c68e6105c610842f597211be9047668c811d25c3123c6724ef3891e35fa439c4c910e5047608e92590a4e18fc9d5845e823b49649648ef3086e10e4b8c80b908f600ac0108097023a4b84b4696d6a5c35c6435b8e511d1e2fb475a8b3b1c3a1bdc24d810b00fa229c7ed93a51fc63f9c7ee883d092219443b184ae9de7107c31f8ef325c2404cb9393390c6e2f8c5fd85352bde558442f963d17f14ce68098637156a042c99c52e18c7e3bcc20f92e10d6e4d3cb08956128ba56ca9a7ce631cc25584a2e52e18d6e5c8c731967b1695496692c92e10a52057428e86a90d5a22942d7863f12814b8635b841f25924d3c970843708725c64062847b005a0eacb09968f2e1a4c7497b96e50d6e5bdc740961aae1b1bdc2478e12adef123c70152e1a5c218dc5be52e18c7e3ef49a795870d6e107c970970d1d3d4b8631f972b09be5cb45f18d9f05c65cbc33d86850d0e4bfc45988bd25c21f4c3ee880700ee0c141b6828f04320cf412b96f70b5d5cbe35b88a72cc622d436086db1d3252e46fa572d89be14bc21e816f0b2e1adc18c8075083e1bdc24d88a7263a2144a3b883d25ee1ffc2578fbb0a1203fc0868103028a14dc0a581930f42071c4078493077e0e4421d80c525e20cf41b78cbeae571adc20f8e490dee57ce98e92f72be55c1e10c858d2ce3178c2d6534fab0e1adc03a841f1ca23a3c5f68da90dee18dc171931d10a24bdc3ff8fbb028a4d3c21b80c52ce24bc29a7d5870d6e21443ff88a725da36a4297837324fa071c19e8193269e0cd292cd2592c0314a449989b30c7e5a9a92ccef324b2580421b971908f65b5e96486b7083e5c1c35b86f3263a4974b6b96112c1a5172b6bce612c1a5c92b00cef30d761bfc31f852f0e2e5b5c80996010e965ca631b8bfaac035c9cb00874eae4f18dc5fe5601aac2107c31b8be32c022fe2b6bc41f2e4e1d2c7308e9f2dae3b1ab93c6b7083e1d3cab0970728bb1adc379931d24ba4bdcb9295ef1d325174a9557259c925ae472e52599de64964b46d2c90d6e5c64b465259ae4a404c31b8be324b22ff2b92c6b72e46398c75084df0dee5c5494557238c7e56dca6985eb1bea137cb90d61f1cb95a36b46841f29a65c1e73195b39d42126cb834ef38d6e107c7478bed0c6e3bcaac2c6cf2b0910860e886b706e61084ad987feae3f14e498c571d85020c2ab88c5f50d7e5c426fac5e30bfe17ac2d4858d1be93bce7798e74ae371bdc35b9707114e1a2424e88771cfa2f6c115859eae3318d431b8bbead7314d4a954fbdaac23ef2b47c7432d1d3bce24e86f71d6a232429d8ef29f7b1d0c36595650e720d647de5587ab0e1d1cb5c57178c6e18cc5fa57158d7e34bab83c6f71192217c92994cd1d0d5a3626997072d1a) (ReplayFast.packedGroup 6 0x74c1b943bb87760474b38d769181d384e160838c877704741dd4b838a6214221ddc16f2e8e2e0c1dd8d112c26339c2748df50766335229bc2192ce10eeeb4b83bb2be6137c35b9723199623241d98841095a19fcb3143bbad2e57cc24d86f709be1adc18c8e131bea232438188b307760ecc1d8884110be1f944a8894f19a62db4257926124f2040c29b814b0f424954b9dc21d0eb15a5e2498cc497075a5cadd946d2e762e0aba3ccef19b2122c6634b838d6e23244208cdf199a2e0c6844e039c0618f43178bcc9c07380c3188bb4ae4b49d4a1956a7956a2294b7e85af003e1c54b525681ad025d1c5b155ff988a315c748cc5f084657fa10ace1f042a3a449308eb2ad4b064c0cb80d901355a6e24d9260aca7007c01683d49c2720ec42886f70d0a1bd470984acab771bdc37a8e8eab572ad445285aa9d431bd475054fba55a1f9418286870d024a2aa41c49b290551b6a36862f0c622eeaa36ce1d0c7a2fb2a34c68706094fa62c8858f2e7d384e70983b31bc14b5655a863f0b5216ac1e492d52e7d404e3159012a5431bdc37a8e48a4bf14bc31f80912b75484e170828aa3d74fa41198fc385fe0cca7d6d7251cc510865598420956b1aac2c896fc9287362c3298d90916f0cd4bbb82ff2e7d1cb6297863f0d761bfc35796a506024ae421d845b00de5ce2395c11b24bd0e0e16f836c842b3a4424d8e52823b4fb4297863f023a05741bc82150e620cd419b86ad0d560c04039852128da02441e894fb032d085608e815d06f21ca4297863f0aba02fc217847d09020e0c79b83c907960f4434f86a90d5a12940178339133e08542f086128e5302ec55a4383885e11521bcc63f2d4e265a08ed3ed0a5e18fc35d86ff28d20f241e583d1023a0de495085ff2e725cfc1c18029042a561430945ff80de01d422d437986f24fb408e8747061d13e624c947687075ce4b9f83330e5a5dd21bcc11d28d20f241e8852f2e6e4fb43a383cb09d213e4b9c973f00525dd4367872b0e5a1ca41f9969b2e8a0cccbb5815504da0de4ab881f32ca642cc87e9213242e482c90d91ab01ca16fc45b437981164e647e1411da8d25dcc08e93ed07920f44ad5837900e202ec05e80bf1f590de61e883c91e2e5cfa08ec52f0c7e5dcc1c19469079613a427c83d107924fb4b9b811d2ef25db41bc95d887071554a3483cb09d213e41e883c927da14bc31f86bb0dfe169c4a1874f0bfe5d448cc921706f20e0cbbb969b237b47ac12691bc928751a44a1811caeef01c4ba255ab86fe0614ba2494387a2250cad596fd02b2046aad5c3010235250e1e88f16823b5dcca3483d107924fb4297863f2e6e0474bbc95ab06fe250cbbb55abab5651a2bbcc2152e7d5dde29797372eed0476a3485e30a5e5cdcbb983cb07a20f249f684e92b560dfcbbb86a10d7a0cd41998145030e095c08e5777ae7e5dd601484a72d495a6e4cf95d9ae720ccaad5c3cb0a5e53f40cc5563842e09b406344e9ab56558c2748a7d2afa38faad5d7752d36576208ec52f0c7e116ca348555075e107c210811d25f2344436a88b30c5656aabbace371ca6135c6e457738e9e4fb2bb8c071004a5bf2bb6c5550bfe5d4490b54698c7e51a4bb655d99bda132c73b5469a8d25762bb5d4010262030497855d9a7da14bc31f845f2ed601bc04886a10e5a5764199576d8c7e5db4a2194690da25dae297863f08be5dac03780912d4a5cfabb7ca7115ca29cabb6c52f0c7e53f422f55d9abb209b4b9f576b8d521ab425385af02b22292a34c02d0042163ca34493f927e5cfabb4c48f092630d2b8dc6cb06a65b6c4e784810aae02ecb8d5767886e5d9623c847b2d1d5d8e2c586490c455d8637b86f518e95d7e3618c0aaebb124c61d575b81820d6c97857598a6631b2babc4790ab95d5626a8c38aea7134450d5751aea231e42998c6eaea314e429a8c64ae9f14cc6234b4188462d02ba6d74d143e136c633574d89da134c50d574badfa064c0cb801f03c6026a92fd72f066a06d40c945ffa4be32042ff8c3cae931ac49e5525f98e2319c63f8c8324be3202ba3c63d189d5d1619a833700e65ce2ba1c07100e60cda274c4ed09a613a452c5741816602ec0f99498ae7f5ce4017973d82b25bf2b9dd73b09b613bc6e9573b94b6135c54151678ac615a48b35165a2ca159c915573985fe0c04017573780e201bc0cb5735866e0cd403986a12e154ac635b92b0ae67599cb6d573186a60e2ab97c193032e03640f9572d85c62feab95c6f70dea3a7ab94cd111a0a339c69697278a6649e2b91c6f70dea343a956c8bd25595c861608270ae3706f455a57198e864432b85c74706a64bc419b96f7859a1ceab75c6c319f951b60ae93ed08621caca36802eadcb03142ab56dd86662aac35756db8e8e0d4c39e56d78dea342466f96cba63a4bdc93056c1873a10d2b5ac42324b15a9635d86ff05fe164435756979c3e12346f6568d8846506ab3dc62b2e4d59b637a9712acd31b1c3258720ac7b192caa2561f8c5618dc5f1561b8c565ca2b09d6130c5e18c45e0561397f618f471756118cfe0cf4311850b04ae5b02b02c6050dd957ce3159718abdf078c1c655b38a72364aa66c145066952ce46e8722927714ec49d54a58c96108c93789330c42095c19e8689066e0514930545d8b525a942d84e4d84420c12723c5dd0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c47c493470c6e2e8c5d884dd05ca47627c4c6f31b6a2ff46fd82e309ba3e229a3c6050c164b5642888d52baa54ac6934e5d8842047430293ed0dc6274c31f860b0d6e3a8492f8e5d028a2ad476585af075e3ef441d88512c3e18dcab684dd17613ef646a95d51d27343cb5c8d269d1f00a401684a69cbb1adc72e8bf9acf6587ca41853510be236c31b952b17f1397675088c910be5754a418fbc93a719741768d8d179a398c72e82e30c9a477a210c11d0842274c70ec9af02ba5c6a4e9c11d0842274c76e84c71a321bd46778b772d3e042451a4de982125a4a6d4c6ad094a5bf400f872a973b1ff42d649d38e864fb4a3686b70bc6182c3028da919be2e7437a8851113e19cc24686491bd1108668e811d0842274c3a593ed1a321bcca3686b710a2232498e88d510be21b43258e1d294a3424b0085311d25387608e89d30e964fb466f4da99b5238724e9cd1d13a651b421086b70de6346442888c9263a235442f886d1d1e5804298864b1d271c84393867d067a56d2747d46d19be52946844bbb8de651b408e85e30c0a192c42888c9263a227c46a885f10da2eecb0085312d9a369c5f58be185be19ca5ddc64b0ce60b845dd94a517c136a6305848d1bd5274e21086b7023a36a437a862b10a2227c4e98dad17e237fc17185e30c0a19cc6c4c6491d61274e08e86b7084236a437a862b10a223544e983790a625b346ff86051a2d274e2108dff24be047421086b71b521bd4297863f0c56214444f8d89114e20f438187d911aa4fb455a86051d96192c2d79613075e0f2424d84b3116e03fc19e819728a211346d389d317d536263158bc91b1237fc32582e3268d36a65f68eb51b520b8c6ff86f30c6e178c30288511d5a227c32686729bff14bc31f945d07a217fc96a4b9d85c20b945ce4421823a05140ae95bb08421d2c9f6946d1d1e37fc0a286b71192217c7498d090d6e232442f963c9bff1adc464885f1bfd3a3eadd86b71d1d10860ae95bb028a1adc210946d1192217cb0596211bfd58f624d92610a1614ec7044e939c425a6c74956219a121adc24d96d69bff390c6ff9261093a38dab05c6b72b7651b4747c8c910be39447478eb50936582a210c15d2b761adc08e84212c4218ac42887031192227c3ec885f2d42342432586b702ba56ec31588c910be1c0c3ec8851113e497c0a280711f76107c65c852f2c7a2dda4e9c2e313a55a860ae925f0a5e18fc0a280711b5a2fc474982e327d23eec20f89d30c92187475892510c0a5a82b53c64b0a5e58f617193e913a55886297815d24be56ec0a280710d6e3a3c5f68eb51b52126c9f482e30c6e214438188c9113e1f6442f850f0a16107cb5e89d38c6e18fc33985e308b616ac03b8219052510860ae95bb0d6e2f247288d891caa108480982e30c9651e44e9561397c2366417186050dc60bb432e91de93a714bc31f867308aa0f2c3018dc8823b047410a89d318a2123c64049d3823a0854b0989d2aa8b02e42ae49d3823a085463f86f518b25704af989d2842b047410a92e1aef2346a472c64b1711085608196a72c0214c408e821502ba26bc35b95f30a52551426f92e10dea50440e388e50325551635b8cf50dea214446a963d19f10856081815d2d4e08544d7c3532e690856081811d2be6085435b96010a6226bc37a885111aa58f468e49af8d6e3ad4b8a86f32c424a2a10ac10302ba5a9c35b811d2be626bc72882150dea580472a85312a895a9e08e96a72e765de62478ce6aeeb1324682576d86ca4bc2bacc6f30dea3b1ab9dd6a71a355c2e23c8434ad4f040c08e95f32d4e570c26f89c72dd95c1e07f8192addb123c65855c3ab865bae2698ceaab8757ccae156a7823a040caf996eb19de5a9cb61c4cd19f95a9e35b928b138e1bd46d455c39966271e35b815d0a52570c95680ff100e5a940c9801f038e5bf41b786ad067a14844e38336ac03057429496010a3d599e2988996ab6b0cdc12b86228207047408195c12d0256d463b8c572ec24b6463255b5820656d4630811d18a23204ae0849b19225d6493c55b5823a040cae095b52c27123c60355458c964c7492e9544ab6b3164b40976113a74b6463348ef98fe312cb4097610db7232498e885f24ba21b4a5243bb821223ba10ad6672e15040e08e83bb1a221adc36d849b0206085468d8ce70ac649e210ad5b51d65040e36d849b0d6e5cacb0988c9108237d425780ff0206043469682150d6e126cb944215875e126c35b96132e56229c97688c910be05bc18c8e1f13aa274c5f78215076249e40a281a92d4e052c17b83052e761e8236dd72b0d6e584c464885f1ca6398470284232dd90eee08e83bb2be61b6c67684df1a1e1bd4b3192558d8633ea733c70d0b61380e5cd93211b39254e10397208db756ec72186b725b2399a29bc4e72d850eee08e83bb1c065db426f849b0dee1adc1fc95f31192229c6fa884110be4bb445a83af095e03fc081810d12a649540a28ab52d4e0bdc36d85370609495626f849b24c24bfc36d92552e0e3a02bb9c58d0b59254e1d784df0b2e2dbc4a98145156a495429b86da92a7254c4aa84df1f760e541df880b0ea2087492a576da8da1adc37b976b99fa4b6636192d8a7ef14c439e5321a642194c2c593f6ac17582c2854e039c0633bc66c8cf508461adc37b97699192217c9298ceaae8f) (q (ReplayFast.packedGroup 6 0x1cea620c647067a273a5c9c2e5172523be09c856a884308544778c7f0842314c47782151773123c62748ef91de0854606493f9772299c6458d7891df108410a8c4111de497c081863f0796182c2d485910b1e24fa477cc41042a316464186b511dd31062108c4118a70f2c92f863f0206182ca2e85a900e24fa2620cc41042a318c10a86b50936314cba892789917074c63ed6a30e05310610a95ff0d6a126c29a9279180d2e7623c843688431084081472b85c219ca245c783102d108610a84210e964fb43958c4b091a30f2210c48b0c0a178c750821508424fb43708b9d18fe30ac62c8b5d0c5631f435a8bbb85c6228a5cece9305da2e745b3c65d19262d9c6218c33191e1374171864923dd2e76176865d173a2d8c6208c2f19161374171864d23dd2e767508493156b1ad45a98c230c6251e47014421891618142f18215084231fc62c8c830d6a2eea210d5f32eba10846128c45189e1ad45ce448b9d42085455a848b0a5e497c31f85ff1d22320c63f8c2b18b22d74638862b0d6a37fc98e88510e06051497b889f0fb23eec20f96a69d2308547488e93892630da748c48b0c7e14bc2ff8fad075e3a8410a975d09363a4426e84ad10724bdc7499483028a37fa749d67b1be93a4635a821516a6310c6208dff0c6214d4708c1452e49379697b850a8917122c10a8c06891708542454c798996139454146db89a213ac538448b887a3a84b40848b190631fc62c8c710d6a1b6a245c43d2d023a8463c84219d2210f4b40848b0842310263ccc7918ae30ec35a84dd119257b46324ab5842a1d2c9f696810e56320c61e8c4b18b231c41d995eb18fe55b441f8839111a497497b94a48e57301c395848b18865a34620472b891630ea210c4230d6a49642458c42842b0854395874b27da10840ae85292c022ad4b7e974b1b83007c78b4ab58a52057435683010a4211e421a802114df046cb52442194de123c2104a6f842a1cac6e084212e361d2c9f68ce50e964fb45378de5028a3364af986b71d424c7492e8ce90c962ad47038e111cbb14e4a954ab5956a1adc98e925d0a6a3a4c35e872094df3a8435b874b27da57cc453883d263a4bdc2c686cd0dce33742638cd9093612bc72e8109028a3a4c5374e5d893612bca41810914dd379675095f319ba1adc464885f10a223546f28ce89b83047439584210e964fb4305848f2d2d36a62498db88e5f05742948da88e570474395874327da10843978d8a9b7f29ccba382e3178d362e186897c97f3012c0cb4bad8846498428686890a621884323968e8e5f178c30586052be61cbc35b96ed173b1bd4428889f091e2e742498ba8973b0b8c33984930c9236fa397c48f09263702395c72b0e5e14a40ae9601156a1ca46ff872d0d5a0c042908479086a00841ce8b9d2d491cbe3958421023a2fe45d6858d0d9a1cbc6c58d130b1a1b346c586b71d4257cc464885f19d2108c9298d069c2f0ecca3b4d8b9d42362c700c48f19b9362e35b95f31192217c72e9259028a108c7498cd8975b2fe47508421175a385c70095f31a561adc98e886d1b1633a270bc6b71d4257cc98e886d10a2235470b8d0d0d8a194c2c587230c460cf412b8337028a3a627c4d4c70b51385e92c853508465b346714e01891e385a6f2d2590a6a520c21196cd1c012eb65fc872b084218fc92f8dff00e23ef46ff81450c5601c47508fad075e3e245d684931bc92eb6750925f1bfe051431580711f5a0ebc7c483c919da5ce475086b7263a21b4464885f175a4c846864f898d6e2144464889f11aa217c8f58f891bea137466b4f899cbe36445e88f891ba147ae29a94832d9a33ca7d6d25f0c7e3eb274cc6b71192217c42888d51cba343467d85392d99397692c9483084633625fccea10e56108408e8bf90e5e57cc69786b71192217c366858d19ea39740a28d0f1d271adc453883d0e061f9424d85351d261c3438a86e7098e12bc72b94109d2756ac2d582f72cdd1cbe08e86cd0b1a18fc29793ed24be37fc2d585a90bfe05541e4973f23d6081439785d897f33a8435b8bf92be6214446a8e931a5d2fe631f925f1bfe05145fc80711f7a3a625fccbf920253ef61e58fada7d216a274ccea110a2232444f88d510be3eb474c94832ba93a6674c8d9f1bc22f8c7c4c5ed1c05397667a94831a1d274e39686ad2eae1482395c11d0e56274c302860b0bc6108437a86b72be6214444f848f0926359c7018ba89b17108c796472b8c7e14bc2ff872b02ba0de455a872924be3b2c2d783c917c35ce4396c33927620cd2395c52f023a182c31f85ff24be10842f1860513a61cac0a28be10d560bfc11985af07925ce2395d25f023a4fb436e863f156a3b2c2d783c90e561ab4396472b8a5e1cacb7e4be18c561bd435b8d8b1192217c5f08bad09262eca5d6d48309262eb25f0c6f50d6e214444f8be11c06124c6ba4e0385c619cc249958c97c31bd498e886d1192217c428889f2906380c3258be09b171bd435b8851113e362c5cb8bd10c960b943394d8b8dea214444f8d8b1cbe36443248be09b171bd498e886d10a2227c990864b17c2362a4e9c11d0c0a182c21086b713a657cc72e96010a624b5437995d49cbb047430589d32be6181421086b71d4221447de4ba3803e1cae014872a93a7047417686050c16108435b93ed0dc21b8c4e98e5d06f2) (ReplayFast.packedGroup 6 0x47ec9d88555018202d406182f10cc652048f8849316a547c6ba8864b05c647c2a40c493184547eeba885552eda520418691faa9030b4c1869480944f14bca2e974128d603fc17b83cd13663a849588a26a8db0cf497880b7018231be0f986e2944f289c63784d528d951ae0c9946b2e5d51b635997511866289c0e99532831b5d04297818d0dc651ae06081b525e1519632595c928a151762978ba2a8a3162431154278b124fa63258622a7633a843b495cca69f08ac14892d5a5aa259a79bc6ff28d65bf24d9c3cd1e6e05749a386ad067226cc394872c936714a40ae89b30a3d4d1e294815d26b214843949756a64318acb8b52f98c5a5c5a959c6f525654b563ec8884916f0cf445b4f37879a3cda8e0c2e312453cde397815d1e6e4d6421787290ab938762288194879b38741e6510f8dee1bd45f14fad84562ee68e08966968f0b8ca108851067a227c5a389ce96ab03740cc432b85fe0cac5aa4905859a273a1e6c3cd0e861b2c27d910c879b0f3448287430d725b4c5ca8bb91f5a0574b914fad97721a1c34284c72e8214bc5d1910f0d5a0c0479b93590dc611442988553038e07cc0cb856b016e03fc43892f110760cf42578fac9773131c35b862922d6443c0a28bb91192210442f8dbf09362b942578109146136fe519892d19f52ee665986b711921c0c42f8875100e5dbc0e983731b7e0b8c5dc510fae8214bc5d18301221d45ae35b86290a5e05743978ba326b20c0429886e3038e50427d6ccb3145e4c1c9f58306879b0f3460a4f71a4ea2b9249fcae507d7217c21043cda2d605540ae8071120a1d0c49f83cd065a0fac97c493f8e86031499043cda2d605743a186b902062414b6986290dea2e542638f710d6a05141e690cb067a0c344be85e3127e3eb460150cb8e86273c24095649f5b1bd47d6942116b13eb6572885f08422d3a7b8ca19184e074c86543cd8dfe05540ae8f7102b201c43a186b90aae4b54ab28fad078a0f3425395849f5b05542978fad284d4c861ac92f98aae55921f5c30105fe5d941f583c5079a4ae21f5c6ab0d5a14bc22b80912e720fac1d652d58aae1984b4752598a5e47acbb896fd06720cd400f802905960d6c9a751eb8aa210bc28f516b8dea1d0c35c89052da614bcba08b95098e2e8c1808fbd221f5d6c0c6c52f0dc65cbc0f9811b031a02e401083cd0876115a865cc5b18ae3154359964e9f7b14bc5d183010dc6071c356862926b214c460486b528212e8e5d196fc9ee31b2c35c8f709f5b022c22b4f719d325a3c78bc4790aad3a6623d9503087537fe7dd8d7d963218826bbc22b2979322e18285e3295130961db8df4975b37845498be3021208ac2584ab581ba0182542c423077255b497c883f028a2234b5d8338920b3874482493f98e65bcc5ad4905920a24fc55a86f5150a39225cac6cb2e312ad649f890502061d0c37f8a6d0d72191438b8529156924fe482874302061bfc49f44f9877213e2542c15d0a521cbc53793590a425bf42a88553060210d4b1b972e927f1ad453686b90c8a1c5c294893f1b3e2a4c5f1970d191524fe35a86f5091e24fa482c103120a33d466c86f714da108c54286b72ed12a1662d8c550d66291e24e9726942f1accb5f49058dee29b435a8a171dba131c5238905150a37d446483b910822a8ca8f8e7c950b2e54642490594da3b7452384c709361ad428086cb0d722eb40a28dd305ee24146fa83b92e4e31a2482c4c709361ad453689051bea49e41dc853315092e561dc8df494db2ef431c4a47898e126c35a86f7148e232442084af145a074c084974f2821291e37b8a471aee5a546124a178e861b2c2f19123061a1bac263848f0d6a1bdc5368b951afa29ac50b96bf140535f635a86f703a6593c6ff4b959afa2e54b5f8c24977328145e281d30a6615aa5d6c6b508465a6c5d692f910be21bc1dc8bb9084228325dcc6b5177215ac210853317ad374e37f96fd067200a46e94dff8d6a322c5db4dd3805a129c1094c798d6659625d6d2f710da2eb25b3cb672195314eb1385a09773074c65d4b67a21e04e48b54b55939e0b341384ab59c8a2f1c6c38a730d66322a537c01f005229ba4e9c10929391b8e0c98f7103291b6e08495a889bb0b44a8342158dfe5b72081c103042a30221bcc6db1b8a135452b4103842a040c607411d98f2374c2678a5a82071ad4081815d042a137408e8b630c6e1b8c9f683791bfe1d0c2989465268d1b8e10a8bb909bb040c0ae82150dea04744e993ed0e861d2c6ff85e30dc61814370860b0cba2ad417684dd16ce192c90d49d3823a040c10a89d316aa131c625959093a7057429496010e52274cb00811d0a521bfc08f874b02ba1ca42ae80bf018a02e423c92f1299e14841bb869f0dd21bac30584fa96ab1bfc29486bb0e861c5c5aa8531169e5a0437a86b50a52057421094111082071c0c980ff2782123c6234c4b8c163b725aac52902ba250428f44218dea5b42081c42116aa4fb43a1810296ab108410a95f3023a5d845aa8c7f18e2312c62c849b0d6a5c6c6294e9389ca30f2629cb5d0e8630ac1718c5296ab5c6c5aa848f18893a462478c48927b163449e4b558d6a5d84af9848f184a2d546458a169c07191c298968e9aff12042ab4c5390a249e43ff853106da0cf4ab24bbf81ee04ca536cbbf1afe322c5364c4f8d9e))) (q (ReplayFast.packedGroup 6 0x31449e081c7028a14bcb834c6f82da34b40b68e7d2eea05b460b86b30dea229c43b8c6f04562dfa637c6f502da39f4a168c6f19cd2dae08193211cfa47c426f925916d61acc2fa96bf197d49666179253aebe1bd46cb51f182da33028b5c63b0c5a2f3273ec16d19ee39f47b84fbd845616242fa86c324d93dc695086b31d2a134c62a8e3d178a3bce2fa96be9d2b1accb074c6f82ba14a470386ad0a4201d49ac855306020bfc637946b0116540422f916b1f7939f60b68cf70d663024ae18e0705ee5bac2fa960f2a7a1bd41158bcc9c0f057492c4dbb828a05747b88e4a9b2f1acc9454d89ad9e498269dc6b324e924fe6968b7f1a0a24fc6884c8b9bca1f6a642d5ef018d31061dc83b71b7530ae6458edc879b34ec43d416d879a05b40818d1497871acca5e43cd82da0f3468c4a478dea291a5deced510d215025d1c62d0dea1acc73494ee9277221443e8807113e0db46208672879b05b45bb816d079a33f231cd33906090f360b683cd0c7218b4b8d8d1d1a121b1c29d893b0456360a49dc16d079a18e4b8d8d1d1a12088c3168c6723e214ec6c1463982da0f3431c893b1a3a192c68486b329de108c66f493b82da18e41e6852f12752d1e014973c927732e45bb82e31a1234743258c0f04561f4c49d8cfc8fa7162431688d510fa1f4c4478f2f052652743104a2790b2142a4d9c7432aca432c2ab463982da2ddc0b686391177178c6c546398c5a1bd435996bf168e30aa1e6c52902ba18b40b686b902060f343a589af29d64d1c32286a90d5a22ecbb8833506720cf41a8834f04ae267c063842f132e14c4240847d2caa1cbc4d98d1c879b0f3431c48e590ee3c92397c64b1b1118e63979346879b0f340b6852902ba2e8cba082f706020caca3586e3066e03fc0e3833d060e1f743ff836f19710f36607816d82da1d2c1e686b902062f0c6428d2518221adc4728e951cfa18e451348e5820605b45e18c85079a349460892b51d421ae43a58bbd0d6e591c4724bbd8c525b4c5de4c8597860f340818e071a492f0e0b681031de63214929874b0d72365c5e186398c525b4c31c4bc39b2e1bcc35988a7107a343c5138e3d07762a22513c6f310a2235429a8a27067a4c7497b874b15ca2f0c0a2807325e20b041c681c719ea1324a084d978d661bcc316885111aa51746cb8cfaa4a705741e693470d5a0cd419e816d0d721d2c29494eb0c52321437986b310a223543928d0302ba1acc37986b90e9614a4a758629263a21b419c8257284d321677983cd0206321475093210d66229c689883d19f20eec51f4c8582da0f3408193470d3e1ab4252815d06720cd41a886b90e9614a4a7586451176503c21789970a6234bc35986f50d721d2ca758629190a1b8c37581c7098e5042779c3cd02063bcc929975123e21bcc359932110a22354390926b8c963052929c16d1de647c41e6810302ba4d1c356833506720d4419e86b90e9614a4a75862902ba1acc32288bb281e10bc4cb853111993bce1e68c189c5305140c94e07820605b495a83cd268e1a7c35684a502ba5bf400f8335069e0d4419e83390a521d2c3718c850236071c37593bd098e265c29893bf2605360e32585f90e424e1c4b34c85866a5bf41bb80290dc5289e3928d02936751449a1872682db26cc081816d144e29b41e68d0b1b06338470386b72d1a3212703d6b51a41360e7148ec11cfe322424e85330d6e49e2523c4232d11289e081816d14da0f344d98ea1144e291c6c1467f8a6a0ccc19c833d028a233433f850a948f291c703945d16f9381e52386b305c65174428931d11aa4bdc6728c15045649ac12b8d0317872b94b7d8724948f1acc7038bc317fa291c5ef4e0799d234bc359931d25ee108c92996b11c81360e08183cd136605b45368ea11a261acc6c14d978a7252a26c1c85111aa123ca5485391c0d289e53686b31d42360c51393b128ba3bca6c1cd831b2e368c5238db482db040c990816ca8bb1acc428931d11aa4bdc43685350b12192c39396110e414be62708109114e4ac441e9614a3f70b942fc86729cd3107c17186b30e061f641498077115a2204797818d875e115a0b6c16d020626cc1e68ea1031a05148fd8e690206591c1e68ea128ba39f497c8c68a8bb1b1c572885f11b6232439086b70c963212734c1032c8e0f347508e951cd231cc32586c70d6e2e228fdce7f1d2e2b9442f88c90d6e32220b6c18d028a0f344d98ea128da52041e68ea1290605b48fd945d16e547ee0b686b317a647ec5f154838d660f3475094a50a6a214498e88d525ee2b94a41850b0cfe1c843258e3ca94b0f34359852f1d42214446a94a5295333ec36387210c96343aa52c6b31d4222b43e5888105c614e4ba88e6d0456192c1498f2f29de527603b83af083e115aa40c6b3144e4ec498e92f715ca520c6c253b18ed24ec2a36c18d028a0f344d986b31d424c7497b8d1315ca341aa2ec6c715ca217c46d87210c962df29d8cd932cd2367a97cc6b72c8e239495ac6c719fd47ee36388e482db14d40b651f18d8e302a5a9c22b256906360819321020606341e689b328ba14bc608974128d603fc17b8b52831b040c97c818d13665174297974128d603fc17b83cd16a73a849584a818a6a14e45404a278a6a56ca0c6d45d2e820c04297946d079a26cca2e86b32762289c1809741031a) (q (ReplayFast.packedGroup 6 0xdc40a281551f76142c20f85310cfe0d6439e4371866a0dc40c94c2d82da040c3a28b472ee21bfc35c8dd3264205140aa88a91ca61abc1ac8585185a2d8c5ab849b073e39c45b085e50c9252dc6178dfe985b040c3a286b92ee22d1c0b68dd31152394c1ac833d0dfe1abc37b8c2c985f0ebc20f867e985b055437f810326421ae40b697710d660e7c7389421185e2c646164e71820605542c9973f012239c42a692df2c5e55c4027867e9ce31d1439c94db0cb24b7a72bc49b2dd136be6d781c729b536be35983a11b5d0e7e1cf83ab0cfd36be6d98b191b5d2d7e0b681030e8a2d1cbb8852d18ee31d45af8c652ec2315c35c86cb0932374c4548e5716b61d143598c2905c651dc57e83b7038e160c27b8c3a9caf0d4c729c2150e75393e36586cf2e563a7c5f28e9b1633179432489c6928319fcbb2843a915305543a286ff0d3e129c1cf83a90cfe1c961ac96f7066519fe3a2852d08ae061c04594db0a9a031a0b6c1030e8a5dc4296815d0a920cd4b5689972cfe0d644a092e923d6031a090c53b0e49040e4548121020619fc0b68ea92d0e393a49fcb1924c122a609081030cfe3a9c37a8be90c6205b47548c7b2e2639c233fc1030242348408181210cfe24fc4548e530c622de2729c6b129a6349249fd6872c650486090893e915f1acc95687e5060a08ac5be4121824219fc45784df19e922be33f812111522df44578d2e96d708acb3a8f2e824339f4729867f0c5a048417b8b6b1f7a395c8b54fbd8c5a3dc637a86b31aed39f6454867f0c5a1bd4359816d1f7a3024a698e7c9ca7394c0904ef38dea5b2a72ad70f0b3931fe32582e30fa61c82392c49d1192593442f833d299a142a090cc7f0e4a04845f6822b0c7619fc45497111d6917ee11588a725da21dc8f841218e4a31fc454867f0bf618b409045fb8c5a1bd43598e5517e2229c97688770bf531fe3928c7f0e4a2d747b88fc10d7e3bca7e0c7251152320a7b8c72502da3202649d3c509891c9633f87251f823dc42699259192614d45ed86bf0dee1acc31d9252a4b319fc7b88fc10e4a324c29a8e570d7e18b437b86b324a708ac46688a711920cf4976885f066a0c140a2868d0a1522be35988ae9ee33dc47e087250cfe040c37b925317b64c84b8952538d6618ec572516b8dee5c4c5b9510f84ae223ca284ef38b1218b47794fc18cfe3f040b68fbc9f8330547b8c62d0cfe1acca698c92915f18eca6947258cfe324c3928d0f1ee218b435994d28e4b19fc649815d066a0ce4457872516a7134c26f8cea8e4b0cf45a9910f17b61c947e088d6a21f040c99081218d7e16240904b5384ae2d4a457c15d02064c8412b88ae9f7b134c8e18c54915f0cf429488ae9caf134c26f8bc497a750dc72b95f096a708ac31d852902ba1bcc3598b53114e1a2c43b9488915f1c6437986b310a222b445788d5111a14c4ae694f31f7d2dae92a8b6b221e2f4c269966296d72dac7b8c4d319f5324e33f88a91a5e1ac45c085fd2d7e30625fecc9317f93bce2fe96c69cfb1ac431688ad11021c0c3f28c190bf62e02649cae5192519fe0b681031a4605b468d867f02da2dfa33fc8a90cfe0bdc0b68bc90d665d646bb8ef28cff05b44548e7d1a5a05b45e48d310d665d6498e92f71ee2095c33f8d109ee31acc98e886d284d3bce0b68c169cfb5d646988d2d02ba0ce412b8335067a14a45e486b3182e21445a994e111aa1a0420f96672605394e45486ad268d394617082549c0f192c2fc89c6979318ec3168bfa915322a40818e0717d22f247278ea70c621bd435892d91ce1381e5e488a9020633c47038bf50dea1ac47288bd69c0f2f2408188a919e2137c7034e51a6424b62703cd210dea18c4608971319fd2f26454810302da348a2fdc6b30c7608acb42968b29f508b6ad2863b0b121acc98e886d0c4611bc45388770bf617d45e491c1256608b40678f13077236ee4b58494979317d496a925096d718ec3598c0d15cb08aca7d49c78c761acc428931d2cb2227c436867304f6514245bc2ad27a522a64548cfd116e22a44d7815d138e2b94add86b316d63462572c16d1a35271e67788a9916e271c57288a91792340c3598ef316e52f2626f89af02ba05143619271179218ec3168be2979359b468748a989be26bc0ae814506a61d1c35997612ebe2f245ac8c6b18ca18ec2c4849b264e216444788a90a160bdc29883330e7e095c32386229793137c9388c0c95cb22dc4d7815d028a05b408193211a0a5cac35988c910be2b9468849c7916e26bc0ae86b322d63dc44d7815d254205b46dd8e3e916f22dc49fc16d127e2f244e34c6fad8a229a5e4cd190dea18b4359976a96d718b496c49c78d6605b47598bef190217e4b5f493f9ca2394c5e48c591c6e45ac7de48b782064c845b58e7d0d6624fc26f88b7138e53ec1158a47a21e583a4e3ce7d16d624fc45b84df0d6605b4081976127c64f2a45bc4df0d6605742948a47138e58649568e0701fe201c3568193032e14840e38091086222dc1b74a4789be494c60a493f9cfa1acc0b68c6f2e56291c45392ed10ee24fc2648e8517ba08ac8f8cf2f09560c2a49fc16d127d38c62c48d2c927f1accb9588c91082344424d84af01fe5cac682893f2e5214cc0a2852f1c625042523d72b0d662d946368c77238632442108533148e210442f94112866) (ReplayFast.packedGroup 6 0x576a537c589150a29bc6044a8589ee30246598cc704560b8c2fb893b12cd29be1158c2a938f040c4a0c7490a5a1bfcb1a86a10d5a05749ac852108a206542b9910c89f32d1c081852d2dfa065c00f811a852317dc32589c6851f51dc1db8cd2831b0a440c68a6d0b3e5d64147894109f2395cbac86b314de2a145554a6f9c660484707494182ba200eb7e81030a5a29ba147d7590d6638fc732828f0242392a147ce611cca38fc363815d066a0ce419e825728c90636148818d051d1f4e0aa8728851f0a3c6d7975917921acc3e98e851d8e048474f47d3851e040c3a681e72eb22f245a386b30a5a34c43e98e57123a14c437181451bca4c723e9cdaf0843381c5f243718d8e324c390428faeb22f2435983711d0a36cc76381211d3e5cb45fd8bc9020614b40ae83352dfa0ce419e826d04ae25040ef819500ee200c147437186e25d645e481030a5a108463a87d31cae192c5d186c71c292e8e5ee8ba31b291f4e5e481030a5a36845f28e6f05c61b1c3258c7704561f4c391833d0666095c9cf945097472e8ca3b8599138d31d61b8810302ba0cd419c833d04ae0b2c4a0854b132e107c7df888d11b24ee45f3c6c71a0910865e481030a5a38fc5e78d8f0d8e0b8c5f38e4b0a76088c63f43719d12399424c8bff1b6e5d645e486b3020614b41718be71d461084428884110be1ffc25780ff06e205142878e69045632525f3c1030a5a057419a833904ae0b2c4a0854b03be265c0ca841f00ee54747df42f18c961d2429695d3185a06dc2af847d090211e423084f707f210f42b082f1248648f406a8397092a10a4411883085e31d2429684f72ba630b40db81e50abe031424082f123dd2a4e5f38da305c61d2429684f72ba630b40db81e50abe031424082f123de192474e83eb8d9a393a0c6c1030a5a4c84549818d03ce30b41f58cf51703309466943eb82062a4c0c681e70a5a30b41f54b198206079c29686e287d74c841f58b8118ea1af4366849b0dee394c3258e1517562c646eb4c759702140435c8dd3028a2ece24d8e530c9632346644b818dee2e0435e86cd1c752e0628086b91ba6051437b864b191a2f146e285f7138d0fae37b932107d6126c7298ddd14c65a5462143eb9ba217dcb788c62831b2a4c990818d0d66040c5c083eb176630946fd4bb38d66309437b81211bb12e0637b8e3d0242398a0c6d321031a2a4a1f5c49b0a021d2429695d3185a14c40db872d0abe05140c384790a16115c9ba885a831b31d424d86f70206394c0c686bd0d9a0fac3258e1516e62c6468043eb8a5a2e043598b191bf236c461682e3038e2bf20c6cc750936394c2c486f70a021ae4081852d1ba605140aa818d07d6192c6ff8c8d1ad22eac73489c70b3237d21f5c49b1ca60fac5d9418d8e9214b427b95d3185a1b9c2af81870bc611e40c694b687d7126c72987490d6635d4ae9853107d5394e1db85f7296d35d624d86f70d6635d4210885f0a1e39a41158c429c9f1d2427b8d918c121b9a63ac6f718ea1af43668d911c77192c70a8bc5163238ea70ac53b191a1c840a288d5221e0ce26c8cbd11632397a63ac6f70a02040c3a486b90a5a374c0a28c750c9632345e289c70bc617dc37384f71b893236363853b093a507c3904c758dee1acc5e88d911c82108424e885f0a1e088c7344a93a64232346d78a92985b1d2427b858295273a846168a931cda3924b4a8c749b5f057419a834f06a22502646c5951a1e16547508c2d96ea381c6894b5f91aa1c8a4a0d7710206057497480c7085e151c4cb4595968e040c296815d0e5a077c371439f82061d1435c86cb1ca60d641a986ff073e1aba1adc35b02aa0cd21cfc1550d7205b4bb881030dfe0e7c73888bb0b2a007c1eb8940917713dc5ca429191760a442cf8e570dee29b45558cf7150a339a555ce612daa38ba1f5c3eb0a1522ee1488a6d02da167cb958e4b09f339bc27c8e148b3f040c29686ff0c8a58d2148c16d02061d145af82910d96393c72b859f0cff079c1a983130715167e3658b7f0d6605b4365972b17924c7497b8e4f02061d14bb8822b0b3e05140aa850b0a1e14c420f88bb075e19fc1ac8333059a1cfa45dc6b3115a2204a3b8f2f1cc1167e0b686cb2e562f2436781030e8a0cd419e87351b5d0a460b681030e8a2d1cbb88aab16be30b437b88bb17920a445e78bdd2d2a2842148c6f717921acc98e92f7115a1f2c4408e5702da040c3a28b472ee208ac14881450a16143c298841f0e7a0d642cf87110a5a536c0c3845a8b3f055437f88a90d5e16142cf8c2f875e19fa148c16d02061d1419a833925d2374c1ad8257281e1c44148854d00ee1ce423d90c691771bfc08186b926425dc45a3816d1ba622a4357858502aa1d147298359117632341cf8e710b2a007c6174c8d89365bba617c1450dee1d14359852d263a4bdc285850f0a62107cae983d70cfd22ee37b86b3045622b444088bb0b3930b65af816d1a2205b40818d0f16ea1accb5f85e31dba13dc2fb8cca96bf05b40818745168e5dc45af86f7185e30b4555c1e7135e0d4cb6d838d02aa0ccc39d854d133e0b045558271005a081cab184a70876022c7298711218d30be36586cf19222d9458c8c8c985b2d7c37b81030e8a5dc4359852d185a2f246308c9116ca395c61884211082217c4288df5095e1ffc1d780ff05c6)))) (q (q (ReplayFast.packedGroup 6 0xa3c2638121052208b2090cd2d0b125d643598d110fbe0bdc69881211a090a46081852d02ba0a4439686ad26b215d4371429182061ca40ef857a845b5d6426381030a5a15e429887d30522157c4b380bf018a395cbb6814504590a46bac81030a5a1bfc0ae872d0d5a0bdc34c889b182e1c5c228819701fe4ac2147c28f02924c840b68291179a1acc5ed839f09962ec2148c2910656040c3a4852d1526574c35085310cfe05145b886f50d665c945ba4291820616543508a9306550a3e0b6932102921acc147829105e20e7e08187490a5a4c8454995d30d4214c433f8595028a3a84b928d0e85230a3c0818749098e0a441cf82f70d421b9c2f18fad10f630121cfc28f0522165437a86b30bf60e7c43d8c43024230e243dc4cb09ca286a1cfcc3b09963192148c1030e9214b45498c2d2ba61a8436681df0a6219fc2ca8145030e157c062847906ca115c19983af04ae0a441158f2f10f6221443687d928a20a2c171864b0c9236c2148c6f50d665c94606428f873e0a3c67a8cc705221364517439f99ea040c3a4852d152630b4ae986a10d9a077c33f8595030e157c062847906ca115c19983af04ae30241158f2f10f6221443687d928a249444a1416d829205b44e3816d0206052445d832b94022dc20b6d321029205b469686f502061d1426386b30a5a15e42c185310fa615342a481e512ce395c69d850b028a0cac17b8d77182d0cae19a940f067105b60818149117605b467a82f195562a242658a5e82db052426381030e8a3b742f1852d26420e7c0b686ad05ee0c041958a6f1f5a30342c1849b0b123b742f187450a5a0bc427c8359139e0cdcb2e8647028a061c2988dff0a16107c42d845710ee22ba1cfc149098e3b742f1932102da0bdc7d68c0882db1b2c35c816d11520e7c6e94a0195ca281c2658a0095cb13942678baa955713942678dd885230a447204aa59c7e29f426c8dce948f29842658a8a938f2f3c5ee84cf142122a60b68b472ee2040c34f88a91ba5259e7258e6f099e2a524a5d55306092506b2f8058915f0ebca6f489b82ba1482401d1d90cde486a347c0b7016a0d9233fc1030e5a1ca40ef94da89f31d1429685790b06153496f44218b121882116cd3b0a1505269908421020608b43a681e7029214b437f8cf50cfe5c542fa86d5116620ec42c84f90d5a1a6438b86451296343c24d84af01fe1a3a27cd7150bea13e4750929c8cff052411686d302061d3433f468f8e9a079c2968193028a5254a6d44f982ba36bc401422d829208b421082f7264222bc27c8b62884310840a44639858a0d9227cc6b30c7613e2116c22d264205243598a4708421acc27ccae51829108637a8e94845b040c296814902ba05b419a833d0672095c27c8077084205bc2b093210d6618e4116868f0de65aa48e08b628d1f1acc5fe422d8bea1bd444d822d17be1b0c94e46398bea1acc31c94d11b6918e62fa889b18664d3c5d34421a642108431c8c5f179a398c11586bf17a518e62fa889b18c64d3c5e84421984e36345cb85f5269d0a3e37986f51cc5063624d84991b2505260c6828f17921a64081852d0dfe05243228717084233dc6888df50772339a210c1030e9a1d14356852d02ba4d64290854b0a8e15d403a8435032a5db401080b7013505265e486a10d320bdc35681030a5a1bfc0a481e70e9a1c5c60b8cf712825d644a584211d0a5a545524421aeb2040c3a681e70d6614b42c48d3117ce108472b875f0d1e20e442f84af01fe064c0a286389297057470e85209283040c4a5874d03ce2f2453789af06a65b6c2a7838d0e7614c432382c71a5a05142c48d111cae37fc285841f10b620f4617956c8dc70c042cfc15d0dc505265e482f70d5a167cbac81491c621f7e3598d111cae49cc225cbe71a61052618086990d5a040c296816f0dfe0c640ae93590a42152c03a843102625ce418886e3006202442ba85732086112c87e913724063c4c0a494128b3f040c5378c1719ee5cac2cf8305060e08ac0848a108b3f2f2435987de851f0a3c2cf42f18036046cb9b428f82061d2429686ff2c6a18a418082f1051e079c58c8c2d028a057467a8c15175a126c66983b72ada20e497b86398a1614c448e428f85e218e4081852d0dfe58d431486a1152633d44e38ea1051e343a31cc1030e9214b437f96350c520c0417f86ab0d421ab4537863903ce0d4c1c5838d27ae250231cca9319ea18e45c08966851f126c14749679b3e2f8c6f0822b05c60edc2fb893b0b4118e6bb08c6b09320a3a178c1030e9214b437f96350c520c0417f86ab0d420bdc17881e7163230b40a2832d02ba0e2c1c693d71282259c55582270b1218e2555cc0d0936394c5d98c4292cf30247b88b70928314b46168749139e432c163866105de022c7ca858302361b940108e4685e3040c29686ff2c6a18a435082f712ce2dac4a082f115262e8c612822b0dea0bdc5e14a938e9213dc88642f1981a0bc45558b7485e30bc45494b6b820614b437f96350c520bdc3568a6f11762dac5f28c259bea0edc5b64be59ee22e8e6128c0496d72dd46068aab999628cc1db810916d529be2a4935892cf040c29686ff2c6a18a435082f7138e29bc5b88ced18121d244b385e30dce13dc2fb8cc692cf08ac2c486f50d6633e44b38ceb10f61b1c24e875e94df29bc5b84a858c92) (q (ReplayFast.packedGroup 6 0x15b42fd8d0f15c23394bb38843020e072c1d987b102fa060c6d98505210a45a402792d7022d36ce220916c8a1728ec147874512de160c2bd85250a5a14ac298854f0a9a343c67a8ae119ca340c063849d099e041c257883910864bdc3d8850b0a1205140a38ca91a4e32fc0e584410305349e1a9838d05d226ba400c6cb14760a3c3a280c11b5e15246878d031b6a1cdc16388010b0614b43928ca9071a36cc65f48019b6a196c69387451b5e340c2a48d0f093a14c426384f719a633d44008847261d36d63a28daf1a061524687849d018a02dc51d828f12de273c19e8d8d06b232fc6548db30b06131c27b8cd319ea20043ff93c89b6714b467a8ae1099e072c6da4daf8d961ce416995649b2f010402e4a278d9e196c39d48b582164f0a42cc83910864bdc3f2850b27860c1c0a29603195120061478745107621642fd857f0a621524687956d0a120ebc1d983b7083e33947748d208bf714ac25683b319c9179e2a7857e851f28ec3a285fb051e15e46818cf50932131c5138cbf0bce1ce4ac982d3067a071c4b7880125be53e45704801900234b43a285fb051e15e467a86b509ee334c5138cbf0bce564c0da873905a60d7419e86fb017211ec0f589972e4658d43149421091a2df43218ce49003179c1479593144e0cf451d8cbf038e0dbc40088b524b6340a513c5e7051e36ccac9428f8bce25bc2a68a27051e32fc0f48dae851f374c6968d030d860a3c5138dd31a5a340c36185492e4615cc2fd81c70e8a1bec45e8807273a2df451d84db1f2e1c5c31486411b2e3482513cdd3144e0c42147c28f25fd289e6e98d2d1a061524687849d0a9a153c29885e70e8a25bc0f481e706ee031c51d8ae10e4a496c65488b3028e289a6e9c5491a1e15cc2a6854f0bce071c3a2896f0dd6374c65f81e903ce0ddc0638a3b15c2305408287251952375e98a92ef27851c9639d82cd0e4a0cdc07c81669ba70da42b985e72e3137460f48d8c8bcf1b2c6968dd1197e1b3c69386bd0d2217ec0e387450df617ac36b88bd100e4e745be87170c5219043218d2119ca179c1dc8cf49ba336cc68186cb1a5a28ec26d81e715c21b3c69386bd0d2217ec3a28dd10a925c8c35894e71ba6550c4594dd19a061b2c6968a3b09b6079c57086cf1a4e1af4348869f0bf61d1439f85eb29ce22cc6e986291ba2565c28d97232539374e51d94eb1952305417c8105295937463658d2d0d621a843148333291632a22fdc7450a5a15bc67a8ae11476041c2fd95932aca340c35e86cf1a5a1334a508d270bd655322fdc5fb1b670ddc6d945fb99ea1ad42958ce50a4a5c8c0e38cbf0bf60cf476445fb8ade1494b918cf50a5633943a295932aca340c35e86cf1a5a133469385eb0bf536ce0f38ae1147607a40e3896f06a63634654854d1b661a7c3658d031a5a136c67a81071b6a528468788430a4a14743d896909b67079c570835319521be44b781e91b1a153451d81e1038e1d14b15865908f636cc7b985790a3e131c6878cf51b6b126c08384af25fa4c526d9cd270a5615dc67a8ce50dd618d469684e71d0217ac94e4daf8e8a363439d95930716368e1c48d95858e51026c6c35706aa031a6bbc74506aa1cec16393ba9aeb15242bf4d3b83a215aa649c62b0c6a38ba648c2a9054e0b9c13b4c7f8112578263ac04500bd31ae05b93a698bf01c403a852098871a7c35080fc987702ec05e83652eed30ce06b809a985f079c7ca4c2ba66606d40dd8194984f10e40584c258b2208bc2d54bfd83624c025f3c199032a03b43fe4be5805e0564ba2428b84b60a2a5e4c2f917912f8e38f918297bf095c78a4bdb80e201cc19c4bd3a38e408c8ba4bd1a3ea481438f9208974701d45d14bcd979a472c81b827f22fd2f365e6827b050240aa5e6d01904fa45da5e4c341064919fe0ad867e978b1c5c9e381949787157428f432384b60c8a5d9c0371e252eb60dd9300974f00a47d74ba3873a00ba5cbc0e502512e06165827695032a045b24b6b8c3a098a5b1d44b01612d1e35b95c096330b3c122415382a6064c0d980fc8fbf14a43ef4ae5a3f2485c38f921a8fbf12940ad87df2e1614823efc5290fbe147421a815b2571055e0ab851c92cf259c6604aab8c7a0a4a552c2212bbd2a5e17c946e952708845734a8d9b1e0d046a540f781ee1aba544c0b7016a0d8a540cc2104b63242333c0b70172199a53dd24b245a1c7c9244a199c6a2862538c34126063cfc1934a6f812a52c2531c6b7254d291e1a08c9e94370d041914a199c6e14ec7214a0795022a3c29d8a8286f355741bc4a01952e14cc54649c7809e046a4b3c3411955250e2969634918703bc07886ae915f0c343744873821221ca454c52f11851f7e294851a8e530be465146e38112065233fc4a50a39177e2ef889e8bf718d494e459583860d92271c2e5114510b61a78f42873f10b41cf84e509962a32216ce4114fe13646e8439f9bba133c531432ba6b2265c0a4c4a3086904860a48121020614b4263874d25e50a3e14784cd09ce2a22178caa5148e13942678dda82db05b4863429188b605b67d3842d0f8504860908149264205b2116c4e309de29c20b6c16d045a13342738a06845b2f1426d8a0482db08b40b68589051f38f426d8a7a82db05b4675422d899a139c518416d8d86136c50c822b2bc50486990814902da) (ReplayFast.packedGroup 6 0x4fe602883d8a7ef1ae418b8eeaa7af11fc1fb53d3899a37529e5c5331a254d869ae8801158f00541f149f593ea2c6c0848ac6959757d49b08acaa78f0d046514bc38ab62f0c06353c581f205929dfc0df00c54ef606f8060a763007c01683d6a74f0d049384ef38c5e3bca83cc10b256140068009078a73f14b43fb4d7d884618bc6be8508978702fc05d807500e22f0a846c27f04fa42329c3c6b329dd49ee321927aa6eb1a8435585d6a6ab18dca1050778c7e17fa807d00f20ed4d3eba188e0a69302f405d88e106b94d1e059801b00b14d0e9b783e4a67302fc05d855ca64f0bcc15053158c7e4d22181c02d00560c0a987c63f0b5139561539457055117f62fe8e548fef1bec3fb52ffa5fe4c2613595d8a5ff00bc0b19744a5fb10bc2a3851a85fb0a9c06d809882030bf4080830691471ac42f588a2a5e7053c1c752ef942628bc08589e4a5b3145c94f52b7a88e1762643c227256d31ee643822316c92d7663d822316b94b5e113822117d14ace11392b2a5ab1a2c18252b98d761ae430a52b5a6523e4a959c6330b4222143f29469256d32161478c84a55b1db494952a7902a202a950c0cf1cd21104a9a529d83562e5a945c62d256534de0228d369c871ae41888f90953f2c7c0848ac8940f00ec7214a01940e280454f5275836e06c4b994da386a6432cb2189cf0e8e368c6ee5273887e3cb2938c6f924f949b61d485130875496e13583389cab089c72a52598dee229a929c6410b55492606e81ec88b31d0c4e784592d1d36562408d94950b17b4542524385f60c1a8f4c46508d247a2916c715032947c6292852d02cd30ce38a82a4971700fc6194b519716089c5a84b6396c60e7405843cd893616241dc957308460f328e5c49d11f545d6240942e9fef472c8ba8ff6a3d718fc2d851cb82ee3fda8e0c1a101a61dfa8bbc65d0cc2120439e4933859a09da3b4c6f50c5645dc4468621126619dc3b4517791b222b433a8722a23f447c8c691dd049a46ba88fd11f04a6093c8d0511fa2f609448b9500d8e8e363439e4ffb9ff605d40b8900c9ff73fec0bb911ea0ef41dc7ee50818042017283ccfe120f205cc8435075a0ea05cc8405077a10605cc83b4ff7a01605c47fb517582ea447275dc6011d7545b61108223190d45ae8b58c1104422de28b5c22704462d3a75dc5f90bde3aea8b4c0e90251459e109826ea2cb11e4a85420d841a1724122513784262602887c2bb0ee944360e08134a18f01ac0348ff4a10b067ca2f8126a08704e47eb5037808a017420b85829673204c3b94233808608dc11986410b512bee59c89f503a62bea815c0dd036607ca811c7490b053bf60698efca033459c8b24fc18b1a18142d542c9841a0b241214fbfa656010c05b80589f7b092406081348237010408d4b0181ba07ca57ac01d00b9294e23b83a307ed2376adf82e511b9292652481d303a227b2524ca49039a2bd24fdc9fb1b5a294c0e68b0093f727ec59f81cb153d27ee0e981d113f53ebe163943125013cf61ff8f3c9f5b0e74b854f998a4a152428e4f7185a209227a1c5470af13cfe97793149cab3cfc33e8e549e7f54ec36b4f318d52147429083ab2e153cbe9fc84b49e531e6c4214f1388f210ca432c541029a4d6c4324ee98c9a4f74764887d1da70cf444f94c49d9356fc9c38f24845308a45734ea98d6256da751c05117453a863a484f70dcd3a7e2df85b7241d3a6e0d88164831f063c38b48278f9e209a3aec395007a1d72562c43f15893a061fb802d048d39f60d684b9172d39c623895149cdf119425d95149cdb03742c14e6988d60e5c1f14e5381e64bea727c1ad1da5390e1c983fd1c8312ac1de4e159c2a1ffa71ed3c31c77526c9e04e35867a4fda718c2271f0922f697f88bd100e48fa717d1fd0b7e47da70ec15d0669385679483249c23561c28d432585f20c926fdc4990985379626f96f490ff1be417c875e8b87161c31988d511ae236443e887f0eca170a6f0c52b2ba51c0609c87009bbb1d1cb9848a9812a22a2616c52b185910863168420913714a444d4dd38c5a514248ec74d123936d632195c69b6718b4a6f4daf83863cc26bac0cd285132fe3a18dae8cff14a433f4c258c823092570c6b72c89274e029957a92df1acca99493d80a64d5245cc1a11f312006029954a88b31b3449e445788b21c5422b4701833e2e5a2fdc0432611142e142850a850f57a49e142858e020a1414388b88a17214445387ff25da5c741b9428f85d20b9c063417d851e0a446878d0302fa34b43618a3b19ea1b6460a42918e8a14946ba417d94760a3c3a286cb1002142c26384f719a633d4681849902fa32fc148857f29b65b6c292852b0bf62b846548d0f19ca20e44218107028e4bdc3d88fbb08820602148c17d197e33d46818a3b0a62152468782911952305442cc92d05f2274a148c49906a63054496810910b105f651d817d15c2072c6d9417d9002142c67a8745051e05f42bf85491a1e13dc66984c712de153c2a680c70df60a4467283b32c6a18a46fa4291ae46343c29886b501160a443148e1125d136ce400850b19ea1d14147817d0afe152468797230a62340c24c86b5098e28ec08384af1072210c41e92f70f6214240c180771b660a4431488a69b671104672417d9002142c6818cf5093213dc66984c714760a3c292852d0a56))) (q (ReplayFast.packedGroup 6 0x119432885b51fca106c7f0864d1fd519462b381a3038e14c47ee84650cd63f9420d8fe10af612dc7f58651137621a2842cfdb1fba0e4c232805700ea0fe456280a908f242147f3881d1f9a037ca4e944728ae0b147e88fd31fb216fc0d093432805421605484791db30b1ca4e4b6b903e3f6c5b58fdd08ca39bca8a8fc9096e44347f14b6b8ce219bc7f28fe716bf171c529493d958a3f7ca1084630929234e23f80a9058e4d1ca4e48a38b6616e47f2841b11a521a65628057103a3e0c7e68fdb03460fec9b8485585722daa400c2c70cc11afe40083e282571d84a7f40a981520fe40958fdd018602d4a2840a98152118c7ef812b1fba1afc7f08763882220a235fc0a908ce3f8c0e18fd903823f240db8fcd037a502c5628569027a4f7c84240a9958a4cdc7e8819b1db221a44518fcd01521d8c7ec81bf0376070c7e4940b1fc6159c49e945d1fc212e49ae8129057a1e5441b88550ff6125427984f1286a18d4b7086bf16bd517609594651fb924f60958fdd266e3f4405a813d1fc21044a524763958a21a405488a31f9a04ac7ee93371fa201540cd80c3016a0aec76a87b9127a3f240e08fe30ace4f7c0ed945d0ec54f7e05a80c106d20dac1798fd48ec707043b18fe2927b4cdc7e88055158a02a40cd82bb26e61efc0958fdd0482004ca32893d1e6b04f47f040a9958a04ac7ee93371fa2030c036806901523f7c7e583a3037206ec0de8fc91fb23f8c3c884b907de10447f04ac581a652da434c5b302563f7440e8fcd1e6a104c20684111fca3f6c7f0856910d204ac7ee8a53266e3f4402a819b01823f7ca108395092a20cc417880f0eea2b1415a82af1f9e3f4c7ea8207052a09c279ac12b1fba030c1fa486980da5312095c12b29a115161fd8f3a825711940958fc903723f2c034819b266e3f4402a81b31f9a034c0df8fd905763b54434937326de07047f180c301820fe46aa8fe1096e50d41f393df0e3216cc3328fe68257119499b8fd100aa066c0958fe111463f34069854509823f8c0e181bd1fb23f2c15d806926e64dbca688d5587f2106c20b8fe51aaa3f6a2a2c8a31f9a034c23293371fa201540cd80b529a63f640dd8fcb00d23cd42a2937326de0f9ca6fc3f900c1151679a88a31f9a534c7ec81c31fc6159c23293371fa2066c06182bd056a0abc7f38fd31faa4ef41fc83e7103621a42a2871928553cd60958fe1266e3f4405a8f34a9a7228c7e6846501a604ac7f093371fa202d415d87911e6b16e4a8d8fe491474cdc79a412ba66e04ac79a8fcc825712ec1ff8465266e3f4402a819b1db2034c2b4813d02561e549af881f106e21541f183e727be125427980110c6a4dcc15788a2825704f409554d1816a0182a66c21304ed53165298fdea97b0344a5bc81d1f99519606180b528bb1044a28d57500b9509e3ca881f07cd4cde060933704851d8e05a80c100b2007c3b182431fa11d8e7f0881d1f9a04f47e481b91f9602d402c80431f9e0aec3b1824f1fc93fae25b8e710a8a21a440d47639efa3f6c03084131fba034c3b149a389820f9a40ecf35103a3f9425f8fcf04a6268c7ea4f359fa220747f28f351fce509c7f58fd4a84f2074a134f359fa23cd4a328fd49e6b0b1ca28481da96e3f7440e8fe728ba3cd2a5bc413156952be1ca8ac49e6b3f5c79a8fd4a95b0b0c7ea82d128811e460d58053001e4dcc9cb87bf00260902007c00d001e1e4207bc0f501ed52a63358fe4a94b01740218fcf049a4ef47ea549d81be031aa41c1a105621dd2a01c06b056e4dca7fbc6711fc9173ea4480d300ae118c0368ff71faa08342e793730342068c0ce8fd91fc63f2c038866f1fce500c7a04ff79fee3f8c7c194251fb6037c06984632af201647f0801d1e7a20cc9b78e6f25763f227fbcf83284a034c2318567092a20cc9b78e69096e55e47f045cf88c60e5c9b783e50b6639a4069805700da08342e78fe30346159c26087751daa3f2441788692906500433780b701723f2c7f386650a0a1c642a145cf9fee083402b806d08c6034c9f288230eea20bc2e780d308c63f8479e9425292b106463a45cf88364b2c7e785cf1fba52542b08f0d00c23f6c05a80b90ba64d4a2e7cf2b0b9e5adaa4ac463105e3c347ed942507f61252106c2ab055a0abc1598fd31fa208347f3548987f63f6c02283f900bd520e23284951efa5092a40c3e50b723f92a36c4691fcd51ae7e782531fa951a61f780b900b95176a2e8fd128cb12fca2fc24d1f9d517640e8fe705a21724122801f2529207640e94378cde3f5240ecf831fb611cca1b957f1fc2545440e8761029e3f3ca2e82c328a151767e882bd0b7e07e412054519dee0e047eb54418cde3f9aa1bd4370f3e3f22a1bc4bb09823f847f1841b286715cc27d542f8ce23f52a16d6b300b949b623c926ca85310340314ff7833e06747fb8fc8a84f19b47f250e18a2e4b227fbd4011f953fae1278d8f829e3f3a3f5c7eb064932f62059510994f02240cc438387064fac7264ca59fee52ba5abccbb06823292557ccbd0682329a4b3c9671a612a9e553827f04f63fba553cfeb04fa438253fcd8f15fe042c6184a05959629fa4f1c9e3140a2abc0848aa6940b04140838b5693c728144f1810b13f9055e2948156a843111c21f8fdea83f11fc78f85d5005a0fda095c19f097604aaa09c0e51279) (q (ReplayFast.packedGroup 6 0x3fda07ec00f1fca05440a58fdd001e3f940968fd10b7202a41288fd48153052c7ee812b1fce003c7f29347103a3f3405482c701fa031c7ef8ac508ca100424083971fc60f942b3936f106612543f49424841b003c7f2815181be50ba0a5c00f1fca04ac7f388d3285d04b60078fe52b3a5664a35412ba952003e0968fe7001e3f74057c413014b5444010805e801f04b47f3812b1faa0834562881d1f9a0af47e4819f00a6119407d8fe10836003c8218c7525963f6c7e780af26e64dbc05280ab11463f42057c06b1fa609347e885c90495003e0968fe7103a3f342e78fdf08f60af47e4800f015202bc2608fe3029601a47e592fb0a2e3e542ab414b903a3f3415e8fc9158a04ac7ea820d01f63f8420d8465033e014c9b9936f014a4b2ca2f8fd0815f20747e682bd1f922b140958fd5041a03ec7f0841b08ca067c0a580af26c1052e0958fd5041a0af47e48465103a3f340cf8ac501f63f8420d80110d7e02be1fd80ae81f711940cf813d07fe12ec07d801126c104b6095943681f704f41ff80fa82574d1c096812b1fcd04b640e8fcd0152234c07e8fdd0b9e3f7a095d3bd1f063f6c40e8fcd08263f7432885cf1fc642147ef40fd88f63b6207dc19f09761afa055c46507f6354a052c46500c23c3402f80b71fb6007c1fd8393048a16cc1f24017873632f2007c02b01f63f7400b8fcb001e1184238846b0ec23f8a007d4b7014a04ac7f380fd158a003c0a58fd101f63f7415e8fc900a602ac071801d033e1742095c01d0cde4b347ea40a5801e052c7e880fb1fba0af47e480ab014a05447f385bf0f223f641629436814b003c0a58fd101f63f7415e8fc901c60294a5e8fd5058e0b040968fe71fa61e4c2df812a82a3003c15e8fc90156038c16982cd1fb23f4c0d59470801f2b1415e8fc9001e067ca5b400f81f63f7415e8fc909763f8402980ab0cae003c7f380fd26e64dbc0a58fd101f63f7400e8150801f052c7e880fb1fba0af47e48053015616fc00793730f7e19bc1208fd503f2363a007c00f1fc6005c7e5802b00da3f7c23c87528ec33f7c3a9c5170875195e05b8f588c3311e496c400f801e3f440a5c029295a090a007c0fb1fba052c7f385bf057a3f240d684c10156038c562800f272d052e0a58fd5057a3f240d680fb1fba130405580e3058e2b149cb80fd802e3f2c015802900d601b47e980fd1fbd052e15e8fc9035a03ec7ee84c100a602ac071801d297a20747e6866f1fce052c2e8d35d0efe04f440f8fe102a3355402f414b805201ac7e98933002e3f2c07d8fdd057a3f240718319065e3f6472787531f3d03f623d827702c610ea00bc0fb1fba0af47e48053015601a40d286191faa052ca5e85b3002e3f8c26084710efe207c4d183e907f20e4c057cc751fb5005e0578fd9004618647ea80fd015252f42e880171fce0514015801d0e6e50ac0a840af8c3202bc7ea4619802e3f9c01180a9058e2b14a4e85d1802e3f9c15e8fc9034a01a407d8fdd00a602ac230847b09021dfc7ef8fe3103e0e5c260948907c505461b397392b01052e07d8fdd08ca3f540578fd9297a005c7f382bd1f92069403480fb1fba02ac071939709823b3c7f140af81fa52f401481510ba2052c0578fd282a303ec2328fdc81fb52f400b8fe701fa3f4415e8fc9034a03ec7ee80e30056031416982cd1fb23f4c18f87a50ba2054423587a0802f2b1407d8fdd08e60af47e481a5015601a4029877f103e1df43b080fd1fa216fc120866f002e07e47ea83e51f9e0fe440c40fd81fa00a412340fd80524cfc07e42c38e6e121207ec5b31fb203f47f285c90585052e07d8fdd057a3f2403481a501c602ac9cb84bb1fc213047f180530efa187c9f2935b11720d240a58fcd06d205bc3bb45d181f63f7415e8fc900d2069407180ab272e12ec7f084c11fc6014c3be861f27ca4d6c7a2831f15da05bc45c83690eee3f32161c0fb1fba3f9c23982bd1f92069403480530156038c01580290152519c7ea94bd04860b249f2877d018a3f4c9ad886b063e0544280843b1fbe1874a0a86571ede3f8a07ec2bd01f605142f180fd05a2186207ecc4326ea175c35480fc824f02e41f740fb857a3f2405580e3005603ec230847d08ee11fc7f18fdf1fce06b40368ac5272e12e47f0812707e6103ca54412781f611f47f182bd1f9211840d68ac501c602ac23b8fdf00da4e5c25c8fe108fe3f9c1f68fd70cd63b947f240fb80560fbc07d8795106e0fe440e840d08223f347ed8fe10ad224f45b58fd50586234ca3640fb857a3f2409380ad034a3f2c07c80fb05863f540158edb1dae0fdc2e89440824f0af47e480e3024e20742088f351f990b0e15e8fc900a602ac015886905860b141608fd11fb23f4c0d5806b0f4e2b149b94869804602a4a4e47a78f7e358ca7f47a58f4a187c3e781ff118a0b7c57647a18a0210ec7ef42bd815204d20b4c33504ed02be18c827681570aac01482430556008c0548fd1055e3f54a4e8fd105763f6415580a901560d9c15e8fe708f63f7c23f8fdd072e12047f182b51fa60abc7ea82bb1fb202bc0718319065e3f2c28294150f421e9c9b7816926a63f6c7c19489290102ae15e8fe708f63f7c2408fe3056a3f4c15d8fd9015e02ac15580e300521c6413b8319065e3f2c28294150f4e1fec2a18567296d19462b381a31fba) (ReplayFast.packedGroup 6 0x128c01754418abe1d1439d543fa3aa12ec878523988ca11a42319238a86f0e741e58434a86b010c11b4aeb81e22baa213c4270b0544662c586491af9436e3a28578856b2baca2d85ae8093012411b42638de61be46b241ff83fe0ad413150d9a1b206740d290daa1b3446486c542f8d6e042caad542d88f610d27d0c5451f423dd247ac07311e934ce0348d32990706ec19693c498cf320c29d8c66a83b5b247554445888a10fc3105313a6261b52851c35306650846108805ca11b02b484644db89b6428c51e84cd1461428e26784e71a09136e5178ceb09b633da846c00f211a427c33790a2a83342340074be197c20d7aa0bc73b1b2a1cf26e2c191033214a45d64a759b8a29d2813c06b00ce409aa05c7472a51441625b84b92209500e0de8479263600aca2553e98c86117a9efc2272a7217a4b8453d58c6631624a5c2270bf2252a9cbc47b2a154dc631a931c9d27393c2f0436f828a0dba62cc5f91f95287e50f93711d26316250fca152ea6287a9b8c4eb2ea94d960de891aa6c31ac4aa753078c0e551a70ac8710ffe074c70a9306a68746248ec824d2355385671a856a86df38541b74f89836a3562631c06f05412b2e1698362940b2b2c5028b21020a318a645c6331f9529ce6128f88943b051c64593c29147228c539810b14393cfe9e181cb1e7d2a7ea9288e6944b289454f8107020a3182512ca7d13f2042c512533f868230026dbc2e51b6d4556338866b22a94cf68e8866f23f94cde17c8bb9844e2ee297ec5af081616aa97cc63314d50aee15d82b7233d4bc6a4d830896af2d5c692412f81ea04ba96cd74325e103ee06980faa4271b1cb5751cd8c564fa2145c63105153d0e2928f428fbf00a43ef41218b2e04828c0c46b2a7d04b6295812c8a8b11942a2517981be50b28bac52525f945a639b9174a1df01bca264e7d88f650aa738c13b1cf90bc625b8e70804f009c17850858a5642126f0c7491bc13b663a28ed8a18f019c863472583724cf21acc3590e49266637b899893a70fec4e94bb98c5a2ee26c1c62d1b05381e3798e06a1bf1ad4b324c3b8d9a575a3efc01d0fbd0bc600d8c3a845b08b417850cb8aa65ab2842c74d29ed41aeaaf8b96a08708d411b8207186540e606c8fa8a05f0364ab7481d8a2e207280dc1a522d106260dd940e829706f4076818902953b7e09e8ede9fef10649414feb859e09227a7c5871e9e1794b138a8a9fcf040c7f2c6432da52bf61728afc9fc71ab434f96db0a2a2262693c7471a4d11be3a3846e916322c4aab43218d9a5834a9083212a8d3f8633783729fbf1824a604693836e1a4a2ebc58d2a4251142eb41c9839209927eec64d0b8654aa7edc4791f4758e421d4ec788a25c2a762c74d0a5a160a761c52b0fed38a607f8e2893471ad44d14e8d8c8653aa71bc637114d372635d952e8b4718dc909420b8416168c7d144b5821612d22cec59d294e3f526e2c64b0c9a3b0a53acec50c923b1a22ec5270c7e10c41e4845c94b301f4933829291430b8445044d78d661ad46e543798b2609da116c37909ae08b21bcc37909b6139c6e2437994ae133452c411d86f204746e48a7509b238da553ce8d154e3fb27ecc0e103e53f5e18183a69fab0be41844f25ad563c927e9c2272d56217249fc423127e18827e8c6b5266911be237873c9f9f1ac49ea4fcd86a611bcb6d4fcb844e3f2259cc037077a2ce40404fc98d6e22b438188810fca4b542ce4f9f8d6e4be27cac10917953dbe26995569ebb192ca6a4f4f89921df27a3c6f32d293c4678881950e6e070c16984810abe05741b34f35833e075a788c5290a5a5652772c13f1d99252e17c894a9db717247b84ed98d9e153432c87389daf0f2c8f5446f8e8e0e2c1c48d950e75118623784609d53013cb1c83d69d1b01dc55390df050243ba735c07704fa2f4a727c3a707dd29e61678f46944702dc7a749f5805200b4b29931507ad02b64fa80ad020e042c51140ad94f2041462e40a789e2213441088150f6e0f8c05680a703ad3896367873c9ab3356439e491f827e3bf448f8ecc9c2f11b4a0e4df7832a011c0c9404d809a01240cb4def84b61e926c7c0ed02cd358e0238098948f291c65a43e5ab1e0f92096c6910d3604b26aac037019605cca0b814c9aa70cbc7914cbd8086017a450c5f90c6e1934450959e96d718d47544aed8d6e49f2562c35321952a2e1dc9572850f072c082828694df18cc2fe49bb8c6a385a4d1c1072669228e4518b15020a315a451c10702122b0a276d57d1146139c2768e36927b01d41688e2491a701d423c943e8ca3194481c901b04f640ba462c05300ae41aa45cc70d0711228eabe8e772afa138471f486b9cd614e47464869836249223dfc7bf153a29f42648a8a903b06f478b47bf8f7e5b0c53a47bf89be55423d3c74d26c90a2614487d706091e9631597628f4319042d7479182b20ce414c81908efb12641dc84ac8eef070c2ae47618c86040a3a9c64314dd1afe23381af0ee9195e16994488ca319448e6827f23011946140827d22f1174638781988b9f034c7ae4461872a50621f2cdf71bdd0af6226947484830cbca2c93fb260214a46534211816e090a106c5730c3105461fc8828829714440b3412d8c865392095c2c91e220a9a07ec5970c1d02a61088244801f03f42d9820d001e02a47ea400f801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23526b7c55d037a14826b6c2a300920a926b5c481058e031a52cc63d14b135a629294e09a4f2b9c9f593849917196c32c80c6990b1bcc98f4c3f8932042c97884ae987b14ac2c14c39812a14bc0ca4c3583ce3b12611c2a5255e0122458c4d31161215e42b850e98370d4cba190db0a9e1b2c3a38359018e07a48114baba2ee1cea57ec1cb15f90a1e172828696131cfc0da835c960b483c823921d220252f49034af18172030c0f54a6183c6077494f88f502ba0cda50fc353053e0a6ca058187066d28567c3838a92df1d1c1bd941689d3161c7e944dd89ba110421f903c89bb4804223904089af4d246c644bda9a6065a116c4bd0545085635486ad1d25060e6e58c1b03060d4c11696430a62135c10a8c35199e13a450f84dc89d318cc27c94e709d2131c76e85e3191513a6a7384e90d1a4cd227ccc412d3113a6a7392b089bb539c61e8abb142a07344b742159836060c1a9822d2c86273c56286cb0d725d0c3a38a450a9e08541ac80c703d20e3414785811a4d085660d818306a608b4b21854f148a5d0c6d189cf158a1b2c35c87470df6250c0f38d772776321406384f901b61b94617922d2c7203b46e384a7042a1374330422d845a373a1adc09708ad08b611684e906b51d9e1a987472db635fc39d435b9836060c1168b0506b6539c3b38af11bb629845848633134712644d14b079fc638423b3c7671be50d6e1a987471fce1d8434c869106660d6cb6d873b11ea078c04593171d5255c2582c22d1b862bc674a8767845a379c6ea8a5d187e547c3b38f6e845b08b457845818b02059c180821495e33354578945929f52bc660d8183148a37cc61f8dd51bbe1b0c36c8a5c948b1524a6a44cd8bd24f72195c88f110d060e6e584d729ce060c6b78633065635b47b98183065635bc26687430d72306ca738fe71ace0ee4adc8c228657060c6b784cd1836308c1958a451ade18cc26b94e7271e2bc2195ca450d721d0c296928b1ace0ee46b48633125a20fc440946d1ae23b6435c87430a5a4a2c6b38d73079a35ac2a4832a95e32bc408394a11ad1060e61a818309ae2c143198bab160e0744a738afc975718cc9b04b078c66539c62c8c3c960b30d40c184d729ce379c5838b051be2229a582c83d2782375252fc1d1247d279ead3892c830730d426687430d72306c26b8ccf14be14ac74694e70c66232442087af13ce060c62c8a148307539c0e581070306528461c850b1755279ea7389e7160a5a5455d4a5f94be333a620c10b020e285252fc4d729ce18cc4648841198a0ee47018dd9294e297a61ac4cd0d72306c3a18ded1fce36f431984d729ce30d42fc848f188136f635c8c1b0e863f9c6f3848f1b7937b62668c1b0d7214b43a18ded2516135c37d89430c523314a7388c910820ee466494a71455516e1dc8a549bdb1bec4a1862929fd22c629988b09b87370c2478deca5173a3409041498a923e640a4851e9ee723244208af11846042c9e08d689837306ca2d8cc69bd73dcc28f4c4198824a2c6f55501aeca10d2a7fd4e71baa2974b4a8c3ea58b190c962436d86da095c16b94c8a9f718cca7397489d2b539c74a4df18c5637c2a7cc643023d53de13b893305961cea93bc53124ed516e6028a2b10b233226e5cdcb186e4f4e31994e718b14d86a738c59157534fea2d95489837539c69f863318b2306a6e7cdcb1b9e18cc2fe8c36899b51642668cd4a5cf190c04a82a6899b135c9e994e725ce583c2668c38a5cf18cc456888126c24b9c7e753618c664d84255960ea7a737c4a2c94e70c5637cc9e99748a8b7516c44254f38c8e4e1a9e9d3d31be5380e2fc928a879b17e41dc8423079a380c6d94c3598b230d2a77c63314c5539e37a8c150dea37343438dd91bd2297a08ac301022953862a490daa80b1524a02477d9516589c3be54d5adb61a7c2928e10a9a72ff40cc54d18c7e07d293bc6f724ed5316197891aa97b13047d054b781c256b207bc0f702613ba62f28ee8950b162c54254ad89323f42a54d20b235616fc90d49378c5e24daa53c4cf248148be074922ea94b11941f1549b8a0210ca917c501029948a626090eca36f48bc8db85b92451488e43e87dd25aa2172884d2232211524e04a8643055152263208942989f1d146275471a8e2461aa40c6cd0dd551c62df918ea22b130488a5107a446441aa36c5870bca166a371c1e30dc52fe60278bf8a6eb1acca4951678d5e0cc48b34fcd86a65d0c7e6446f9b1a11ba26ec6ab0d421a9c35685dd09ba4dd2a35d17b0dca45faa34c3cb261d437e86f83070d0e1a34b034e678c16399c30586e727471a742d645918b2208142d54db39b664e8c2104b5da5ae2d72a33cb2d164a14ec59f54658cd619c48f74c7180e256f2633d75118ce31c2a2fc0cf01aa40caa2ed04702ee458aa28d469003e5142a2dc7d9051551662fc9588a8a3090c06283eea84f06440819300a4e31034992501584f64052093c39b081a049a91ad23507f648ea915c447006e0fec1c980ab254e0efa7ffc06700da3ffa4b5d42702511da6325876888e711cc1f3480d8f1a20341df408388c6110424a896b0105489631a92708f7f13b43df5223a44a130425c9222a44b489425d922aa89b12ec7d0544b893a361aa20d4410aad511ea2390f0a1f712dc87d54498dfa1abca22c4a52889511e3379102a88b) (q (ReplayFast.packedGroup 6 0x48b285fc0b7217e0e32ab7c6151f3555560859554aadb0c4c1c455658606540a10ac0b918d60852ab1c74529b50bf633791dc8107033c0414047808e0bf2aafc6f30dea3a1a6a4c6f90dea352243fc49910fd55762d784190b550ad646182b49c5b123471655578d7616ac35187168653181c1945553879e0f1c5f25551882a15e236ac10b29ba585c36a4fcfaebe3f3aaa7c6072ee5553606f82a89ac7153c06342fd85fa358c05b82769b1b1d346c6554b8a4a1472aa4c4d52e3d41ae0d6906aaa8b14643a95543a8fe115aa9fc2e122fd4c9e039806f016602f4993553da8fe053c15251cf808a4a542c14b05a39e2c12a97c2e52a5d54ee6ab8d4b0992353a757c5ef1d5d54d62fc8e589c3318d470c4a278df6084ca7b43558e8e0d54513552f85c22e926adc5f91ab52c4ea978b13093a2c52a99cbcf156e2f744d18a10927f162c0a3893eaa5f126c24c8b22aa5334143648d28aa4f2f7403e8e0eaa4b2e1c2c14b3d967a2c7c2648b2aaa430d5c0b2459b8bee166a5ddc6371775532e31594caaa3f4bdcb8248e591ca229a7b5cf6b0e7d547600f8096aa2b32fc330550b81660172a83c3b314d535463598d50a9ff108c4cc52ab88f61ce283acbcf1c0a01f458f4ffb9ff641d40074d618df21bd46b0471b8e364aac39d54fb836a1cf29e3c91b037606f439e41578aa6055a52ad4f114a9422ea0c908aa5e713f49794cb99a3a4f1c65c4a51a9f629440e98b3c94a32944a7d8afe95170ee4b148a8aa8b7133c4d14a9d86660d9419981bb067127e654e89f894bb295ca2d8a5ca89318dc3198a0c9937326c1a08cb09e9f28c45178a39145a28dc7a78a34a8430314b254e639cc6192cafc51b38b6e16d48d952358dfa549a523ca471a0d48ce010802d00ea512421b4e63abba398a5c4c6f3171121ae4359420a46348c4203840307fe48ca918d235080a1004918524f8c96399217ec2fd0545327667c8cb3068232726e1d24f1b8553ee0e681cb1b5550962af857a953b2a740e88a50a5f318d497c4d8d8dfa36329edc6b32cad293e6e58a4e9f0f5b8c7e84e97a7b63a5a210c4212e06188274ec6491f0d3a0e93f841c90d721ac74e85331d0550864358eb096c7533415049538e121bf438380b116c6254a85fc0b506cd2aae03e8aaa94b75084a1290be87af00ac1eb4a5594aa123c52d54f18926123453454818e965202a70d4e10b6e16e490854e1a34e16d48d854bda40e111c823546580420fca727c27d2979254e22f84368b97172c72741ed816e03040f64295852a254a8f6d465249619bc8f654d589824842a69cf2b287a5a3a0a4c5250291531630294c0a94f48448d885b92441528e29c8fdca91b1be47e8459b8d6a22b444083b70b361a24a3b4ea38dfa14a46e445cda92653249418753040e01cc028839d1d462f9433f963e842f3094117826b0b9a085aa41c021087505a605b81689b0b53f47c182a8935f26bc22b418d831a36128f5c5492c5944863158850957718fc89091ea947728ec36984da94772aec51d8c150a6e33d255dc6010c562aeaa36c5a725052e661708b98a897524ca5b92e68b3f1f7c2cf541d854e59041544b5580c253f49d08b549fc7091c6d2c01f00bd310634f959295f34a0c5d1875295771bd4ba444f9988213e455d4a2394463eca0a9c133026a03d40a94a4d95f259445268da482bf258c7f140238046057a6efc5251bbd21fe35b887e89af0d4c26b528b8a5e4a2a7eec6c51fb927d601289f49e7b034c79e431d81a60c7298ace032629505e0dd94c4a7d718cca36537f8a524dfa3efc02b0fbd380e2c78e029fff01a47ff5379a7ba4de211dc707055208ec15353dd803a05ac38486ff0dfa00fc02084bc8a171adc28553bb8dea5232120c1bb04814e2e3a488ae86b303041ac45c38bf2170a432c1a910c9274e06789d286431814190493f8c5e24fa7eec5f91fb91e4618087909cd70b5c73549f5803e27d29a0c0d12905173e0d185cea26f4d0489b4f3d88ca3cf218ec1a306391d76036875ca6c31be4a5152ffae864bfa99ad7432bb12a163648a8495f32be44f981d3166d375690383fb241d137e6ea84df2ced4c7e34f8214a5e71efc90c4a65876e0ed45324d85a89636127c4c7450a920a447c49592a5e309448ec52af897e4bca8acc74720830d4c5d5503d83ce14b461780ed032932a637c86f51951402e38682a29fc7152476c87452c5a196ca7841b3826a4e6c0d9838a9ce71d1c1a98e2496a72d4c7394f878c963af27b9d161201645648ad94bd21b935feb238d7e82bf00ac00e95d92e8a09a40af80c6955f2abc69546c38d821b0a7b7c109147d39ce51a84e719dd21ae43585351ce523ee24d88fa9bbf07846ef49af8042025a361c6c31a0116063a686cf06a626bc52296db0e7606f42c04ec58d7618fc7614ea98232003a74ac0c12dc92e3637c86f517193a4e578857a9c234f5c79987389c070f249874df3851e07a41c64df18b1a54841cd8e469bdb14b4a724a738c825392194d5470e2a1c34bb98583065215fa2ebc64114e50ca619485d69bcf14946efc54b0afd376e52989409bb34d1c2f194c725c616a26ead65b162d373e52984569b972bec0e581d115352b2e0dd8aca9b8f32f463a85b09b7b14cc7584da382163f426c6c5250e2d35fea0e8e8a9ae702d4aa24d71a716) (ReplayFast.packedGroup 6 0x14bc83b8c91070a543c33d843a9c530e14a36944a99230e14780944a8cf70e14a8786f10cfd0e1633d946d0709271e37f962326350e16297809529260e149f38c3901da025429786411c510e1632086bb070a1a9434d86a30d4e08ec18d95a70052271c0cb467bab8602542978641184a380cade867b003a32442d8955717ca0dfc9ee55c380ea1d4a33dce032b7a12fc9f380ed18710e860e5850b0cf50dbe1358120864b1adc37c863526e20e843819391038e0c921b6c36f01fe4f0c3ed87dd27221ffc1b68f1486df14bc04a93e7032e071c1b743e18c6e0f8286fc6b521bd0c963f28324a60b0734982463d8c7a1adc45353bb8d6e1bd49dd868b25612c76363864b1639535690f94d52205569e35d85af0e0e1abaac2ca770bea2892883c6c51a6143d687a8ae2a0134024883558398a208845e050db89ee436a62fc5490c8614ac3a286970d221474a02873d03760b4c62f808d2b060a4407082a4aab728d42478a2ca13f145c789508b8d66569a788d09f211536be6d78f10a65f14042aa516d890215fa715ce2b2a5638ca63dd59f16c931be11a8f5717ef31bc5fb45118a2215525fbd16d17ed31be1138c7a92bf008437d86ff29fa017405c932f12a51ac63588c6f12bd542e35d86fb0e8e1fd2a50c6371b45522e0e1940ea6d71b34b02472b8c6e1caa995c26b24be2be2972d2e5278521ce36695c283a7074c439530589c24c121f7c58d0c0a1b34723932b018a0b441f7960c8ab30d4c320873b2db61bec5d58801016e0b341c682a5031e156270ac10909c23854726c7dd10760c1c34696d885170b7c1454a938c564eea43bc6b729151f5e170828a8fab4d549fa92688b47089c2d187d525da21dc726868b10b90a2e110828b0fae2a4a889c4b70982444a5cfc2e505c22e7a931c01b2a1546f606e8f7c9e0308c4117802e967b1bcc5028f0089bf137c59e51b9981e302460588ef142543ae8dc84b921d53a5e02b806d08d64dca73fc5f91499372e0cc819501da046a6d3c74b07192bee57d8dcb039a369a6bfc70d05da3c1ca2b82a698b72f2c1108c5a9a4f3a5c6bf8e7e91cb18cc47248db84b60a2c9b58dd290eb152448e480d85ca349a281c6b70df218ac325876929164c7446a93910e4e14145e444c38932132c4dd43e184424d821b8c4990d8a14e426492131ae20dc446a88d711b620ec42488752782130c2b5803b0a060f8440648ef899214e424c921306e2235446d883b10ea23bca505199849a3e0c8ea514f8c565614310514d84324d82884c6bb24c543d60858cf6a1e71adcaad432d865a5022563c78b102a13042388ac72acd3a5e6bf8e9685ab04cc09a801d05a93fbe0da81b72c852a0e54190f51fde4ca48795105a37a4662541c13d15050e9e1d38e10a01344148844a83a0124534994914e94932924541554b8ae63a6caa54b9985ca2e62aedc06100be02dca8c5431818a50c2749cf2b1d260fd2811c06101ba408aaeccfd901823bdaaebc2c92b3a0a821ebc01d07ad5756a818432aa9b51fcaa680609cdb39b403052638c7e498aae9c2c5139d57467f58f71139d573e1fa83f301724202580c70f0ba2065c0d88b00a5034a0485555cda34e11c48d655c9a15a0fec85755c7940a19340564a978d6e2a5aae1c6050dd145568aa91710cde454aae0c4c7186a1efaa8ac4790ab552de15394b70551403ea8a968e9ff73fec1fd900ea8ab51541c555bd984a00bc1189314ab7753f422b55b98dfa149ca7c538d8c56368a982d38d260a239aadac6b92b6956de9ee9282ab6b1bec3a1927aab67132c6d155ad8c7e0f2c9d581f4ab57162c9dd54d78a62535aa3cc6370bde1934a3c55a98c6e51e6a3c872a9cb71ad435b8c36991314c433f8c66978b14bc31f8bc48feb14bc3fa40a9815209125a2cb451cb63222054ce8f01513b063268ec09cb7042c72d55a78d6a1adc62d445b9746116aacfcbcf02162adaa2ad45507112e4637986f9172131e61138c78aa934f0498295489f8b14e436386f32cc23f144664b61844e2d82ac8c22704462d6a84fc00f28320a0484f558f8de659824fec223044e27f2975c0f725d604c2ac6d50308715626386838eab0f151c2178dea94871be437a8a42ab0b107c3ce54e98d8e14ec5c4459b8c66166a6b8cd712425470e64091c318c14d36359934ca44f1acc9134fc384d63f0a8bacc791829377e44388d51bbd317e2958c5f22ea031a631c07318c5024629780912ba14f7604a852f27ce3d2c0ca53db8a5e0244ae752ab82b20ce2913c8a72e024f6a8dad64926013f3e46992aa9ea711f423f873e9ea3154432c94e89e9703b44e34e29938e117a537c69b2bc918b601695e6864b4f0c71483248bfb489c2df91b48beb17d45378f4b0c5a17f27a5ca6f0c5a1bd47e74a6f94de305278ec17d1a5d38e60858e38808f011ca0e4ee38de6229a6efd52b096e518a52eca6514b9279e08489e68bcf1d142f34b0f8e9a377a574c05926f251fc021801f0476010438480451df6278c37f82751e963d4437e80210e0e117c21c8f531dc6110c9ee8f1d02ea2c3c12d8ae8a11b04648464a618902298260dcac518353ba63198ee89be702cc6f95167a76a459a6e5c3691b95252e319894a914705bc4514d55833a3552ac0c19901da2eb2abed67d2c5555ee1708a588b3f14a42cf55739f72))) (q (ReplayFast.packedGroup 6 0x38a4064816f015e449c06f80d7234240749168037088e2ecc98b87710f7219bc8d88daf23460e1c1b582b1130e07646b388cb0ad211948d58411234d02be0b78007234a001406e914504fa1aac35080c9016a3d847b280df01ae468480e8037088e2ecc05787710f7219bc8d88daf23460dac15881d9091203dc83b82648013105c9d04007800e3c348d5400781ae407406f91a1000a03748a2827d1c52032405a856901d205bc0b98009224e46a405793c508c6020c18c83310002001c45b919e81d3045c06b901d000a03748a2827d1dfa1eec41b80e904120e6c1ce91a72352110479e40e9822e03748a2800504fa3bf43da876d0ad2035c80e80df234203247b3808101d211041ce91a884fb06840cf91a3025e43a2104c0d7203a001435086ad01663d847b28035006645cc84c80ef0bf5045e06e9145000a1aac35080b51ec23d9409e80f721d100260bb800881d3001405b80b304f20a0413e9173233e0824028973904dd02be00286ab0d421ab405b8f6104f209f48b3919e802f118c8d440099a864262002c005234e037c8d0866f0ce246c405791ae800b035c80e806701ba451406f91a1000a46ac00b80c9022e4694004843d088246a41ce9165213e14048938173033a0ab40a680e301d24aec87442ad88ca015c2b487a3026e3b543d982dd03b1002623280dd228a035c80e80052356005c71480b51e7a20cc418936f10461db49499099055a00241f184bb0f8243a2156c0d7203a03748a292932132032405a80810b8a05bc0b98501024f363c893411781ba451406b901d0192111c01b8f3d106620c49b7880f0eda39bc503808121d242640b79290800b005c09391a701ae407406f91a11e1a4694002841b0559001606f91a12466015c2328447022e468c00282c2822f03748a280df2342019c9a0876b0ce236148d74005806e111c1c9846500ae38a42808117224e145c8d49353104a203c0028d3f077d045e01b844701ba451406f91a11196355415880e301ce468c84c8daf01d7010408b400581ba45142328e29019202d46b984850ac2140424a883126b6208c3b685c523024a4c00291a92132145c6a180eb224e43640a645c5819202d4949808123023f92207c6712341049e92b80171eca3d8405c82ad081e172c7954017824e005a156c671235d049e8d68567229d005e8d68017234e035c80e914f00ce015c2338e29019202e409385cf105e125421e8441088e1dfc8d441279fb2119c71480df23420ac415691a3233e1714419883126de208c3b6812723520e5c2208e691c2e10a426091270a0243a41978724824f032405b925f1aea45cc1039299126609e419781270109497e21e844724bd171671480c901723d8424a8671087a11048d785c52351497e8d2839d285948ce33791b096bf50b48d845c5a9ea50b4acb85c524651dfeb6091a4802f46b43bf801723522d7c92b412782e6449a00bc467002e20c4411876d024e495e06f91a0824f0ac415691a3233e035c80e9257024e469292bd35317661404282816f282e449a00bce2901921254220843f203a469406d91a10566005a3bfc77f2443035c80e4b5f8cde19c48d88b5f235d1dfe8d684671c52032405c806705aa43a402981ad0eea1dfc41787fb092a10f42238441234a46a493f85010a8212e48f2c1d52355453e06e9144802f19c48d88017235d38a605c83f91c5246ac20183ff234a3bb48d3507780a643a27f2d0991a8646a2714c0b91c5241dc8d784051fc941de71483f9014a3f667ec91b09fcb07548d24fd981be395633791a09c530fe48d383fb18ea46926e3c0b9087a1104b6091a89b0b35d496591729a8705bc0b9912701da55a269fc597030532468938c37a80243a22c8c59124ad2f1635993b695f71ae43a18fe68feb1aec3fa4a4f85c2088c2fc8d3e91531d2c3058d428ea719749104731832e095cb1d46a78dca479233dc5d90bba11fca1545ff8d9a1b9a27cc4f914ae2c0c0828c368b9b0c4ca2a45038c82371a22ecafb149d0f262659536870b0d0428142a58a56453a133c64902b505a6a0788f52881027e3518db50c82027c2d483cb29fa01749df80b704ce0a9204fc7090c82027c0b485a70532117a0b4c6a70d461a6c35286412b4e0f2c6c2409f8d4636d40ab864102d20a9c04f8f830f7907ce51d8a7482d351fc2d387090c82117a0abc6bb012a055c9f38c3901da05a47f2927b1d462f145d680c312a505a60ab93e7187203b40b487fd25cd05a60b4870502ae4f9c61c80ed00e2025435d81f31e020f2422e88a92a060cc4b11940883e7055c9f38c3901da01c41c294930b9a497c97187a1079200bc13581f28b9b524c1608157187205a438286bb02ba5514a66416982ae4f9c61c80ed00e21a740b49493262a3e0c3d041f39e0e4c020b4c16902ae4f9c61c80ed00e2025478083c908ba22a40f99623260107ce0ab93e7187203b499581698d3a36d40ab93e7187203b4973822f15f1056e51d8d2c82af055c016802b00422be20abc0950c8252c40ab852f0bfe056c23c80c503be1aec9cf838528620d942e6415b83ca077c32086bb1f4e48d42ba867f1e0239520abc385012a14bc35d90772a1e1d4c33d86fb0fea324421d925f1c523094ade944502b619fc0ab81970e623f640f980ef02d25322648c3c9250519ee3a98e291c06) (q (ReplayFast.packedGroup 6 0x401f809702de3b343c488130786165c11a8005063a4074051844d234a000484c8063224e039c21e803f012e05bc01a91ab1d9a00ec20184ab0f12204c50391a7078645cc2cc91af0826001a051c0a300425c2a051cfad234a11e4002909900c6449c073831d203a46ac01a8001013205bc7668781026e028c8a284370fbe14040a681a5022d028e00290992356018c89380e7033a247a031c063235a028c0b78398814746ac18e901d00c646b423c85172a1a46940029099006a028c87480e51d9a1e0440a8e6f21c2469a051c063235a03cc95d40a1901e20cc79e4063863a40748d5841f000a426401a85630142028c0c391450346029c06981d70f6e1ecc9af88211ce243a40dc8129234a11340a8843508ee02bc031412981a6158c01a81a303ae1edc41087850f6601d420f8005213200042018ee50016003403181290b9d028e050831d203a00fc8d585630a62001484c8f8d089a113c8d284ab162e15ec9bd85790e920bec5798b1f21d20b9430082f1234246bc44991a681430c7480e91ab0ac6119c0029099006a05bc7c6843d089a469401d84ab0806028424a8833101e20841e185f509e902868d5831d203a05bc20f8f8d089a46942018005213200ec21e93ab0ac6119c0a280350146028406980d5228a468417d82970fce43a48cf9173097207ec83588c710ad029e2b28005213200d41c8839d074646948d384ab07fa12dc053431d800a426418e8077228905d6893817500290c7618e8209234a11dc8d5800521320054223816f02ea449c17d90e9070e43848d64387819e119c25c8386863b001c1fc831c85e339c495f82f0863b469c8d58005213200d400a80cf02de05d489382fb21d20e6c30c91ad0ac60c721cdc005213200d42b0831d235a0e6628b92fb00561f0a18ec4bb01ca11940d68ac712d60c74417884d092a13cc2f58b6a85f706c472992a5252e03cc8f8937a81b3001484c807782ee0052031c863102a119c2b191a9006a11dc23d91a7236212dc33584730b7a1934a5284f30c9e1b5c29f83991a664bd200ac0052132036400a80012852018c00a839d00ee10f402283d5083246bc3358b5e80ef469c232801500ee46ac0318151019e001484c8033006a0004040876f0ee64dbc3c288370222125479e8563099245148d683e711a6332420c91af0ce2538416391a082a30ffc0a891a680c701dc00a80cf000a42640198035000246a422080810ede1e1408882fb07f2018a17dc015000a426401991ab2352110406780810ee620dc2318001092a13249509429234d01de786801580ee00d48d2801507f20fec8d3882908ae09f4a784015a34a2ecc3b78785006a001484c80331ec60e6c8d5801509520f8c08782fb0586469a17dcbb30ede203c9b7876b088e019c02b83930a8a02ac1df87510d92087c2f2863305f64d321f1c0052132036607280e7192100565d9876f0f0a033c01980d9002a04421cdcbb30ede1e1406784ab1d9a005406c438780ce001484c8035000203940d6935d172e0aac3c68c710eda4a4c8a240d181a251ca18ec0e509825564ab342dd85e2122c76642d9898230da13ec001285209f4161c00108220182156d4fd203909f68d291ab0806001484c84ab006a295c20991af0dde180453e4265881e46ba104c0012851005e21e844d002e1252093c19f1e6a12ec09387b283b3103478d4173ae9a470a094c2ab018d049e40a878b07c60054094411588ae1e749d540ef8ad2158c8a292d1235900d6a3f803481d319ac8d84035806a469400087e8806b0004a6f901d01d2006c00e8043008245cc84c8115235e1664003911f088e00dc01a914501de049c0b991a7101e10441e184ab235505ce22380cf006a45143b78833176612540b781750ac221a48934127888e00dc01a914507ba0e4c91583bf29c2202c6ca8815235a15142608117a7de43a208ac00100c2106c20991ab2652469a07cc797028503be2348467236236548d64035800200d4874813926c64262074c00100b103662238b38806b50040008005213204fc01a91aa810b000401acf591e1a4694893909902e24aec8d6800707f21044ae680d30ace03ac004d47f2039001e0008060800b4d8c000d221000e46b406e91450ace119c71480c900ce036424a8831105e20d43b687b9000a0c740408001006a173c8b9814f23420b6404240058012426406e9145000a02d40b78173024d03662238dc72349002600391ad01ba45142b384671c520324019817701d646946e38dbb01010016280800901d2449c002901d02e6453a002c0050a0203a4893800902de03648a28171213203bc3c740e9a4420014004816f01f202d40b280dd228a05dc84c8041022900268a780d7203a001c8d68467000a38a40648567034603a48d1812f21d203ac8d281170a82219c3fd935f0f761c040eb9099027a00248d54117800e46b405c84c1097247948d340eb888e36ec5d940e9800e46b4074831d06d6495a074c007235a068c2b384670f66218c2a187190e3e31ac8d840af80ae469a003c0af01ba451400280d7203a001c0b98177224e426407c80ea800f001c8d280d7203a037c8d080af000a03748a2827d17661dac09b866f236203a40978c83058643a4917912681d3037c8d080af01ba45148d1838706d62b3a057c007234a001406e914504fa) (ReplayFast.packedGroup 6 0x3d840254063800a4264072800723520e5c235800b228a00d40008f61102e206c41192bd0856559c80d929d235a449c8d180711e82012ea618d5327fe3ee4197837f0e6a289a00bd0e9087a001484c80e5000e46a48d3839700ae002c8a2806d006a0004220843f203a4694025903928ea40bc0b79127034a005c06a91a10ff20a5c14e91ab233e45cc25d92c103f63bd200bc1a5000a426407291a70016451400391a9002e1e349af935b1d2e05341558505235a06dc7d9848123620acc15c91a1052e467a00bc1a5000a42648d3800b228a00d45cb84bb0ff246aa005c0770016159c0698007235211b4002909907f2005c8d38063234a00ec1ca843f092a20cc208880f1c8246aa031c017081a469a00bc3f901b24074005856701a6068c00391a9006a00041cb8063234a105c8d584b7294a206c9b787b91066005c77e4063800e46a41cb800b0ace034c236843f092a20cc031936f294902162218f3880c7002c00284b705b2130404291aa8017001c8d4846300c646b4051800a8027204c3c4400b800a42648d680132362000405091a301a6002c05382bb11ea06f4893817101ce070487481a100c646ac01a8569123e049c8d281d9234d002e03191ab235a001c8d480052132014c005805721d2469c0ec91a509560342053d1ad002646c424080a12346068403191ab000e46a40368005213200d400087750f66036480e806f014e05c489381bd018e0b1c8d0836b0ad2076a053c1a1000e46a403687750f6600d477e40138026036480e401380c646b40518013234a02848d182bf00c646ac8d681d9234e015c0d08007235201b401a800101a615a48e08ed1106e005e0b780171f51004e03191ab000e46a40029099006a12ac0098053001643a4057901d014e034621f800723520e540029099007600d41de880b102220243c38429022214040b781712c3a449a057c4431e4d004e00391a900da02848d181a1057e001484c8013014e40740658443255a4f92053c3f929f9004e03191ab0142468c0698007235201b40d082bf072a001484c84ab007600d49b993e51f6a1e1440793830f660ef421e8443203a00fc7c68b8b02de09e40688ecd2342004ca308855233d028606c901d00c646ac8d680072352001484c80a7234e03a48d2843f014202ba074c001235a036480e806f1e8246c433591af083201da057c43f140d029e000806f1e8246c40e1847d018e0b1472a40a3a3560fe420183ff234a3c6c8d34063a35a018c03bc0d90559018e20b82c3083646948d391af00c6449c0de9347000219c433591a11ad646c2031d347000e46a40698005213200ec1cb846b00ae01b400080e702e2005480e86710cd6018c8d091b122e60b1c7a094af2346202c0d38751233e07dc14b827080c70004338866b234246c416393d8801335bc2aa4007800a42640049145000e01dc80e400780c6469c3b1800680c700248a280a7087a001484c8063234a00d47af8f6301d2449c03480e7033a05c40798117014602bc03a80010556031c0e191a305760ac48d082972a3a09c208bc005001203a4053844f032503ce1fd84650726015c069803b0eea4dcc9a8878110164dbc08783bf0156087c47240e98146029c228844f000e3d847b287170ae22072051c0a700c646941fd846500124514069843d000a426401a91ad0146068c2b381d7092a05c4419912726de0b642a240af814e018c8d283fb08ca00248a280d3087a001484c803508f210bc8d680a30346159c0eb849502de05c44179127158e587487440a78012451401a80d3015e11e405340af815e002400380051f1a03a42b681930a2e2e72074cf8d015e0024002881d032614a421b40af801245140698035014f46b40d185670146075c0b78f8c8147001c05387b3014600d403191a50f6e4dbc8d68009228a001c002854505b22b1c042c08521d1028e03191a507f20fec41491a680130024002909902ea001c7c590e9041a46b4002909901ca018c8d280350146029e3b191a681470fec232956709821e5440f8f3a80c7001c002909900c6407400a81770ff24512031c063000e4e6420a91af08f603a2031c44d2d81001e18e901d007e028c00391a5089a10349ca4007815e05bc0319127000e46b40d480052132039c18e901d2356247c05340af81460c7480e803f000e46b403191272356001484c80350002026422691a50806158c25580af09e213d425c86d304fa43a426f929702e24512057c0052132039c01a884f0f063b340b880a681470c7480e803f000e46b48d58005213200048d384b70146026421e844d234a15149538a068147001c8d691ab234e12dcae680052132018c89380e7063a407401a816f05ba469422681510ac6332443284190a0246bc9cb94e10bb62a1a003c0a3063a407422691a5087a46ac0029099000e469c503880f10663cf4053c3612289001e051831d203a001c0498095000a42648d5844d234a12ac01d840308a210f4031912701ce00d41d180a722e602bc7668b030f12104c40991af0b320f0a057c005213205c48a281b7015e104c449951124664682057c005213205c48a29173235646942558001235e16c446885990c023962053c0a3063a4074003809500021f9c5c28264800f001484c91ab063a4074051844d234a12ac01d8403087a018c89380e7006a)))) (q (q (ReplayFast.packedGroup 6 0x15240fe865705a611ec1ae899703d507f60da809d03f6025c2a48525280a1a7c28d8f9927fe07f406281eb030e0824a6482a10c5a10d2104c549012e5a3c04241fd8a92501434f8f99012e258c3a281fd018d07ee04b896303f650c49c041fb81c215243a285252b261cfc34f82c70a3611ec0b2409d812e15243a285250dfa02740708dc905d63daa04ec0970a921d14292809d0a3e146c0d8869f1ab200e4a02815d15e2198204ec0970a921d1404e873f036a501434f8f9903fa07ec0c3c187144507ee29287450dfa37240fd41fd818a2bc40ae8b0883f7025c2a4809d2d1e0c44a2f87450a4a15e439f94050d3e3e649ff8a3b2802294c2b084ff07f207ec0b7815d16120314a1b952f23a640cc8f480ea83f72bc45128129286e42848529069216a42bc72790ac813b11ec04e866083ef2894a9790a482cb258c2a48c710cae31047cc409d8e8a149437e8dc908f602dc01c8549197e1a7416995970c8e107c3a285251d8a5b042bc965d012e28ec69481c7013a546c2d6409d94763584b0d821902b6162c3108891112e22349768807013a30c45738d38813b4e749d78bce812f258c2a487450a4a29140b2809d0522079c0f08dd102e207a46f580c72c86564c39f841f058e0b3434f8f991eee3a6c014801d0056025c21a857909fe07dc1e594d083ef131c99082392b0a3c445c695330bea2fd49478bf2813b0a443a28f51018602e406281650a92291429281e72b0e37ac04e847b08ee5d947e7857904e655f439f869f2a9650041bb837b0052007458c805b0836105c10641658a9229143a285250dfa37240fb887503f6082428d81fd018611ec0b282910e7e00a400e902f06f62e04acd82a0841b2c1400586011a5107f643a81fd041329142928c5f258907f629285490e8a29140fb81fb0a3610d40158b0f02c907ee34f84a52a421cf20fbc5490e8a14947cc851f2afa128c932942c83e3325c1bb964283b70b949d341d98dfe58d408141d78772161c2f293eb0efa21f46ef41b98c0a17fa0d5c52b1d1906a63cf939b0719069e08590de834b20fc421888d0fca57120d1ca951c9613946f1419d86660cdc18091f083372f8c8c5417786a20e32050c9fd014105d6154900b012609ac017417183d207841aa8ed9018d054e7d28bbf02a505462478cd8829b1ad435b8c08826f123c67440d38d8e14e424c84c90de61ad4b3094ad11922e2446681a101a6212c23482bf28261312094ca251d51049e08381051811045e6058c190a763032088d4fd1b95043e35d8a7281e709a41a7833681df14bc04a873125cd03a63268ade81cf34ac3248d2e81b314acb1a40af8bf202ba068c6f327a9033665e954c80a31904ab08fc106420144a0640af8c660b949ea893b0d062172055c1b52491029e319822718b21a1c7c240a388164c92043c22316b1021604285f5010d028650682211441021e043861507f218342d98b9f046a0bb420c8413061e45ec8e991d5007a48ac05583932066205c7708b8a810f2e7c04382ed061e4772043c601010b0bb4a97823517ee0c3c8bd40719f9245d2031cdab1d662fbc6ab828b1901012e01c92de807728eca9740398a9250141699592806b1d1cad140338e1a2854ac4401788fe107200ac6c1220d002e0008e9f294d001e86b9247222e48dc926917120c6492c09d81ad0aca0212002c0b7058e4ada000c0010412002c8d58001000e46a40029099006a469401d8395080610fc25583bd289e20442808853002a104c8d7860109ea15840774015800a42648d28007235210fc00591ab0956100cadd8db880170b0c000c00b228a1e7c8d3800b228a00048748017098212ec8d691ab0ef205bca3f80152039005e00b8005213243a407280072352469c1cb846b00ae002c8a2806d00c639a4025878d10461db48c0842b0a0200e48d68505224e01c40b78187203a00cc04080cd010e1d548d0827903ee0964b90919e80e3002c8a281b107f2059c00e805a8073469c00391a9072e11ac874801700c60fa4025878d1046460428087930c3e1db49ad85b31cd2002c8a28001036e00e447a919f00e2028c76791a30142449c0b39365003a00ac99a40a1856e0da42d981a5063e0d2c38c865c80e3002c8a281b7000223d48cf8005213203940b78071224e3d1405091a303ce5652038c16f00164514002909900e2061c6ca901d234200cc06680808143002c8a281b7000223d48cf80052132039401a937d1e8a0c648d182d31ab900e68d3800723520e5c23590e9002e018c1f4804b0f1a208c215858b23021e4c30f8e6907f2001484c80e500ae01b40008f5f1ec646c4a6186550b7a185c329820122e600e43aa81fd0142141c89340a3801645140db8001014d028602b8007235201b4002909901ca0e5c01c875503ee002c8a281b71046460428083f9000201dc8d181ab0142028c053c1f10ae60ffc8d540a3800a426401c87830eda002c8a2803502de061c087901d043a021a050c36906960c6457a8bfc80ef0cbc5c0404b800e46a48d390e9002e018c73483f9072e11ac002909901ca015c005914500da00d40008f611eca2e5cab3901b253a066c8d69127234608048b98039009610ac412875903ee07ec8cf8d5327fe53641658fb9065e4fec1bd837f0aa21cd448d8b630536063a025c00100e23d040059145000e) (q (ReplayFast.packedGroup 6 0xe5e0938a13024e042c51742d38c16124c663422b84422f5a0fac533166903de2bb810e815314ac3a286fb01521a44365831301ee179c09a81f51d760e7493d83bc83eb02a4365860c81ef02a4365860d01521b2c34880f70ae60e6a07bc7450df63aec1ce891d24f60212054c52b07f210f43a280390ac21bec1cc81f50d321aac07b822b0e7a1ce46f0857f04d63d2418982d31d76183489c91dd2202487405480d500a6119c0008495055e34cc417422b8e8a0e5c61e839b0c1a08ac1d381e906190e9e2a683970e8a30f41cd803904fa520c02c439ba8fe03743f48dcf12810e5e29583990df607d434c86ab01ee0bdc27b85731d76183418990b722020ef48b181392b6e284c0568e3114ed07d629583990df60e5c0fa839b1d863aec306864325d602141d383b50ae60c4c1dec2352202458c8c690b7027202821dac52b0e8a1cf439c857f210a5b6c9a48656874f153448e839d8626561485b439b872e3aec30683131f350e663a2854f29f6179a0fac745187a0e64388947f01ba1fa40fa43998e8a30f437d83a70c1a03744a0439780721bec35c8ea11bc215341cb86af2c5e09f21cbcde11d4249b413e4391976e280c2678bb4870f0b1cae9434b85c22e4a1a4c60b12f90cb62c3877c8657071c84e813921da50047b643239506454487b8139214d0c7e18f83232286094c8a44323849e09348a9431fa27a44ec1289140863b0edc36d43118e0635443f292d485f7042486f42f199de28d44f38cfc85d72b9c0a442dd8e2a5b7a16cc72f1d590b363668d90848713dc3a4860b061a4a320fec4c91ae101462c6860506aa01442d681fd13ea090a161c6f522410aee35b8aed26c21c0c16b82190fe22f7c15142b98c5656ba159ca7707f20ed41db8a5d1616041462242b18c764d82156c52d1b910aae27b8c4a853b182c61684bf1dad0a6e34e9468852f1c34a5b85d084c31a5c130409d8e920272148c6fd138d0a2e76d859085075664aeb427da92a550a10bc2ff042d09663a6825884e71b0ca94426b83760cb2132c1e714c10986352931e84bf291460d425d8c6e4b7210bc593042d096605a8df28473042c24d8147143a38d43f5422b89ee325a10ec28105061d020fdc6052ee507661af86fd12be309a028c60507de380c0289322835f335c66781fb03b2331410f81af091e33320d7c1af15a218d435b852d0e92181466886c50c9a2e2429894db2afe15e20d7c6350bc625444a786b729ce56c442888a719aa227c46a92ed0c0a334432695bf2a5619cc2488487056206bc1728ed527fa331c45a834883b3333c0ec822b0c0a33443268239043a2db211ccad129ce18dc110942f198d0876667863f087a027c06c8ccd043a331a115c1d915a2178c66a93d111661f7441d822b04322aec1d79505198d08ae568822b061507660ab8b6d044214bc31f8239195e203464c8a3b03b2335211cc15716da088431b94e704721ac466a42398e9608e2115c10b198d07ee0fd821f947633520fdca2b19ae539c10f822b03f608e4568810504b209545b64259ab72027c6659109198e4c1466642558d6e38dc11095f68473055c9f68b6d19321f5c66941fb945608ac66b830d10e6334432685ef03f508aea738749199a08ac7cf8cc6845718ac669421f99ae28ac6648cc50c6a3d1c663421d86e23322106c58b126d082633a94b283fb1b343028df10b5907ee4be875283ef0f1ca5c41eb8c66386203cc4230c5e051c6eb87eb278606843f087db0fc6223497b93910f5e4984286929b03021a2424f84a104ba097c03d80790c4211d49a841e58d7654c20dad4fd18ea117a0a4cc1d0e5205220d8cfd30d064f520d6cde90d0e5a520c2c5ef23b905f611382e504aa488c3e2415f821233ba0a4cd4d19de37a4520409d8e861d2c65c40978802420a01cca3b012e258c01c91eb0a921d147128ed90cb606b47cc4097813a1d1429281490d2e3a3401c86cf012e3e2204ec18502be06c404e803923d6196c3a28ed9012e258c29281b52196031c0be81f6836b125c0af809d012e05242a487450072389419e8d69098e47ac32386fd221206d45128d612c3607ac0f28da3179d07ae610948d18c107966b081eb03ca08ac6d18e5883d7368c6a541e585f23f543ed93910646398461f8e84836b2bbc57f8ac916922d0c55b82e30456236a0a4c96300723b648f5865b0a921d147128149035b06ec0d641b18232057e0af8038813b00e48f589631db2196c04e81ad818e037414841878ca23c442fb8a76830b025c186417d81c20a4204ec7451fde379a01cc0390521012ea938b2a8073258c2a487450a4a02740be81e5030a3e6428f869f00723f3c025417d82320272075c0cf01d505965088b6502122f3a04ec09d036a07f42a496430e8a1cfcac9869f147634a4292851b14a6107c32381fb02ca060c69494cb02fa3414542832b084105963a285490a4a1cfcac9869f0a3611ec0b282ab012e3e640d88a3b127a500420f86472c86158428083f903d6061c188816f28be00040d69045241a16e4232815b1a4603ac6d941ad80020154a2f87190ac206b47f890f908ce019c0d78260835b000402a945f0ac206b481f91d508ce03ac0be8d230ce236ca0d6c1ad08e213044e08bbc83fb06d42a495930d3e1d1439f85250a3611ec05b8660836b03740da809712c6) (ReplayFast.packedGroup 6 0x8d40848cef09aa04d41c0953f16e1108611082271f2a02821fec2350d720cac77d90932122419408e84b9212a11f41f783a507463f5c365800887df11f4799860911550f9e08c83c38a5e0dc608c947f170e372a195c221044e4b5c5a88e3d17950c7e414845684a71f5c55141a989aa28dc7928a38827f51fc617413d8656451a09ac0ff28fe55c2099c23522d6424a00bc74b0fea22a41b84007800e04cc00b8d030b123f4c1f78a30802f005c3a586cd0dce181467f4133800e046409980170e961b343738609199218146348c5510f60edc63a90c08267001c56081331425005e00b8c0a8267041c62a4017800e005c5188d0119fe2b5c071c587020a3f4a00bc3c30e96182c373869d01c6494c00b8135284606a200bc3c301c6399c1e792950786182c0718c4b0cba28c40038e67079e046402c80b701be092418f91ed027e04f41fe801704a6419a071c007078604643058c4b07ce08642108ba7026628c425f955f01c62b0462a8b59188e1ad4abd40e38d6e038c5948e0d2af62f62071cad7020a038a210c4bf07861d2c30586e7000e046462584158c821a7416a953d029e01cc1c685d71f72310a1f3c3c30e960f9c14dc60b05361b9a1f3c3e7046a190c02195412a790f9ea3f800701ce1054605811908420e045b983e71cf602b4a0c85a28843001c08c8415181608ac16a800707ce2a1c05683fc882b039c16a947f000e190c51882a907023d6c56b8c0b020a0ff41138cfe881f284c1138a6a80ab01548874127a5de049c56a810915711036191824d07fb41f4849813d20c90f0e518800707860fbe605810515ad0f0e1e18cc9277a31d4a7e8061274232f4ae782d5016e0374124832307de093467e84eb21250fbe84e840321350f0e0038ad7199231d4a7e80612742017cae780b503d200747fd91f1204503f61508644800f001c3a583c301fa001c3048d0087871b9c3668d00810f08ac0438c688457089c11540fd986a03f21dfcb550e2a0332003c5b3000e33241e183bf0c1d0f0e63a95cf24610efe1e1800719921ae432083711bda0efa1e1c0071992302c51885f316e60f0c1f1c22106161f843e38e50800f302c00383e30c160f9a1f4c25721450f9e5b98cff1142168c7188d0704ae0bdc17c90a3193d0f8e60580071dba1adc6838b7305e31bcca3c40e38bde005e8689071027a4222003c5b301ce1d2c35c947f05aa0bc43738edd0d3649ec0718c2f1a0e0f541f1838101be053ca8b819903221fa42aa82dd1d06005c2f7864d000d005e00b861a87c716cca3f82831b4e12fc32e85ef0c9a47148ce824d23e50f561bb8375033206447dc8c3281c73b7416a85b328fe0a0c0b79363170e3d6c05c80c90cce30d46b98d072c72046c1fb80e3237617bc8aa91ed0c9a3b7c88b43c9855255cc15042f18c16178c60582f114620f0e0848cea85e3302c3a586b919fe161c31982270b3a30d41788c9f1fce0ed62478cda873b51fc6af82a886e31c245aa42d38552010c8214117a37e47bc12684bf2335039e073839d0e964a3464b8c0b18320b4c608860b180a045ca9588d710920f24604411781ce325c6028493181e045c292902285a7039c1b88c0f186a325c60c839d0c9a1d2c16986eb0d7a520435c8fdd0b8614c408b87231b1a3d0c19e8119250222e21b8c0e7192e30641ce864d0e96302c37586bd0b863972096c4991515039e3a580e7292a4a3207ec3bf1991039e1ce8c9701fa341c0738d250b0e2174441884119f224b451f40e78e96325c07e8d07073a520494685970c1606bc1ef80e7099633e2073d20b287a039c90d40fd8d6e1d2c9468c9706e2165c30581af025a03f424983b4825b1d2c94683710c160e7432682d30bc61bac64b8597035e04b42468cda825b1a7431f85af04320ef45b9812d077f124c67e43bd8bbe1caa1b8c74b251a1bac34e86a10d3e1ae4944874b073a0efc1e183f90c9a1adc169928d0bc61bac1de830b0fc21d94395837116f10ef63a5839d077e0fe435b86eb22d60dc61b883bc87871adc31983bc877f33fc1138ee8877b0e74326874b251a178c37586bd07850dc632686330c6a33840968cf106e234521dac39d0c9a1d2c94685e30dd61af41e186290c6e57cc537852b16ed03f63a586eb05a60e7424980fd077a0f7c32686b7251a178c35e869d0f4208641df83b5078618ac67a43c38de632144288ed2877f20fc421888b0fca538ca3143bd8de6345467884cb295a130c31b8ce1025a2de207ec3f901f90ed62659310873b52041da8d1709261d2c9469481073a182c668439d873a0b4c3a5928d0bc6520464b8d2b1a3e089c3798633244d0ed6a4083b50c6a18dc67194810e961bac0968b7a876b30d41ce874b251a520464b83b50c1633cc6958d010de6126456f95b319a10ed6a408c971a561bcc1ce82d30e964a342f183b5044e489a1dad4811a3d0e9e1708aaa873b5204609439b9fd656741c44399821604244f64397820e284a07ed4810e9603f494642d385a60e641cb810b021227921cbc2d3072e2b52169c3a7073a1d2c375869b251a1ae461a839b19de0b4c67881511dd249ec8b5439b986a0e9c1cc839d021228c41cd8a34874f0e64a408cf3021228e21ccc39707310e7664b8c191ede33e21cdc64d0926123ca5183708733520464b8ab91832304c61a864d2371))) (q (ReplayFast.packedGroup 6 0x94c00b862d27f20fdc20e83d5824e178ca8981ea86cf02d405b95ef07aa040c1b343c58236566c1e1c60b23d90cb605b8249025a001c6b980b90562094c16982d50e96441419696390232046c1fb83710cfe32240d48715044e10ac693432d800e04b415882530cce0cb4a4a91ec865b02dc1248007025a0ac41298d730cce0374169832d0723104c8f6432d9cce001c09682b104a6441416a947f002e10740d483230bc609340f58567228d0b4e16a947f18ea017c9d08061197a4ef455a9577003e35cc19182a7048e06a4126922921d50ac600b812d2ab506963f481a4853b17bc2fc8aa084fb123c66241eb981e33bc0f582531e9d07ae0f5827d125a20fc440829d1d4a386c11383b92ad50a76b358d1484fb2a64534832d1535097e2f7886a83eb104cabb41e1a8ce14e40fa41d796ba02840e6865e8353441487284c1232904d61f78f18825b30d4096413387a604645158127145e132c8608a652a0d04b6a3f80a918ea02a43a58cbd1cda149438a81190152005c3a58ab500c2017c9de80cd0af6007c010838d090a3c4c1a98981024e3c4452d8b6e8153005c003874b07d604d438a87090a5a149408c947f05aa06a421580a91dba178c209949508ce04b453b8133081e296cbb28fa682671b2c35c8c1119c233c452d97652baa0bdc6f4412d8232089c5098127025a313462e84cf07724302096c587180e04b460440a98e9604d438a81a90856001c16a947f0a5a046429283eb002e02a424287e900b200847998f1308a204640998227180e049c52d4133823229dc52d8ce081531d2c09a8715035210ac00380e705aa51fc29681190266104c2bd8381055202a2099c13303c215ea09dc42d066904ce3a581350e2a06a421580e705aa51fc29681190a4a0fac00b857b06ee0e040f4929505521fa44a0801f003a008474183f727ae47c406292d904e2075c0998f11179a04ec55341338232278c52d83910265075e5368a13014228a457387e11102075c8468a0e83af133451b41a9826a14b408c85250e2a12fc1698d5f046a02d405c82ab284904d63a581350b0506966af8e66826b1d2c09a91cf097e399a09ac1a9034a075c09a81e7097e1d2c8e7947f1426001c158801726f61144113840f14ee5c2c52d41a9834a1d2c0d441d78e96549209ac74b026a06940d4c3ef26f50696010929482a709240628e80826b51fc1f580e7026a1d2c0f38381038e001c1588017097e0a840a99295003e0694365825f29ed06966088c07182630240eb8c1882a7005c003912308a2089c53b800f19c233c468f8d21099e24b479786490886069209ac1e70e96001c15880a9846a118a00bc00701ce1d2c09a8a1302a6005c29581a9056209f409f91cf053639b41f58c2d01520e0408a865d14a645ac20a90910276571c873427d8e96005c2959524802f0f9ca3f8007002e04d45098c0f09aa0a741ad827d037a0f1213ec017053a0d6ca3f8007026a284c60784d507863b7413e881d078b400455c43c38aaa35cc2ae85270fd211e408a435b836e492214ed47f002e14bc0cb8199103a03743f48456822f278c1118a76802f0a7429380070dfa04d45098c0f09aa054c00b8119023e045c60a863f160e04cc4f18a771c0e281208bc1530a4e001c37e81351426135408f8c1f0c5218fc09989e314ee088c2fc8070802f039ca3f829d0a4e001c09a8a13181e13540a9874b0d723f9c00b8b55182a0f0c11a82cd2ae20e040f892950cba007c13a8247179a4d2c08b429d8e961ae414e852f1fce51fc1e19571290a12f214ec119000e04d45098c0f09aa1d2ca3f82d5053a0a9c63385330d965b6c56193c720010a9e8679111027245ba14ec00701ce284c60784d5070207b40f884bf252a319ca8c910482a70a9c07381530a5e0464003813514260a7460784d50c8651fc16982a90702049ca8942a781ce0a74adc8643258e1554a3f80cd1abe0e74153837507f90a76adc86430d7214ac06c8ec306b504d635c81350a560a74adc92c529f20d6e073874b26f6160c213855f06ee11e4058429d8e96001c09a852b056206a414e8429089a0fac6f08c2d03d245ac2338a531e6600841e2835a88cf0464228444d826a1134214829d03521d2c003852b05620464231d16b08a3049c848444d885204d4295874b10524dec2c1847d1e3207a477689ae885330d409a42b18f3e44342be429d826a0a6e31f852b053a06d20d4c235053a32f209ac74b056210a409a829b046904d63a58429059a0ac409a83e708a2001c8b5844d04a6049c0d48a3488a318fc215c60b272510a6158813507ce1d2c08e8cbd277a10a4215844d824e424a215c22113c6429c1268fe3213910a60dc8421a2d61056849917f05c2278a158c3e70c86054c15882d38e9651fc25f8cbd029e0b4c625860b082a1b9a158d5b90c8604d41f380e70e9651fc16a80cd054e0aa41ba80df0fd2399c1fe84210826049c0038555056241bc1138d2688431fa437386cd1bb6550a1fecedd139e09f430495968563001c84a90931402094e26784d519dd054e321874b14de1b9ca3f949508bd04d61f380e70e961ae42978fe7002e04d49f395b9012a0e0425e959b292504d600b852f000e054c35c874b1fce0f9c1fe8421026a27fc51482b104a504d607380170e96001c1f3852f0d723f9c0a983fd0842) (q (ReplayFast.packedGroup 6 0x3ff41b293f31ff23fa438f84c11385013e11f8afb009e0cbc31c94c8809f3f0c0ac8095047e1ae47f3876125062be4048804f052d09063b094b0847f04cc129976704a608fc099809500ce01ac5ce824104be40b421b809500ce003c035950f200e159c67788f30212303a12fc32f0322543c21b4241812a04cc1298b9d24fe019c11f800f0dfe1ae421b847b2a1e0a9c0c8825f066256343668969049609045008a190212319a12fc06700d640c4816871f2049094e04a8067047e04cc036806b20523ffc19781551366097ca8781992022094c288905a84a701a4036806b0ace26844e2825313a1097e04a806700da3ffc0359029065e412c0aa813304bd08fe099809500da019c035823f20523ffc197815520960a444d9825f80ce01b403590292856156c82f905b0e3e097a148c0b926c509167c78245203d08fe0999639087104ce04a8529026605740ca950f00ca05747ff829100ca4dfc0ae8fff051a58e4b85823e852314a40ae81950ec22bec21786f1047f14a40ae819526fe19fc28e87fd0d5a0aa49c08334826704ccada8157211608fc0998157052201a403589d912fe53bc60a429180da01ac969423f80da01ac4ed95a513bd04ce35c823f0e8604ca11fc529012a01a4033806b05220b3411f8ff518563fe424782a2847f0a4411f82cd80d201ac4d089d7194633bc31a86f327121ad477742b19316270c1a08976854f266c034806d139a26ac4dc86b51f764bdc98e862f13bd09be4b98931125d097e13789d6812b259404a825e854726ac1a08974852301a4035898912e618d4531892e84df123c4d5425f891e2552129c635133108fe247806900da01ac4c489ab134a4d9ca0d8897133a1fc40ae938912e907ae146871680ef08fc03b81ea8483408483085bf20a90786b11963f260101de036806700d61bfc37e834700ee3b9c0f08ef080ef0d1c18d86fd0dfe02549d9824100ee09dc05880c5086d09061a3933b00da01ac7878f791182500c7bd423f8e9201b4033806b03d60d1c9da8ee71ef24ecca0194da847b019c035825d0c6e499a11dc931042b1fb43e5825c83c358fc148413d827a07844b8420b82d60d1a0f0c959000e131c27b81e111fa07c60f3852d022107ae146894283c306dc3d592ed107a0784085950883c3284ca5d8938836f01a403392db072e06020d4d2db128905ee7dd89b6827b04f44b2817b11ee259409e817b139625144db810909c24d120bdc96102f625620d2c4fb000d05ee495806d00d23eec43087f110b620f400384c7268a1d2c35c83bb021624c447488df1fce123c475413d92e204f4479813d0e961ae40bd828d246a237a0bdca1311da01a4033810b25b61eac41e93c111e104f63a586b912b20a3491a896511fa01a403381cd020e05ec09ac7ab107a4f044ae4133851a48d2096c10303ce3772092cc230545048e9f882a8823b00bcb9c925a81e3289483f40e794a227e2067c70325621f9417c830b04422e3a041d4cb1926055cb0d40499dfe3c0c38b4037836e4a8a003c74b006e0b34aed8006802f08140244007806e1d2c1668cbd010604b43a58037059a51fc02f8061156a007405a80072a2e0efca1340078e9600dc16693bd010604b408e81b90842001c00b874b006e0b3436681b90266018405b805f003a007c55a93bd05aa51fc041812d023a1ae411d80cd05420e3438a824104ee4004a058d73042a0a9c28e81e081071d2c01b82cd274100de0968017000e1d2c35c947f05aa0ac412980830df63b7436595d10bc607d401b80ff0232046c9b18f5b27422e1c461837101e202dcaf7940b1896082c2948b6303d64b1c89b910503522f34299832b16b500de00380831dba07d4a4a95d1025a0ac412982d528fe005c0738127001e41b484e90c1218a231403381250246033c223803708ca0e4c671823d047e4d42073c0e701063b74a4a947f025a005c3a586b9026a04f41bb8381097e03740ee89cf136623d491a82a1156a399c322413d8d9651fca8b8191258e06f402c89b30ece00746e2413581ce001c0418edd03ea5254ae886cb025a0ac412982d528fe5b6cb2181f106ea371409e8323003a093402f81a91896566a041c0e7000e04b4158825305aa51fc00b82d304de0e0406f8f5b034a020ca8b8555054e097c0f585392795020e3a580e7000e04b4a3f82d50562094c1378375029e3d6c06f87e905a6069402c8021026a00c41c083f9065a104c52983f727ae2d9c1018279010629dc50280ad0bca29ea041c00f2a26020a196c74b01ce001c00b812d28fe0b54158825304de0dd40a78f5b01be1fa416981a500b2008409a838107aa597a09ac13527c2118c09390d304f2003c83690c1218a42ec15f89d284df001c09682b104a60b54a3f874b065a4d8c02c87e91abe007c010824706ce04d4137835b024e103484e426f81ce001c00b812d0562094c169832d034a01641b3874b004204d4b2f85e303d61b7c2aa86fd0a62422c00f8d5f26c651fc35c9517246a4dfc29481c70de218a40cb80c51e462d8c1378bcd172250421b3c32d00b20084003812d0562094c1698367000e005c09682b104a60b4c1968059003e091c6af9105034a597c2f181eb0a7204da1b3d3d707210cb60738007025a0ac412982d328fe1d2c05c80dd1ae6199c19683c506ce0f0c003812d0562) (ReplayFast.packedGroup 6 0x13e07f80ee80530c5408c81ef01ce03c2009c6b50e050046491844112b50036229922d1e960662001ca3b000604f44a64003800600444898011001a000c034806711c6072c08281790f5e201491f401180220884495401192561adc171806700d60a24343823c801b00a447e400380d201b400687a925ee00440018960801b00a400688fc80233eec287849d135900360db89588007000c0068947001a013c014813d007223e44978c0f250a07443d78935100a4b3c008400d8006019409e8995002600344eb92850f5626e441e810b2782270a006c04f0052082c006406580722594009813d129a2564942810b0269004e09e802911fe000c4888039120e013c3a186cb1206385446f4011a50a1ec443c96430a6224e42648d3a8007000c008806d00d64d9c44b87f1002604f4137401380da01ac9b388970fe201a49c48948802304f4001802900d2019c035890b12fe26449c487ef0f5e1f4460a4003809e00a4105806500ee024400189d1001b1494146963480071bcc0278029041601b4035862b26ce192c44b8895111a223c3d8882d113e255400189070e9214946e491fb1211000e3158011001a000c034806d00ce01ac22493af07b656940c0817f091a072c1e080130225024637980930c56123c04889008127123c4d2409180da01ac94287ad0f622234099407780ca04f44c88989027a00a4317804f041601b4033806b26ce192c2478895131a20b43a48525089237244c5848d122e263c36385790b12535a032c6f3027a01b40358065132218ac9b3888d07b624ba032c04f0a4e00a410586432c6a019435484a3012227444df85390d8e01da048c06d00d64d9c436862b0de61da4ad2931d067a1ad497f8db51361019604880650a62013c29380290416190cb1a802900ef01b403580931eba4d9a032c04f0a4e00a410586432c6a146c03b809100ca024e48589d103a24a143d487af24ba20147f08720812301ac33a867d12da192c54940778a4e00a4105804f0c8658d403680770e3a1da448589d103a24c2c94240778a4e146c02780290416190cb1a806513a214e44df40658862149c036806b0c564d9cae5886d067a4bfc32180930de6117c1e8908b2639013e4ee804f027a264c014890f00da01ac37a862b00ca232498e87af10da4a149b389d500722782032c6b71289013e4e589b70052243c0348067035201a403687a925ee05ea014c971027a01dc0148103009e00a4048894900520194035891500d202543638a71031102564c58029122a0d040c74065809e00a4032809502b2248429c891882b300a40278065012a05640a4853912ed0566014804f00ca0254034806b064e1fb444687cb0fe21bcc0ac818a831f01a403583270fda1f2c033825c8317019c035825d13210566036806b0c6204ce31386770e050256034806700d626544948095130901960278029056204cc29c8064826724a44c2806900d62a944a34095842a0c9a048c06700d6265449489850476251a032c06900ce01ac4c689d71946248410a9388809f00a4032806900d61b2c3a1804f2eca024404a96432d1e1c6c8988f0b0cae446c2b38964812b0244027976500521d0c36586b900d201ac04a8133139e05648954189954a24ba0acc6fb2aca191c034806b1e42431c03281590aa63b1cb85818f0116446c0638c8b127a0b1c4b48a53224a44a4896836b0b762a4c4c841599d320c0c3e1413380d201ac0488029009e025486387372266070cbb286cb0df601942ab852902663cc404580c7058a19bc8944133a4da1ae4357806b00d244cc1818a79224a30ec4b48a530b7e44b204ac7430d961c6a048c04f103a590c65f81bb06b9013e01487430d9601a4036806b009e1c6c897404f8052013c3a186fb0d72062c0f5404f8e861b2c036806700d61c6c814402980da019c03580950266013c04881e120523ffc0ac9643197e00a45d64159847e02540f08fff00ce01b40359029009e05648258a890311056603681e100ce02540ea905f0266013c048815920b5075604a806700da07840278fff1596412c11f81330e4a3fcc048905b0562130425c905320b2075482782450482349c3209560848b019c036806b0c3640a2120c06700da01ac81485d50b8e407c82e8599202e50ec1289034847f04cc027809503c23ffc036806700d640a406280c326d100a6014827683c3013c099823f018a030cbb2847b06c60784120423f8122013c09980950d72019c035823f1dce431c12082450d9656d4b21826b2ba90916863824500ce01ac565902504be5324783825284bf01ac03390c70e4a3fb4816927f204e13041584253a60200ac0768ef727ce10ca122c0c123690906048804f2d1e0d7c033809500d640c4048968f205a013c0998159204908fe048804f02664db4b47823f266607860f080912d1e013c099809500d2019c801900502b23fe211fc04f0266588a0acc71f0562275c29989cc8123013c099809500d2019c0358091037a070c7ff8ff526da273c2aa40918266013c04a8f1725521ae403680671de23ffc98094091e4600a4357855700ce01b40359029018a120423e8379048a25a2027c133012a08fc57d8241012254540274091848214bc06181551f46065a027c095026608fc57d82410a5e01a4033806b009e3fd48018c39032e09a473e92c9200a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c73a414d829a50420f0c7470dca078207ec27f06ee273c00382770ae63fbc4d988e1097e1b2c4b780070ae63fbc35c874701ba51fc92488f501fa48d213fc97d2afe001a13bc00704ee590a137c26f2d1e590c32c80dd09ad09de1bb957f12f909be7f7826f139e238406e8c8a84df0ddc7ef9433000d02ae5e980ab202a40ca135c9cf06ee0d2212fc8e1051d01ae1c0806a84b31cf4240873a84a756040ca42518e8e0d64820424f9db20d541a98e732e8609646b1424594262af40838c44848312dc88a423ba012340411d91b6847f1b2443f41af835e301211ec227063908ee8d985fc842b1ab4396420b8c0a1b349c541f98bd231e20f5d2b10d1a3f420f0c6cb2d39075631b8b688393192c724409f8a56027c08741c3997a31d42d740558d760ad2001c00300a901e6001807881a7000c06941bb80063b420dbc0030d7d006600180188367000c3ac41a98c661acc57e41698a9a05a20cfd3cf0a11063ea1087768317182c1e5930f0d3a1bb20c4c70f2519060637984c282ff08841d340af8e3202ba0bdc1bb037a590a0bcd4cd1d1e09da075c0af1a1604d40754159a77a04f635391e68273072c59140eb9a261b2c5ca938b0c0a28cc68980a907f2534c0758c0c826b30345198135015e342a09acd13000e02a41fc805129a603ae1fc8ced1a1a33ec084860307be03ac37293a1215d03ae9d090c8815f33b40758135015e344a09ac0eb05ca344c07580a90bee18cc60a893b2b4103ae09e80eb19da564431980a90bee0edc2d088850f9204d47288b5a826b02a400384c72b220c7451940eb827a165c68982352b2218cc05485f70e861ae41fc8d8718520bb407583b722fa04d41e9928b027104f660680a919da089c09e80a9076e18cc2fb82270b42220c4208007098e12d468984930df61b6c4a584b1151e27bc51480ff0a5a58d450f8c2e827b292c272831c8273252c69a4135aaaa2bda099c007172904b642c8ca08153344c05481139476344207bc5ef0e5503c651d8c768153303466587430d9602a41b480af01ee03c472240f7815e03dc1b487430d96385408988bb1d15044e3a186cb06d203c207bc3690e861b2c0578a9101e3182c45740a9999628cc07883eb09ee02a41558d9d1b0e366c08484e881e3342467d8ced0e861b2c4968859107621c465b80f106aa328426a86cb2db61d9c1a98531037a4c6424792d919ba56d456c40f199425b6c74a904081d70b841728b9a815b2ad405640e582123932064c63703a231f2055cbd31cd609fc8bd405787460eac2f04031aaee018406e916301be477406494fd208e483c02b846500be32f49d08c750062463485b9207297a3754140945d145603ac16d81c8801f014c00792af029e3efc3a6800109fa1efc97892f280ff048ca1a400fa8fe014c05582e900fe1fa402c801f0082039438a81991476289400740e5a8fe02ac17480590082007c3f4807f00a6003c07280ef947628f2007d0b7211e42b40078ebb049e16642d98001245642bc78f866b21710396a3f80ab05d201643f4807f015a014c07293db2b0903960298a3b01ca4634a5e8c51044e389a072c05314764f8c0849534815b51fc9de8cbd01575624154407f85d2053c3f4952280a71d2ca5f94c10d3a014c03f838f2b3a0ba400082d5029e01649298041049e0a7489f90e30272423a03fd47f00a652fc34d800729821d2c4be86b904f203743fc81b3073612fc5c380611056104405582e706f602b493d865d001601fc46980e389ba338a03fc65d000201fc127819b1a5502b600092c30cca002c056824f211d02ae06e8059097e0e241ce82a101561c547dc9376812b19ac33891de80ff535490490491f424842029c003000e01fc3fc920701ba1d2c0d9910100a6530413c839b097e2e1ca3f80610002463485b9439208e10440fc80e5241e3dd41c9895680ff1d2c0d9910104f20da41c7916305d2067ca3f8059208e00c402090b7027201fa036c2eb181d01ae036806b00721d1c36586910df6025438b863f0121025601c86cb0a4e024651d92e080db01ac01c87470d9e1b2c34886a100da387491a86290c1a02442fa8d1f0be24bca048cd291a46305c9ef8caa80db01ac01c86cb00da346c6918c171a0a089c04a406d80721b3c2fa8d1519fe347c6088add09a617c436a8cf080d71d1c367838b0d961af403581e700da02442fa8a371a16304436c8cf0812328f46948d23182e038c571406d8e8e0e24035838b03ce03840e386cb0d421bec51d8a3d1a22305c571806d020a0bbc6eb82c1066632aa036c1e701ee136c08c8127216501ae03586cb1476344468d85331a0901ae36786cb0e8e0e6c0488d1b0716071c03586bd00da305c5bf8221012b305c67b8093021228f2049ce3b061502463a3838b038e1af4365806d012237944588cec81231d1c1c581c70d9e0e6c03586bd0d9601b404885f1181e2ddc1108c0f0d7a33bc5a986d526262b6c096814881231b2c3678d291a2e22c46864077947634a2036cd0519fa3794675406b94761d1c36586cf0d3a34a4035864100da184c25f955c80db0004367869d0b5201dc7a9800b0e6601b203bd29f1c4601b690e85b9241901ae36586cf1d761834035921d1ea64a7a035c6cb0d9e3aec306921d0e66002a034c6f927a9019e677848f1bf901965a4864b1699) (q (ReplayFast.packedGroup 6 0x342435b8a5f0ffe0b0c68741ed898e07aa0d5c005035506960828109162906060fa94952b9103e607c8112826b00dc7e6412d95b259e467640f9800e03e402884c7026a1bcc67d812d19da166c685412d99da00140d2813501f201440c08499000e131c0f686f30e96337404f852b0c7e53ac09689ef294228220f6c6f31586284c62b8c650b36516c0c08c730c6e312404f8b5a834b069407cc00707f213dc054812719da33ec0f680f9165907b600384c7093212bc41c925d0de6484c33494ac81f32a3c07c8d08835f0084966410785da54bc187903281c351fc154400583da0012039ccef13e2303a002c6bb000a0144039840508023e4469b8f9280e7001435d86b92add001635c80051f36104c20d84191f263e5c7c88a3b147a4ca4a3f8eea800b00143388f7e804b100c028401ba49e3982002c025000a45e400286950d22006c0398e4700424a1a00dc0e1000a1aec35c943d0c223edca7e88190035038600286bb0d72038430883e501be53f440c805d00420fcc00d8fb681c301cc00286950d2217644e480df00ba0084a284073800a4ae2012c0050d761ae4a2c401b80a21c4c35d871107f63ec41e983d713ea011422d4005800a006c039802500de3e74a3d40499476259a002c049000a03841c0810681c303847b440058092001435c8f832af2104ca3f81af03f20e04ae08f9683f31ae418b8e4327ee4ad47cb41af8d7203ba024c713009251fc6e5404982321c4c38586b90e2206bc1898048835f1aec35c9584800b00140f6821e800b001478381af0702077408341af800a3c1c06f81af001e07b635c8312800b1ae406f86bb03da2fdc00280c705e607e4189800e83f31ae451e87130d761a54348870b0e220e047cd8ebb27c654d41f681090bba01243bd812a83db1ae451e80df0e261aec385871104d6001417981ed07023e6c7a693e32a6a566c0fc41ed84d6001435c8a3d0e261c2c13784c70b0613b2002c6950d220314173800503d909be06f80c71abe1c4c35d870b0d723d5c7aa8ebb09fa0fb48b689c884d7037c0d7421f8c023e6a0d7c6bb0d2a1a4435c942304060bbc0d780051d75041e38986bb0e161ae43888119020d07e63fe8109009107b634886990e161ae416282c1058e0ccc39d896714ea3eaa0d7c6bb0d7231ba0c1c6491d81053674e8eb8820f561402440f9820e5522028c05129ce06bc9ea8c0480a3087c0c186cb00a203e4ab0832108b21814a0f8df081f3334460280f919a607e40d740f9829a087ca738e5b01f232bc5b6863726aa214419e889f139e191c07b40f99456053410f8183172a1d0c36586fb180a32bc6638e15199a522407c8ad0829b087c37d80510d72539c0a68ded199228ac27c8c05198e216412a8c9903da2db20a6c1a5043d01466028051195e09ac38c814c84d74f4c667863f04d609f4666426b829a087c9e98ccf04d61adca73862926aa0cf4b2185310c7e00e40548cc914565a5424e8dcd24f236e2135c70d0e0e1c549e98ccf1b92014410f834b176218fc5d4814d0d6e18a4a7388c924fa123c42f833d175e590c01c85311992472c054414da7a606ba028ccd300a21c540a6818303ca30143eb8b6c84cb17e499b414d80a206bc2fc93371809014638a870d0e0e087c35c826504d6372431f8cd701fa014464c8ac506a6502c4e788010b020532028c70d0e0e1c546e4805102063262028c63f043e03f4365870d007235dc664805101524104ab1849d1a7a3504298911884d709940c18cd684cb1c640d7862929ce3014afe888107b5066e0cd918e84a30884879421b84ae1924ad541ed8072093c01b8250835338b46fc40f98212131c072c1cb01ca03e2057ccf112fa02bc11381ed05ca06a20f6d57912f906a626392cb28d502be27b8cf1007202bc37b8a13035207a62968b54835306a455f41e182324614159908e812733d460a821b1a32340c11380928253303c78a814880d714b4a5a4037825200dc0f0806b0d9628ec3678d290d42341451d8719147a24b442c883f111a3c7465583e90f49078636581c59476305a035ca3b03c200dc36586cf168e28ec6918a3b1a5201ac2f2803914765cac38c8f1d1a2233043248bbb038a4dd45e28b7f19ce0ebc43682a483c300dc01c86cb2e561b3c6948b470e323c7468881c51d8a339a0e2c649041a21b49b841298d96043e51d8cf6806f28ec01b40a78056502a04cc02b1bb901ae2c3858b1d7d00de3658c170d96346c01b86cb2ef100de36580370dea34b201bc6cb0d9e34a45a380372c3621445bf8267113e03da01bc09900d600dc36581571a0a34b45718499271902663658cf680d701ac3658d2280d71b2c36780a71a5100de36587be80570d4cba1874703c200e40f381e900565b6c39d8359006d00ae0f081e701fa28ec01c8c9306a607a451e92750d4222646c78167003a00ac04c8439144a04a40f6806b021e0f6452d8ce6821f1bec0878313038907b651d972b20ea012c2678f8683c303f41a9874703c207b4b6d41e181fa0d4c3a381e104ca1cec0f6c06b2ad907861a992750e8e173207ec0070d9603f41a996db139e15cc132835a829b001c36581e11f9903f600382770ae609bc7f786cb0e8e03f455a834904d60ddc8bb89b303da3a8c2b98531098e071caf98ca9029a303c0a48cef04fe216451a427f97aa) (ReplayFast.packedGroup 6 0x2bfa146ca3b15dd0a2651d8b4c850f28ec5ee428594762d92140ca3b159109fe51d8b2a84fb28ec571427794762c7a13aca3b136909c651d826f013e532a137ca3b1925094e0849486824328ec09093ed1a450916189813481330c4c04c40839476020a10fca3b1a5a192c698421d94762fec3258bfe842728ec7a38d3083f728ec9358c9483eb1d1c5d541838cfe016a0a6c183029907861728cc2836714d4677407fa9fa206403f41979c722c9a0c3c2e105ca2e82055c497093602ac02d404d809a3b2a0c0d48f264d05ee10f805a82db146c02d416983661f320b3c60300a104f61d9805082671c1c0998c7f0dfe51fc784941c8267053c38486fd0e0a1bfc25f838d28fe094a08bcd4b290e318208ad47f207a046c617411189ee001a057c4cb00a1022e045850b0e8102ae294815d26b2226c07986e311a6167a045c2852c121eac3d792ed100a0c2c10e83728073190c295818c803b481490085052269003608b854d0a9e04cc27b9263001a0e1ca4e400d826613dca7e80af001a1b9496581f5003a018402f80ab016e007c138401d82660034372813309ee53f404581170ae60144057805f2742572400e811113c5003609984f729fa022c00681170ae6153402884c7015e00e44be8cbd027a045402f93a1003a00840b3843303223fec4f18a5b155904f609984f72aed045608a840507f6415c8cb82810279045613f81690802414414091928223059c0c8408b9e1a04ca006c133022e15b42b98749001a02dc81b808b001a04cc27b81170ada153401c80b7022a420421d408b826613dc08b856d0ae60442006c13309ee3c1408b856d0ae615342a78039018e05ec0458181001a05b20c0c08b08ae3f6cab8417b8266045c2b6854d09ee00e4786805f2906045208bc1331e1a04cc27b811700c232f405c81fb201d045e09984f700a202bc3a4823502f61b949d08ab5030215fca6d81170a5607820bdc1330d96564c27b80af00721d244be938b2db624741bb8375278e017c0bd801f04e905ee08c823500a253f4abb8ffb030e2aa20bcc6b709c505a68c882812099059e01c817b23e206640b340af826602bc27b8cbc815f02bc06f80af070e05a400382f282d313dc03040af80721b2c37d874904de0a8413580af02d2436cac98cbf042605e42bf96db065e2bc46cb81968427318c137826b0d960a8405781692b2609dca6c85e682d300e42a78168815f04cc05b826f04d60a8401c86cb0df61d24057817d02f102be01c84f700be008405c826f04d606d42198051156a55dc9d08c75016a329c00e81671ff6129c05b805b0d961bec320821304fa502c186938b030202bc26e8109048906d632181b4815f02bc659427fa3c610048f0427d93ee27cc4f583cd13d109de063940f120909be09984f729f909ae38a82a8809f2b9c9e18219009d090e01c805a825b1bd40964005800a55920bcc00502f104960028124847b00142ac421f800a48d2109c00516c507e6002939e83d300142c041dd800a37b20ecc0051d85074e00292c4839300147f341b9800a1fda0d2c00524f5068e0028f36831b0014a72417d800a53aa0acc0050425044e002871681d7001435740a9844e316a033c52700b703ac054805b00ce07c2054c113000e13ec033c3f90152044c02d815901d622a400384f719f605f40c68d0911de019a0c6d4530226001c263818d108e20ec033892d1d21063629c818d0c9a34320c6c6470d8e044cb0683dd1bf607220beca8f091e299a0acc11302b213dc00380eb81d632da0accc0d000a044c0ac874b1a16016c6848cfb146633b442c8ca1251638020accd0b01d630a40758d9307f202a46cc85390d8e03ac1fc80a9044e360c6cf40eb81d630320a1c5ed00a103ae67680eb044228cc084830b0fc621046df41398bf205f2075c1391a1203ac5198ced03a633ea09cc1390286342c08984f707d603ac089874900b614b42bc85311fba34320a1c1e900b504e600280eb0e320da4089805b027214b43a48b75055a055c320824329d6076209ccb7500b6055c7008d0881d7044c0758d1302261d0c3658ced14663854684410586820aea07cc22105be1adc3ea40f183ba58c2072c48d00a1016e02d8a32812f0edc028405b80b6025c29b8cec80b7016c04b92551586315c0e584e71179016e07c805b0152025c37982b91b3d025e6888c0d01f207e402d8051012e090c685409780b60344054405b80b603c404b88a300b60fe407c81051b42068c0728e4a825b18ac0f5410589de04b204bc05b15862ccc27781a52c322c5202dc097020a2cc407c8af700b60fe40fc8b2309b23a4c1ef920b0bda0b940ac410581f2025c57b805b028607e43a481b9165e17dc0be40978232050c082805b03f21d241fc80f9012e139465981cb050e48fc6a387ff091a1f746fe830b035608845e34097a9fa017c0308ab51cda400400e80b523e1016e0a181f90e9203e426381a500b6025c09c81cb19660634b6c8859108634d43f2830b044212345cd81ab1af104e60fc84c702862c4c58a823d165e04e40758b0d0de626ea09cc29b03f1025e07c81391b25016e07c81190286069402d86e507f22ad4abb80972111016e1fc907f15e21fe402d95752b91050e63280f918522b0c0e58c5702863ca4a5d414398ae228c272814283f32b6407c8c0d196e))) (q (ReplayFast.packedGroup 6 0x4964464931d25da217c436862124de1a24345825724c20c140a28219066e4f3411640898b2a0cda02bc18d01e2009c0ad80830dfe05741f9814b1b9214c43a7841d084215d46fb81950112031c13483c306720cdc08e86ad0d4245a416282cf0876107c02b807703e60c3cb73838723bd03c60c686ff022a06740ae83f30296372499c80f108f210ec356840307fa0cd4780811d06fe0df404783c881e3052c08a83f302ba03cc3719339018e04ec21686f101e21ab4355830105fe0cdc6fb829908762e8c3d0419d831a0454997811502ae06340e2815b0106067435086bd17b60e440fe83af0366085c1ba81e52aa60834211833d06d2067c98141b38d6e056c03b81f3036507f60ab818d022a0e4432094b90da106760ce818d0b6607cc08a81c50d6e056c0ab808303670cbc159842307b206ccb73419d822a06340ad81570c8201dc0ce822f04620e44a5c81f70c0e0ebc21c81e5084607f49228369041b123c15a41fd8c0e52e42c693471bb2554c1e1932d0cf507961908331058e0c9c32581fc833b01dc08a81570c824c1c1c8418d8c8207e40ab809082ef123c677414b87e6057404f818300b601d435483a902ed050e6e983c10106188c2c580770c4a107c2c2815d07e6050c21d86ad08060ff45ed814b02ef190408e8f0117f216ba0a5c15d0d5a0ce419a82cb17b61a7c08188a5133e090c21092df0cc60ca41304143813e107c0418624813f05741f98440800b045409f80050cba04640f98313217100561a881bd02ee0a5419b400588b600dc0f28243002a045404f80770e9a08f400285310ade0dd402a911902b500560a180150172357a0a1c07702b6162c138845b013e14c42a6842106ea07cc6be8047858e0cc41f38326802b116c04f8115002a0264002401580ee056c2c580470172116c04f86410e9a07cc32e81430d46163c0c683ef0872120c1ee80150fd216c42f185c1110e222c44788d9041a0b1c1d9853b064d050e32092530b5e4bf4aa883c7090610e41f7404780ee184c0a18046800b04fc3a686fb048600dc39c873d06ae110c189811920e642d428290b108f60012023c45b013e190408a813f0e9a118c1218037008e052c39e96db0e720d5c221846708f65894a4d414b88c6011c22d803703ca04fc3a6856f0a9e15340a5819d22b1052e12f838d0e6e114202ac037038a090c08a874d06360cc40fa82390555011e22d8641006e079437d8c25013e04543a68055119e1aac139856d029638441e688990b4a011a139c45b0c82045437d803700aa161412186f7038a2d1c612809f027e5b6c1e2804704320c243ed837504e61d7a233d0cd21aa141483d446388b6027c3208115027e07cc32e8fc7031a0fbc86b815b119e10e49238423065d116e03b83c1027e13a40e242d385a60b043eb815a88b3381c158407d852201f41974453878a0c1a1a7c29702160a220cec74d069e384c0ce424f91f6056a0fac037049e502c1a982e703e904fe09f8126886f2ad49de90bf00c100ce0f3852d0e9a0c4c3d3875b00650a7e23c8436827f03fc09f40db85de08841704033871e044c06d829f00651146854866f21ad0c463598310889b0f0411381c487f70da415a853305710016002949a87f30fe424a405187f60142200c40100a10ffe1ff8050880f101c0284405880a0142225c49300a10f7e1ef80508893134402844478a02129a21bc501086d10e628084388887140448d405b8a3a016a220c51f00b510ee290805a8867148c02d442f885e016a0b0c16100b510c628c805a8857144c02d44298862016a210c54700b510762a5805a882b154c02d440f8aa2016a206c51500b5058e0b1805a82bb057402d44038946016a1fec4a500b50fce294805a87df149402d43ed8dfa016a0f4c24f03d10fae0068afa87d3046459e43e78d6a53a21f2c3af1be90f662c586c50de60834211849b112237fc444968287af32341a543d5a39a4fd49dc43d18bee0142120c24107aa0f4488543d58b6a444a120c241221612e491e43d1a1d612e42db923a879b1074918805087971b2c37d80052a010f1617c82a483b3190c0ec43c386024aaa045c1d10115045e51d8116803728ec00d43c19476348a083ca3b020d00a651d802880cb28ec03243bf9476112a067ca3b019d012e51d804a82cb28ec0b240e79476039a031ca3b00c50eee51d8c7a876f28ec87a43b3947638aa1d5ca3b2b050e9e51d8a80874728ecacf439d94763aba1cbca3b1ab50e4e51d953a872328ec6e143899476493a131ca3b04c50e1e51d8db6870328ec512437b947629fa1bcca3b15190dd651d8e5686e728ecbac436b9476586a1b4ca3b2dfd0d9e51d89a886cb28ec48643639476249a1aeca3b1c7d0d6e51d8d0486b328ec6a74355947639da1a5ca3b18d90d2651d8d38868f28ec6d5433194763812197ca3b19cd0cb651d8bc0865728ec62843279476383a191ca3b1b010c8651d8e1e863b28ec4d3431b94762c4218bca3b156d0c5651d8c30860728ec61042ef94763182175ca3b19810b8651d8bce85bf28ec5f742db94762e92169ca3b17fd0b3651d8d1a858f28ec71942c19476359215cca3b1d110ad651d8eb6856728ec69842b194763992155ca3b1a890a9e51d8b8e854b28ec65542a39476352a14eca3b13050a5e51d8c94852328ec5bf428f9476) (q (ReplayFast.packedGroup 6 0x1360778005098e1efc2678745187a071c02680050a5618a40dc404d84861bdc3a286b7000a0134a4382a303560954170404d84861bdc3a280050df604fc1c08cb3034a1c0cb5182e0800b0cbc247815b009a018c0e282cd000a01b41b3817100a901b601b8115027e090c015806d04ee09d403c406d848600ac3a38239022a09f2034c1c502b609941e04063809a018c0ad806907822b84015806d0486108c37c9371270e4bdc323817480db00ac132832a80d31d14015826f0df60ab4034832b020a521a034c6fb0e8a0ab4015815b04de01a403b81c50c82453498380e480d3090c211802b0df209bc3248f2d111a25ec45682810cf224fa031c02b009a09bc60793610432018c2f1806907821904aa3839c80d3303c034802a80c7303c137802b26c21be41a3804d02b64f5410c83210df20f0432080e502f24c1c0c6404d80560c640268063005609bc03a806d02ca521a036c07504861d140ad802b04b61adc37c826f12f621dc5318a970e061f2c44687ff067a1f94036926f0c4a0c741918425067e09749ce8229119501d618a824302b60cac211802b06320e9c14287450df22d1c4ad9355067a01b2026c15b0056013460787d705bd01b6323864900da1cea026c02b02b609bc121807504b6013419581150502051ca7f404d8056096c09f824306324f0c97287e1067a22346f78077189e191c937804c80eb04fc121802b04de0a14196836300ea4f0c21187e10fb601e444692f7062e188434485090a62247203ec40f02d900ae01582a500fa0cba048c6f502b501f604c809104de01f404d813b02b6090c0e286f50d6e18f411088c925da0c14934885f0d1a0bdc6c4407da75601f4083409185ae029c01d402b84de056c01582ab01220c0c35b86f50486108c9b8886d1e5a01dc3a283030df64f541e080e50c824c1c1568219051a50bc1514091891e052201ac39303d500ae0ad826f038a1adc04880a705ce00ac01a807722b21a8410d90a2806b071402380a705d20d4c9a786f504de1b3c05d803507b6191c645888d037a105419b825724de0412015c09102b6071401586b70dea09bc4648841021e0d6c0fa93c105990246137815b01221bd40238243059a071435b88c910820edc08793c106b502460798090831b192403b40f3838a1adc0ad826f01e619041e0832f084653cc3a280370e720dd493b40f382b609bc1978423038a1adc37a88c910be05d432380f282eb1d1401b873906ea2e0a0b9c06703a5058e2e98259265d05566b682052015031e680853b1b79023603382a902ea02340b183fd018e10bc21d4129821e04a40a5c62b02b504a61b980470d6a4c74436885111aa071413e810b01ef4ac407b815a81f303e412a41058662042c18d40f9869e0ac207bc68b05ee1a041ea82b281e314c4220407d80fa09f205fc221052102ee3a387390cb2403203ac2430c8e01d409f826700ee58b46278531067a056c21182f925ca0c1c12d87db2a3e0a1a03ac243087a191c3a286b70632056c211864900ee1b3cb168c4f0e360a7c19e82ed007648948e4825b05b501b6367807680d70a3408582a280af14bc137852d07e61bdc5a3931d25ee015c035824f02ed01ae29683f30dee2d1c38187e5100e4c749c88715004e14bc387832b05560c8c9b0821900d60b1c01b806d05760cf41c8873b0c8e54e40bc83c10bde4c1c03b406d8a5e0cac38a802705560eac9b0406ba6c20be438a8a1b270a041413d832c80af015c29683f30a5e01ac1908533064d01ae31a870f0a6200dc39e833d168e14b41f986f70e2a009c035806d0a660d1c0a482bb181d01b61f986f70e2a009c1a58359057632d2035c6f70e061f9498e939100d614cc1a3812900da0b7c13d927c80d70d2c65a828705c62bb202bc52d07f60fca026c32d06561f5c1554033804e056c04f8b47006605140ae832f06ea3bca019c0270e2a011c026803300ae0bb401d810300d6027c05d815b0dea18a4187872d22f60c0417f80db0756531c9d7954f23a6223493980768067011c0138103013e02ec0f38075006648b203ac047020604fc0ad809b028a057403a81fb07ae0a5a03ac6f504a9009e07882b300ea009c0ad80830dee1ad498e925d163a0d6a05ec297181e0d2c0b9958e80af015c09d40bb816a077c0aa94ce80af015c04f80470c89015e37f81dd00ad02ce87984ab0621027e38680470241026e0238290804f03c4158804705c201d401380770c9a03dc44e925d2a5614ec1ae4027804e059c02382e101e201d437b8b47003656a2013c6ff02760774659804705c218dc07880750dee009c04281f729720f3cb9c80f905dd01d60ae8074804f1bfc01381dd020501d607886ff07e6026c03a80b3017602f405f8027013e07745e1409b808e026c35486ab0d3a068a04dc13b02961bfc1f981130136027c21d85750d5a065419a833901ae522a04dc13b02961bfc0ee83f3022603c4023818d00b61f4c2ba81951bee067419c80892e7202dc214809a833b24949748429281e5d120c6c13b02960fcc02386ad08060ce445296fd086a09b41b792e925be0f040ca82bd0b5d052e37f81dd07e603c40618421042a016a09dc047020503c602381f90205015e042804782b6071402383c10dea4f52023c18d0106015c0ab815b01e2087c0e28641008e03ce21186b70dea) (ReplayFast.packedGroup 6 0x42ba032c005000e07c427d405780ae14bc5aa805700c62d3c00280571152304400281110e96015c0e48c15149e3002031c0050e9604cc0d24057982a302c6048ab9000a1bd45098007098e18ac4d140558a5606d2027c005000e1d2cabc838e809b057c607404b8a7614d45924049800a012c0b5869b297e1c243838119000e012427b86a3082e51fc2d4845f009a3be4027875726624d5c32f8ae8809f00141f6874b01620e340d78438809b2b4c961895280971c24a3f9379252a372a024c6fb0dfe00143a58436808f001422b976508dd00f600286cd0dd21c344bc858d2ac210242ee828b2bf500ee881921f0972486a01bc00507ee0e945298413031205b201ac001295254b425c90fa806714cc2648e63243d00ae25d8d0080530014003835f148e406467e4027800a001c0f78c971ee629344fd845d15ca3b247ee85631971006e60793d5166d005600888d28027086431590f2802303049864005838a00440a586b7002600ac0148033002a01ac153802700364bb4002925902e5009e0158015002601ac229401580520b340a580910d6e22b44408011004e00a40ad8035000a00dc3a383530c8605ccb6d81632bfa030493a801507824564983844a806b04a4013c091006600a435b814b05be4e3c0134033821e056c37a801302960944085827c805300a40198373002204fc35b814b10a222b438188d5111a1f9407b8452805300a40a5803505620ae410980ee806b1bcc008813f029602fc879403383b20012015c01302960e04a43402780260b841dd93c1050d004e0088013000a542c1e0815b04ca004400980052a16009c37d8747034a0a9c0ad83c1072e285a009c0330056004c0238035054500ce008802b002604540a59361089a055c0198035821203ba019ccef091e0cc2015c01100260454023801b8296521c08b82630069004e008814b005604ec019809b06e604fc0b3822106160ef43f28013003500ae01582d3002204fc152814b07c20b8416f825301a60a1a015c263168e052c0674019a73a088435b87030fca2b9c02440118056052c0ad86f500220bbc140804b06950046014815b009a004401586f5051e0c541bd86b502961c0c3f28255116a0b6c09483488023052c0158011009a00ec0e286b502b61bd438187f10fca0b0c46a804f007a192c00c403d916a0b0200cc6b50dea1c0c3f2810b061622b444687b100aa0d041a1829d20f2069c080924327761a2c01e8621072a1d7400c87a30f9e501c34092db282a2e2202ac6b5190a1a0483c404f82b60a24146806506360d045e483850ed21c9c0a28067083e03c201dc15b0dea00ac094803b0c96087407c8296807704a401d804d0d6a052c0ad802b0586235444f80110ce6059c02b804f051209fc18d9213288656b41ce404f809a1ad40ad81290586227c46a814b00ae00ec33981670bc61ffc0088055058e0c741939213279248fc1a181cf009d015e094808480ab04a4015815b0dea052cad68ed7043250bc02a404d8022056c37a802b056232cc13b83310712013409482e108b20f045a38bbb0192059cad68cee8023056c0088cb30dea0ac41c4804d02520b84171802b04ee2d1c06d8a58809b32cc0a582a306f20b9410481da8023056c02b8011029600ac14686f506b2012ea2d80ee8023018c15986b502b61bd409482c311aa00449dc86c726aa0a1a008c06302b6052c159864b0d6a3b8c41e92ed00ae0d141a181c5025210f437a802b029600440a2804d0932012c9d2827e809b1bd40a5802b275e223435a82c30ffe01a40268491090e4e74036810b02120d940dd406d89660c1c345844480d300ac37a814b06c60c5c1d193a521e612cc0809243277601eca0383b102d10046015812902960a4419e86f50d6a0b8c0088257067609f417b907880c7015c0ad814b00561bd41a4828f02520b6c00987d902fe0c5202bc14b00560acc35a8ee325da015c14788b50629015e0a581da809f1b1c390853d036e20bc1fc4049834222b43e590f324d20a4c08682b7019602041a687f30ed5009e04f80268057012418c8027013e00ac0e2814b021e0acc18c8027013e00ac1df815b0dea026c35b864b009e0b8c197835b00222d04642825702ba5be2027c15b0c961bd4013809f064632d49d78b41190a22340ae8b4b028501260e283c5054a013c024805700c60e0c14840638d6e0b6ca37815a80af0bac0278049054a071402b836d065d015e02b8324809f071400282a50df21adc0a5931d0e064e443f2806300d2013c16d4069854a0f840e24063838a1adc0a582a50df222b43e5815b00c60a4412d822124a1018e002815700d101566078b4702960a040e880bc809b3e7c026827f01a60a22026c10b011500a6031802900da01541218745009a00dc1ac807506b901b603183810052090c37b8745009a03bc002806d035609fc65a828706d60e82036c063070200a4121804d01de00dc036835904861d1403ac23904fd01b61518cb31e7e09da031c029009a03bc1ae80050e8a1bec0d2812100d900a602680ef00c600a409d806d8106094c1ac4029809a0d540778063021213840148245023207bc07384fd210d00a603180ef09c201341ac80ef00c604240028a9f04a60dac0b9802880c70d74026c10f009a03bc084812d02b50156002852b0e8a05f40f4863f08b5)))) (q (q (ReplayFast.packedGroup 6 0x13e31b863517e2055c710404999de303c755809707a24aca01ccc0f167e004c0858038808f1bd475a40399d6a18ac096802521bd004e0098c09000e32cc67786b714be1ffc1618cf48027004c002800d19f1004e6048005000e1adc659800d19d60344678820b19e6237464e801305e22dc2009c0050e9219040d5817d19ea33645a083ee801f1e6491f4007800a013c01c8cef000e003c37280490026018c3a587f502a1004e031804f00ae011c66c81270c7e015403386f704aa2dc4029801319e9018e031805700ca089c2fc806b00ae049c0d8406b800a18cc02780390e9607246a4807080cb013c6784063809e3364023c04f02ee00e6002800f022a04640888039008e0f4c09f80070dca059c03590c2808f001408880470c820332023c005022204fc027805702ce0f8c5b84039800a0a6c0028007001e1b940248039022204fc027823502ce011c054805680ab0014003800f0dca012408f404f800a015c3a5804f0de61bdc37c8055027e042403180ff14520fcc0ae81c9032603f451f406380ae013c02a86f50449015600286870d0a015ca4f8006809f013c0938055009e015c0848a2d000a018c039864100ca015c027810901fe001c263863507ca00143208007001e1b9461280570b6216a410c82310d56163c9b08a2917b64b8c5f283770f2101ce02a8057009e042497c8073145a28dc1dc807480e7015402b804f021204fc0858073091e27a203ac00500ae013c084822726c228a42fc806300aa001c26385a11106210405584ac80c7015402b804f021204fc031812680d34f5451b406380ae01a41f0806280d3282c2478a0280c7040c5144055800a003c02b804f0212001c37280490e96015403180690fea049a034c005027e015c3a580a126c228a40e4806880c7018c0274069a7aa29da031c063024d015602b81090c6e18ac02a8063044901560028007001e1b94024874b13c61fd4a24404f809e18dc3158b7d000a18cc31a862b0c52001c00786e50092047c0028057000e131c672806711ce210c3f2830b04323484029c005001e001c3728ed70a05013e002800703da015a023c0050222001c00786e52742425a007c047024e01540028047023201ec857800700a601840888069009e130485a8d730d2641fc20d84171abe003c03b81d7211d0156002800700ea01540348499098e12bc421879b028101ee002800700a6011c08c841100c101d6002806900aa1264029804f00ae001c263874b00ea12bc41c925d108a0e6c00094dd147228fc51a92130a7216fc6fd4075800a011c08c80530222018202aca2f000a01a4023811900a6013c030811119de015485a853919f101560028053008e0464030811119de013c349907f039a0152034cceb008e015c1cc800500a601a46808047023201d430585ef216d01d60028069000e01d4023811900ae08d4115908e80c331d4030805f215a02e4010805107e242ba02ac04715a9014e00294c51fbe013c02380570d6e001c263874b00fa089c029813f168a01ec02a810b166e53b47e24055889633ba029c00500ae01f411394c51fbe014c02a80ad18b501560028057044e53147ef804722d6345402a83d319c2046409e90ac80fb001403e8fdf008e046465e908e80fb0014a6085e3298a3f7c0238057000e131c09f805319de042c59b8b250c66025c629924080f7065c02b4053800a3f7c225404f800a013c4be80070836112a027c005001a011c56d8005009e003409a814900ae33bc3658007098e1d2c0858239116a05cc3f180fd10820e2c1c784af067a0ba424b84990fd60f2c0a28433081e26f4237404f800a003409a814900ae011c677897d009e014ca62807b15622fb45f5858b116a1f6c11f8bd480f70014023800d026a052402b82f919de001c263807b1676088461f8e7480f70014006813502921f5c02b405380ae2fa43eb8ea6809f001402b82f90bc600345dc8092808f0014027805301fa0facada874b0df61fd44be85e3008e01ec0f186cb0a5e52d4237932100ae001c26382fb14860014bb294771bea125c03e407b80ae33c46a48c86808f0014027805301fa14bca5a86cb03c60ebca3f804680a7001402781e7000e13ec00280530e96013c0f381c900f604dc03d804f03ce347203dc053009e079c03d80810c6a33bc02b8cfd035a28d2040c005009e079c3a581c919bd01ee0028053009e3f7c3a581e70392001c263807b000a014c3a5804f03ce072429c83b480f7071c2b5886f24ba54ac2478ce280a70014029804f000e078ca8d4079a2d6066a029c0050092015c029807919d601ec314811f0a5e57ca03dca3104a6327a03cc00500a6013c0f381c700ae1adc00384c700f233bc809958f19f101e6002805300ae01e442c8005009e079c02b86b7000e131c3a58a3f13fe28d431b8fc480f3001402781e700ae1adc00384c70e96052465681d51f8901de00293a3297d01b6002897d0cca526c00580e2809f001402794990e960e2c1c782c5284601b2027c005009e014a03ac41b00a501b6101949c80cb00143a5817a80af015c603800500ca04442478c0e80cb31d4002800700d21b94032811909f604fc03690c32aee100485e406d800a001c0348065023213ec09f806b800a1b94abb8051080a4322034c00500ca046400384fb027e31d4856957700a2) (q (ReplayFast.packedGroup 6 0x111c218842b023a197404c801317a1003600b801904f2032400a84470cba031c8ef9209015e10fc90f805d0022103400640278086009c02c406ba3f247dc81d91f5289a43e2009d0ab0956033c009405d813203cc99e4027808e10640218083046e081cacd862d026a104c10c801904f2032405b80b50172035c06e8667018200e4098904317ce160c2ae8026808f00640238031015602f403e860f0d3a19040e14047812620649df807d015a1a743d0860e8033029c05d808f00fa024c035401780320b2402e8047014e041403e80172015011e00c805d059201bc00380c9048e3facacc81531ee23ef400f900b008e02b403d80512436462403b91f880f7001c0649211230e47dc03bd26b044e038c04194fc80a3001c064807724d601ec8c1822700a253f203dc64d01b501de06491fd01aa440a02ec107021643ba00cc2c90506029c082807d0e1a04ac0aa4007800e032400c80bd1a0e34742648cf88033034400c4007806e001c2f180bc800f00640649219014a34ac0038019014a0324ace80cd0216052ca544019819200640038037015601f4053959d021603341fa94a91a55006600c8007004a0ffc06f93bf00ba51948ff40198192029c03e80ab08960062003c00700d7029c05d808f00fa00b60558030800f03240038077005a01ec17291d907fe47549d494fd00d6115c0d4407b805a178c0648007191e01dc0418ebd05ca18cc7c08fca805b032400380bd1d6200dc68084c91cbd001e0648007018a00b4056807f0e1a1a7403d85a90b56388cacc865d001500b601680d1810601ee064807a805b034c00382cf018a034406491d123b2091c107802d04960ccc1fb8fbd287e03da06ac4bb01ed001e12480c901aa001c0c240d58192034c041807b9832349409c807a81a7032400080d3073e4d0a069c0c90c1e08042d380b90cce050c2df80c907ea001c8ea40d18192001a004c0c9014a00dc056807f0e1e1a7c004847d1d3e0342063c001006202940648037018e102c04d85bf01a3340416c84c91cc5031e063866f238e474c30e81ff104e1182063c43f0cde474a00ac0c9006e00c4052809b018e034406a846501ca04ec00082af027a35cc09f9215002a11e4069855d01f60704881413d8cba487a09dc0c902760044168921e8277029412440e5819200dc01880a50136031c33780d081a700dc064916122ba004423c8ab30eee157488e91570382437412484bb117e0002068d1d723b611e46b98015027e1ddc2ae914b23be47440e082bf01f643c2063c09b0062029401b80c9096e34040578f8100ab01542b18c0f1c1239e431a85ef0c9a05e2057c09b006e12dc06340a5811e02ea04dd1d500620324338866f241e4844047865c806300dc057840707fe00c405291bd00d604ec8ea856901ca0b9404d40a5806e101c01883ff004a47fc8e980a50cde050a057d4fd006e31d418f83ff006e475405780c785ca0152024c4b7023d00de0248803006e02ec04780a700fa024e08580df103253f408840498092037c0684049806e02ec2e48001014e01f4386808f020a4764024824d231100de0648037242e35cc008813f0126200a028c083029900de0a3805102160524064813d1a02031c29880d3006e0b149058ae509823ac487e80cb0ace457a028c10b07ea482c200805124323e0c90141478292200a09ec0c90cba486c0a8920b2952193490d81472432032409e80c9243656640a69189044e306209ec08307be04f20a8c1472432052c08588028297104c1fa4147828e052490d85b50b6e482c74080008293032432e41478192042c8ec866d0cba486a080d0ff22c2483425d8100828b0f7c9054143a436009490441418ad2458204ec33d013a345c199824b001504fe00893ac827b1924743403b819247f401d80f6826f026409b409f956a15ea009c09f00262c8446e8b1a8277457c1ff915a815f02bc2248cee826f08ec06d80f7048246ea079c0f319d102263878370800f001c0f0400d800e0222002c00d000904d600381808267001c0c3412d800e1172094c005000e362a090c18b0009047e0038b98822f001ca48409d813a001208ac0070c71036606c80048223001c6bf410f800e2e7a086c0072bb1042e0039430820f001c7834105a6d60012081c007160104060038a4881ff21cc00240fd800e4c9a07cc007284103de0038a4681e7001c64d40f1800e2932077c0071599039e0038be081c7001c5ab40db800e2aba069c0072b150346003947c819f001c64e40cd800e3eba065c0072055032664b80048183001c34740bf800e1cb205ec6ef000902ee4bc8004816313dc00240ada51a0012055c749000902a636e8004814f1b3400240a1800e32c204fc0071965026e0038d7a8133001c1af4093800e0bca048c00703dd023e30480048117001c65d4085800e0bb2041c60b00090206374800480ff1bb4002407d8dd6001203dc007198501de0038db080eb1b840024073800e39fa038c1a50332044c04782f4808b00147be80b7008a08441248605276101ae7be80b91dd90196003830c80c7004c56a4057800e063a02ac0071969014e003933f1805013e1f78578809301fc11a4047805a4c2201cc0072e722a7200cc039009233bc607801901ca388200cc047000e36b40ab8bf105c610f4027816f0d6e1c0c9aa88070031) (ReplayFast.packedGroup 5 0x347df80010cba002c09991db0012477a008c0130022005e0018235010a005c087916b22f5005e0018085000e3f74099917b04462d82009c003010a054c00983f72646104c88f401388fe11f406480f90026020c056807f0e1a1a7493885a88027000c003823500f100460018235006e02142b18b5d230e01248bd400d896e01546804003808e006400b80c90006041c08580cd01be0454a2b947f001a004400983330d420bfc03e807f0222020ca1a4011a8fe000c06f80470216045c00c8e23082602b400881108027000400380c9002603dc06d800b006a020c2988fdd01c5004e87c8e2f23ee00ac8fc400da8fe000c06f810b020e032408a8019019a001c7d294010f3e04c40c88ca5004603bc07491fc8007006c055807d0d36000c32180d88007006c0558561008e004c20c84130106003413c80c928fe517c13582a10b06109c2bc80dd11ea0074001879f00d5000e02380170002001c01388d3247213741fc8003105d009e00b80010032001c064826901b6014c071822728e1007607c948a8007000c1a280a0803751fc00380470026020c064801d0826005420f8027006e106400686f304d600a47d294010196064421d8ca5265e006c02581408053005420f84dd01360064064865d006e001c37994470976382c9ea8c46803b011c0098419001a007413593e8803b011c0098643004e00dc20c8413001a03f400b80010032032401f801d0f7a00e40148269007601440198d17006a33f2019c0c90ac600cca968d0080a31bfc321806700b6115408981610852023201dd32f00ae019c22a881d08525d12014c03701920264014403980320522014c05100f5007601f8027008e004c20c8413010600347d28361007202a434e869b2802190c06480fd0032044c2278067075a4cbc00e865d01924cbc3509401006e001c01d81bf066a00a201dc0c9265e1a8401b800701ce02fc014d0ab005212ac0198cee8073190c07e8019019201f4382870f201611540ac8e7d007259cc0754039806e001c06480f5025e00bc098842903822f4485584ab19de00cc6754027801a1a7c03e870d01c1004e0068017223d003600c800d015a52ac0089271017a00dc03f86a10e1a010c02380170192250416a947f097e199c0608d730476048c0058137013a158c11b8d012aa613540804011817a00dc03f869d015a1c3c38680430432006400386f301920f342d4823314a61974316959b040e3ccc3ce83f72246031406180f9007204c401d814d24d602cc731400d8086011c00c80070192020c2098419026a18b4acd8237040e009c38687050e1e02ac0548125006e003422a8ff715d6))) (q (ReplayFast.packedGroup 4 0x84005841b2afe546c0309571017259c452a8435021213746d4804c8017002400f82470086447a004c0010006017c02c841b082202dc05a80b9025209242ae866500163404a6a809505f9001e000947f1e1a001400193a100822e1c20d841100b2046c6e09639025202dc05c8d7301da060c123922d262e01b2002c003000e00140418091023200f409390b720fe17bc0964007800e0024001800101220464093907f025a03c42f4841b216d00260018001001201d408c8127012242dc039907e8013029c040808f000f000c002c4fb0001000e05580050006001c07f83e9001201a450940098002000c08c8007001202c405580ff098e018c00690ad012e2b7404581cb001d003678680008013000c09340078002000c08c80b1024e0182001c52d000202c45aa40018006000405380bb011e01f4042802c8003001c0018001010a00c2000c00700060004a4b9323174e010c6d2802e8003001c0018085000247649a1811f0266054c0a24001800e00241ff8025000247fc795809e800302f400380a3233201140004009a3120ffc0129187264a4612003c007001202f40418011001a005a008c003046a0214043811f22f5003605585310a76013a004c0130006021400386f3019200dc0088083024202b403f801501361c3434e955d083e) (q (ReplayFast.packedGroup 1 0x23c040947f0112040a003c005000651fc00381030012053c966810d01be042c083808526f20644a2b82dd00e10026003800128fe3c3400280030012) (ReplayFast.packedGroup 0 0xca0b54000800309f6000c0028007014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39332 : (runProg 6 (evenMask 217) (s39332,get4 s39332 0) p39332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h90 h91 h94 h104 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s39332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z6928,(R u1 Z3 1)⟩,⟨(R u1 Z828 1),(R Z4772 u76 76),(R Z7742 u28 28),(R u1 Z828 1)⟩,⟨(R u40 Z1824 40),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z5712 u106 106),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z269,Z3780,Z7074,Z269⟩,⟨Z1088,(R (R Z4868 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5401 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,Z4079,(R Z7255 u28 28),Z446⟩,⟨(R u121 Z1280 121),Z4990,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R (R (R Z5476 u27 27) u91 91) u107 107),Z2295,Z2295⟩,⟨(R u62 Z3181 62),(R Z6131 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4408 u117 117),Z7520,(R (R Z677 u30 30) u46 46)⟩,⟨Z1649,(R (R Z5221 u27 27) u91 91),Z1649,Z1649⟩,⟨(R Z2505 u104 104),Z5606,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3412,(R Z6495 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,Z6968,(R u65 Z23 65)⟩,⟨(R u20 Z875 20),(R (R Z4793 u76 76) u90 90),(R Z7768 u28 28),(R u20 Z875 20)⟩,⟨Z1876,(R Z5338 u90 90),Z1876,Z1876⟩,⟨Z2740,Z5737,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z302 7),Z3828,(R Z7108 u28 28),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R Z4889 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R (R Z5423 u27 27) u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2957 121),(R Z5834 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4227,Z7300,Z493⟩,⟨Z1464,(R Z5020 u106 106),Z1464,Z1464⟩,⟨Z2346,(R (R (R Z5495 u27 27) u91 91) u117 117),Z2346,Z2346⟩,⟨(R Z3232 u64 64),Z6245,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4527,(R Z7578 u28 28),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5242,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z5630,Z2586,Z2586⟩,⟨Z3445,Z6576,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3713,(R Z6995 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z943 u27 27),(R Z4819 u76 76),Z7831,(R Z943 u27 27)⟩,⟨(R u40 Z1928 40),(R (R Z5359 u90 90) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2816 126),(R (R Z5760 u106 106) u107 107),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3868,Z7148,(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z4943 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R (R Z5441 u27 27) u91 91),Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R Z5859 u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4291 u90 90),Z7409,(R (R Z570 u4 4) u28 28)⟩,⟨Z1557,(R Z5043 u117 117),Z1557,Z1557⟩,⟨Z2423,Z5527,Z2423,Z2423⟩,⟨Z3263,Z6316,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z749 71),(R Z4615 u107 107),Z7630,(R u71 Z749 71)⟩,⟨Z1736,Z5266,Z1736,Z1736⟩,⟨Z2634,(R Z5659 u117 117),Z2634,Z2634⟩,⟨Z3503,Z6672,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3741,Z7035,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1044,(R Z4847 u76 76),Z1044,Z1044⟩,⟨Z1977,(R (R Z5380 u90 90) u106 106),Z1977,Z1977⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z5784 u106 106) u117 117),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3976 u76 76),Z7204,(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2255,(R (R Z5458 u27 27) u91 91),Z2255,Z2255⟩,⟨Z3114,Z6044,Z3114,Z3114⟩⟩,⟨⟨Z641,(R (R Z4339 u27 27) u91 91),(R Z7450 u28 28),Z641⟩,⟨(R Z1602 u91 91),(R Z5203 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2454,(R Z5582 u117 117),Z2454,Z2454⟩,⟨Z3326,(R Z6410 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z794,Z4731,Z7705,Z794⟩,⟨Z1779,Z5285,Z1779,Z1779⟩,⟨Z2665,(R Z5683 u117 117),Z2665,Z2665⟩,⟨Z3568,Z6897,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z6935,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4776 u76 76),(R Z7747 u28 28),(R u65 Z845 65)⟩,⟨Z1846,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z1846,Z1846⟩,⟨Z2700,(R Z5718 u107 107),Z2700,Z2700⟩⟩,⟨⟨Z287,Z3787,Z7080,Z287⟩,⟨(R Z1097 u30 30),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5407 u90 90),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u57 Z2945 57),(R Z5816 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,Z4099,Z7262,Z456⟩,⟨(R Z1312 u28 28),Z5000,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2316 u46 46),(R (R Z5481 u27 27) u91 91),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3198 126),Z6168,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z685,Z4427,(R Z7527 u28 28),Z685⟩,⟨(R Z1654 u94 94),Z5227,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2512 57),(R Z5610 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3420,Z6519,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z6976,(R u65 Z31 65)⟩,⟨Z881,(R (R (R Z4799 u27 27) u76 76) u91 91),Z7781,Z881⟩,⟨Z1893,(R Z5344 u90 90),Z1893,Z1893⟩,⟨Z2772,Z5742,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z309 7),Z3835,Z7126,(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R (R Z4922 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,(R (R (R Z5427 u27 27) u91 91) u117 117),Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z5841,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,Z4251,Z7332,Z515⟩,⟨(R Z1472 u30 30),(R Z5024 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),(R (R Z5501 u27 27) u91 91),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3242,(R Z6256 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u7 Z720 7),Z4548,(R Z7591 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5247,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z5634 u117 117),Z2607,Z2607⟩,⟨Z3451,Z6596,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R Z7000 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z4829 u76 76) u107 107),Z7849,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1949 u46 46),(R Z5365 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2826 56),(R (R Z5764 u106 106) u117 117),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z334,Z3876,Z7156,Z334⟩,⟨(R u71 Z1167 71),(R Z4950 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R (R Z5445 u27 27) u91 91) u107 107),Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z5878,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,(R (R Z4315 u27 27) u91 91),Z7421,Z615⟩,⟨(R Z1574 u27 27),(R Z5052 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2430,(R (R Z5547 u106 106) u117 117),Z2430,Z2430⟩,⟨(R u126 Z3302 126),Z6348,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z765,(R Z4635 u117 117),Z7637,Z765⟩,⟨Z1744,(R Z5270 u106 106),Z1744,Z1744⟩,⟨Z2646,(R Z5665 u106 106),Z2646,Z2646⟩,⟨Z3515,Z6884,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R Z7043 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z4852 u76 76),Z1051,Z1051⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5384 u90 90) u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z5790 u107 107),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3995 u76 76),(R Z7217 u28 28),(R u1 Z398 1)⟩,⟨Z1222,Z4968,Z1222,Z1222⟩,⟨Z2259,(R (R Z5463 u27 27) u91 91),Z2259,Z2259⟩,⟨Z3119,Z6060,Z3119,Z3119⟩⟩,⟨⟨Z649,(R (R Z4351 u27 27) u91 91),Z7462,Z649⟩,⟨Z1606,(R (R Z5208 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u40 Z2472 40),(R Z5589 u107 107),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3341,Z6424,Z3341,Z3341⟩⟩,⟨⟨Z804,(R Z4740 u76 76),Z7717,Z804⟩,⟨Z1791,Z5292,Z1791,Z1791⟩,⟨(R u20 Z2670 20),Z5688,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3591,Z6901,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,Z6940,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4782 u76 76),(R Z7753 u28 28),(R u65 Z853 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u84 84),Z5727,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z291,Z3805,Z7088,Z291⟩,⟨(R Z1101 u30 30),(R Z4877 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z5413 u90 90) u117 117),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u121 Z2949 121),Z5821,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,Z4119,Z7287,Z462⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5010,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2325,(R (R Z5486 u27 27) u91 91),Z2325,Z2325⟩,⟨(R u126 Z3204 126),(R Z6196 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4455 u117 117),Z7539,(R Z699 u94 94)⟩,⟨Z1659,Z5234,Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z5616 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3427,(R Z6538 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z6981,Z35⟩,⟨Z909,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),Z7799,Z909⟩,⟨Z1902,(R Z5350 u90 90),Z1902,Z1902⟩,⟨(R u62 Z2781 62),(R Z5749 u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3858,(R Z7131 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,(R (R Z5432 u27 27) u91 91),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5846,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4267 u90 90),Z7340,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1490,Z5031,Z1490,Z1490⟩,⟨Z2401,(R (R Z5508 u27 27) u91 91),Z2401,Z2401⟩,⟨Z3247,Z6284,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z733 71),(R Z4567 u106 106),(R Z7596 u28 28),(R u71 Z733 71)⟩,⟨Z1717,(R Z5254 u117 117),Z1717,Z1717⟩,⟨Z2612,Z5646,Z2612,Z2612⟩,⟨Z3458,Z6622,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,Z7014,(R u65 Z71 65)⟩,⟨(R u20 Z977 20),(R Z4836 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1960,(R Z5371 u90 90),Z1960,Z1960⟩,⟨(R u56 Z2834 56),(R (R Z5770 u106 106) u117 117),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z342 7),Z3880,Z7168,(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z4954 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R (R Z5449 u27 27) u91 91),Z2247,Z2247⟩,⟨(R (R Z3069 u91 91) u107 107),Z5910,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z625,(R (R Z4323 u27 27) u91 91),Z7440,Z625⟩,⟨Z1582,(R Z5194 u90 90),Z1582,Z1582⟩,⟨Z2441,Z5559,Z2441,Z2441⟩,⟨Z3317,Z6372,Z3317,Z3317⟩⟩,⟨⟨Z774,(R Z4659 u117 117),(R Z7688 u28 28),Z774⟩,⟨Z1757,(R Z5276 u106 106),Z1757,Z1757⟩,⟨Z2651,(R Z5671 u106 106),Z2651,Z2651⟩,⟨Z3527,Z6888,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,Z7051,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5390 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z5796 u107 107),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4015 u76 76) u107 107),(R Z7238 u28 28),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z4979,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2264,(R (R (R Z5467 u27 27) u91 91) u106 106),Z2264,Z2264⟩,⟨Z3124,Z6080,Z3124,Z3124⟩⟩,⟨⟨Z653,(R (R Z4363 u27 27) u91 91),Z7488,Z653⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2486,Z5593,Z2486,Z2486⟩,⟨Z3376,Z6452,Z3376,Z3376⟩⟩,⟨⟨Z808,(R Z4744 u76 76),Z7731,Z808⟩,⟨(R Z1814 u67 67),Z5297,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u20 Z2675 20),(R Z5694 u117 117),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3596,(R Z6907 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z6955,(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z7764 u28 28),Z864⟩,⟨(R u68 Z1860 68),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2729,Z5732,Z2729,Z2729⟩⟩,⟨⟨Z295,Z3823,(R Z7097 u28 28),Z295⟩,⟨Z1108,(R Z4883 u76 76),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R (R Z5419 u27 27) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z5828 u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4219 u107 107),Z7294,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1447,(R Z5015 u106 106),Z1447,Z1447⟩,⟨Z2339,(R (R (R Z5490 u27 27) u91 91) u117 117),Z2339,Z2339⟩,⟨Z3211,Z6232,Z3211,Z3211⟩⟩,⟨⟨(R Z704 u94 94),Z4491,Z7561,(R Z704 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5238 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z5625,Z2576,Z2576⟩,⟨Z3434,(R Z6560 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z6990,(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4808 u27 27) u76 76) u91 91),Z7822,(R Z915 u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5354 u90 90) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2789 62),(R (R Z5755 u106 106) u107 107),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R Z7136 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4937 u27 27) u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R (R Z5436 u27 27) u91 91),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5853 u117 117),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R (R Z4279 u90 90) u107 107),(R Z7360 u28 28),Z547⟩,⟨(R Z1498 u94 94),Z5037,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2407,Z5519,Z2407,Z2407⟩,⟨Z3258,Z6300,Z3258,Z3258⟩⟩,⟨⟨(R u71 Z742 71),(R Z4587 u106 106),Z7614,(R u71 Z742 71)⟩,⟨Z1729,Z5260,Z1729,Z1729⟩,⟨Z2623,(R Z5653 u106 106),Z2623,Z2623⟩,⟨Z3472,Z6648,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3735,Z7023,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1030,(R (R Z4840 u76 76) u107 107),Z1030,Z1030⟩,⟨(R Z1973 u104 104),(R (R Z5375 u90 90) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,(R Z5777 u106 106),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z362 71),Z3884,Z7175,(R u71 Z362 71)⟩,⟨Z1184,(R (R Z4958 u27 27) u91 91),Z1184,Z1184⟩,⟨Z2251,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2251,Z2251⟩,⟨(R (R Z3094 u28 28) u64 64),Z6031,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z631,(R (R (R Z4331 u27 27) u91 91) u106 106),(R Z7445 u28 28),Z631⟩,⟨Z1594,(R (R Z5199 u90 90) u107 107),Z1594,Z1594⟩,⟨(R Z2450 u107 107),Z5571,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3321,Z6400,Z3321,Z3321⟩⟩,⟨⟨Z782,(R Z4679 u117 117),(R Z7693 u28 28),Z782⟩,⟨(R Z1763 u106 106),(R Z5280 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,(R (R Z5676 u107 107) u117 117),Z2661,Z2661⟩,⟨Z3534,Z6892,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z262,Z3764,Z7064,Z262⟩,⟨Z1076,(R (R Z4863 u76 76) u106 106),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5396 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2936 57),(R Z5801 u107 107),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4059 u90 90),(R Z7248 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z4985,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6112,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z673 u30 30),Z4393,Z7510,(R Z673 u30 30)⟩,⟨Z1639,(R (R Z5216 u27 27) u91 91),Z1639,Z1639⟩,⟨(R Z2501 u104 104),Z5600,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3385,Z6472,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4749 u76 76),(R Z7737 u28 28),(R u1 Z814 1)⟩,⟨Z1818,(R Z5303 u117 117),Z1818,Z1818⟩,⟨(R u56 (R u20 Z2679 20) 56),Z5701,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3611,Z6923,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z6929,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R Z4773 u76 76),(R Z7744 u28 28),(R u1 Z830 1)⟩,⟨(R u40 Z1829 40),(R (R (R Z5314 u27 27) u90 90) u91 91),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z5713 u106 106) u117 117),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z270,Z3782,Z7075,Z270⟩,⟨Z1089,(R (R Z4869 u76 76) u107 107),Z1089,Z1089⟩,⟨(R Z2024 u104 104),(R Z5402 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2942 57),(R Z5810 u107 107),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z450,(R Z4083 u106 106),(R Z7256 u28 28),Z450⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4992 u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2306,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z2306,Z2306⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6132 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4413,(R Z7522 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1650,Z5222,Z1650,Z1650⟩,⟨(R Z2506 u104 104),Z5607,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3413,Z6500,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z6972 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z877 20),(R (R Z4794 u76 76) u90 90),Z7778,(R u20 Z877 20)⟩,⟨Z1879,(R Z5340 u90 90),Z1879,Z1879⟩,⟨Z2741,Z5738,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z303 7),Z3829,Z7117,(R u7 Z303 7)⟩,⟨(R Z1124 u94 94),(R (R Z4890 u76 76) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z5424 u27 27) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z5837,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z497,Z4231,Z7303,Z497⟩,⟨(R Z1469 u30 30),(R Z5021 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2347,(R (R Z5497 u27 27) u91 91),Z2347,Z2347⟩,⟨(R Z3233 u64 64),Z6247,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4531,(R Z7588 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5243 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z5631,Z2590,Z2590⟩,⟨Z3446,Z6580,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3715,(R Z6997 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z4822 u76 76) u117 117),Z7839,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1931,(R Z5362 u90 90),Z1931,Z1931⟩,⟨(R u126 Z2818 126),(R Z5761 u106 106),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z3873,Z7150,(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z4944 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,(R (R Z5442 u27 27) u91 91),Z2210,Z2210⟩,⟨(R u57 Z3021 57),(R Z5864 u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4299 u90 90) u117 117),Z7412,(R (R Z572 u4 4) u28 28)⟩,⟨Z1562,Z5045,Z1562,Z1562⟩,⟨Z2425,Z5534,Z2425,Z2425⟩,⟨(R u126 Z3291 126),Z6324,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4619 u107 107),Z7631,(R u71 Z751 71)⟩,⟨Z1738,Z5267,Z1738,Z1738⟩,⟨Z2635,Z5661,Z2635,Z2635⟩,⟨Z3505,Z6692,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3750,Z7036,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1046,(R Z4848 u76 76),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5381 u90 90) u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z5785 u106 106) u117 117),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z387,(R Z3983 u76 76),(R Z7205 u28 28),Z387⟩,⟨(R u56 Z1197 56),(R (R Z4964 u27 27) u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2256,(R (R Z5459 u27 27) u91 91),Z2256,Z2256⟩,⟨Z3115,Z6048,Z3115,Z3115⟩⟩,⟨⟨Z644,(R (R Z4340 u27 27) u91 91),(R Z7451 u28 28),Z644⟩,⟨Z1603,(R (R Z5204 u90 90) u117 117),Z1603,Z1603⟩,⟨(R u40 Z2459 40),(R Z5583 u117 117),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3328,(R Z6411 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z798,(R Z4734 u76 76),Z7710,Z798⟩,⟨Z1787,(R Z5288 u117 117),Z1787,Z1787⟩,⟨Z2666,Z5685,Z2666,Z2666⟩,⟨Z3569,Z6898,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z6936 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R Z4777 u76 76),(R Z7750 u28 28),(R u65 Z847 65)⟩,⟨Z1847,(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),Z1847,Z1847⟩,⟨Z2706,(R Z5719 u107 107),Z2706,Z2706⟩⟩,⟨⟨Z288,Z3789,Z7083,Z288⟩,⟨(R Z1098 u30 30),(R (R Z4874 u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z2041 40),(R (R Z5408 u90 90) u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2946 57),Z5817,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,(R Z4107 u117 117),Z7276,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5002 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z5482 u27 27) u91 91),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3200 126),Z6172,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z687,(R Z4435 u107 107),(R Z7528 u28 28),Z687⟩,⟨(R Z1655 u94 94),Z5229,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R Z5612 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3422,Z6524,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z6978,(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z4801 u27 27) u76 76) u91 91),Z7791,Z882⟩,⟨Z1894,(R Z5345 u90 90),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2774 56) 62),Z5745,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R Z7128 u28 28),(R u7 Z314 7)⟩,⟨Z1129,Z4924,Z1129,Z1129⟩,⟨Z2151,(R (R Z5429 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z5842,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4255 u27 27) u90 90) u91 91),Z7334,(R Z518 u27 27)⟩,⟨Z1484,(R Z5027 u107 107),Z1484,Z1484⟩,⟨(R u126 Z2388 126),(R (R Z5502 u27 27) u91 91),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3243,Z6260,Z3243,Z3243⟩⟩,⟨⟨(R u7 Z722 7),Z4551,(R Z7593 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5249 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,Z5636,Z2608,Z2608⟩,⟨Z3454,Z6598,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7003,(R u65 Z68 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z4830 u76 76),Z7851,(R (R Z969 u67 67) u91 91)⟩,⟨Z1956,(R Z5366 u90 90),Z1956,Z1956⟩,⟨(R u56 Z2827 56),(R Z5766 u106 106),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z336 7),Z3877,Z7159,(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z4951 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R (R Z5446 u27 27) u91 91),Z2244,Z2244⟩,⟨(R u121 Z3045 121),Z5890,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z620,(R (R Z4316 u27 27) u91 91),(R Z7434 u28 28),Z620⟩,⟨Z1577,(R Z5053 u117 117),Z1577,Z1577⟩,⟨Z2431,(R Z5549 u106 106),Z2431,Z2431⟩,⟨(R u126 Z3303 126),Z6356,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z770,Z4643,Z7639,Z770⟩,⟨Z1750,(R Z5271 u106 106),Z1750,Z1750⟩,⟨Z2647,(R Z5666 u106 106),Z2647,Z2647⟩,⟨Z3519,Z6885,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7046,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z4853 u76 76),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z5791 u107 107),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4007 u76 76),Z7220,(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z4971,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2260,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z2260,Z2260⟩,⟨Z3120,(R Z6062 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z650,(R (R (R Z4353 u27 27) u91 91) u117 117),Z7475,Z650⟩,⟨Z1614,(R (R Z5209 u27 27) u91 91),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),Z5590,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3372,Z6428,Z3372,Z3372⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4741 u76 76) u106 106),Z7727,(R Z805 u76 76)⟩,⟨Z1792,Z5293,Z1792,Z1792⟩,⟨(R u56 Z2671 56),(R Z5689 u117 117),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3593,Z6903,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z6942,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R Z7755 u28 28),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R (R (R Z5322 u27 27) u90 90) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5728 u117 117),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z292,Z3806,Z7091,Z292⟩,⟨(R Z1102 u30 30),(R (R Z4879 u76 76) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5414 u90 90) u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u121 Z2950 121),Z5822,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z464,(R Z4191 u90 90),Z7288,Z464⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5012 u106 106) u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2332,(R (R Z5487 u27 27) u91 91),Z2332,Z2332⟩,⟨(R u126 Z3205 126),Z6200,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4463,Z7544,(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z5235,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z5617 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3428,(R Z6542 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z6982 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4805 u27 27) u76 76) u91 91),Z7801,(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R Z5351 u90 90),Z1919,Z1919⟩,⟨(R u62 (R u56 Z2783 56) 62),Z5752,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3859,(R Z7133 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z4931,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),(R (R (R Z5433 u27 27) u91 91) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5848 u117 117),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z4271 u90 90),Z7342,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1495 u94 94),Z5034,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2402,(R Z5512 u107 107),Z2402,Z2402⟩,⟨Z3254,Z6288,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4575 u106 106) u117 117),Z7598,(R u71 Z736 71)⟩,⟨Z1723,Z5257,Z1723,Z1723⟩,⟨Z2613,(R Z5648 u117 117),Z2613,Z2613⟩,⟨Z3469,Z6632,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3729,Z7016,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z983 20),(R Z4837 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1969,(R Z5372 u90 90),Z1969,Z1969⟩,⟨Z2836,(R Z5772 u106 106),Z2836,Z2836⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3881,Z7169,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1175 71),(R (R Z4955 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R (R (R Z5450 u27 27) u91 91) u117 117),Z2248,Z2248⟩,⟨Z3071,Z5918,Z3071,Z3071⟩⟩,⟨⟨Z626,(R (R Z4325 u27 27) u91 91),Z7442,Z626⟩,⟨Z1583,(R Z5196 u90 90),Z1583,Z1583⟩,⟨Z2443,(R Z5562 u117 117),Z2443,Z2443⟩,⟨Z3318,Z6380,Z3318,Z3318⟩⟩,⟨⟨Z777,Z4665,(R Z7689 u28 28),Z777⟩,⟨(R Z1759 u106 106),(R Z5277 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2656,(R Z5673 u107 107),Z2656,Z2656⟩,⟨Z3528,Z6889,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R Z7058 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4860 u76 76) u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5391 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z5797 u107 107),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4023 u76 76),Z7240,(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4981 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2267,(R (R (R Z5468 u27 27) u91 91) u106 106),Z2267,Z2267⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6092,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z654,Z4371,(R Z7491 u28 28),Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5213 u27 27) u91 91) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z5594 u117 117),Z2487,Z2487⟩,⟨Z3380,Z6460,Z3380,Z3380⟩⟩,⟨⟨(R Z809 u76 76),(R Z4745 u76 76),Z7732,(R Z809 u76 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5298,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u20 Z2676 20),Z5696,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3606,Z6911,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z6957,(R u65 Z20 65)⟩,⟨(R u20 Z866 20),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7765 u28 28),(R u20 Z866 20)⟩,⟨(R u68 Z1864 68),(R Z5328 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2731,Z5733,Z2731,Z2731⟩⟩,⟨⟨Z296,Z3824,Z7099,Z296⟩,⟨Z1112,(R Z4884 u76 76),Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R (R Z5420 u27 27) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z5830,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4221,Z7295,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1458,(R Z5016 u106 106),Z1458,Z1458⟩,⟨Z2342,(R (R Z5492 u27 27) u91 91),Z2342,Z2342⟩,⟨Z3229,Z6236,Z3229,Z3229⟩⟩,⟨⟨Z705,(R Z4499 u117 117),Z7563,Z705⟩,⟨(R u65 Z1689 65),Z5239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z5626,Z2581,Z2581⟩,⟨Z3439,(R Z6562 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z6992 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),Z7828,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5355 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2790 62),(R (R Z5756 u106 106) u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),Z3863,Z7141,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z4940 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R (R Z5437 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5855,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z550,(R Z4283 u90 90),Z7398,Z550⟩,⟨Z1499,(R Z5038 u117 117),Z1499,Z1499⟩,⟨Z2413,Z5520,Z2413,Z2413⟩,⟨Z3259,Z6304,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z745 71),(R Z4595 u107 107),Z7615,(R u71 Z745 71)⟩,⟨Z1730,Z5261,Z1730,Z1730⟩,⟨Z2629,Z5656,Z2629,Z2629⟩,⟨Z3475,Z6652,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3737,Z7024,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1032,(R Z4842 u76 76),Z1032,Z1032⟩,⟨(R Z1974 u104 104),(R (R Z5376 u90 90) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2869,(R Z5778 u106 106),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z363 71),Z3885,Z7189,(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z4959 u27 27) u91 91),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2252,(R (R (R Z5455 u27 27) u91 91) u107 107),Z2252,Z2252⟩,⟨(R (R Z3097 u28 28) u64 64),Z6032,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z632,(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7446 u28 28),Z632⟩,⟨Z1595,(R Z5200 u90 90),Z1595,Z1595⟩,⟨Z2451,Z5575,Z2451,Z2451⟩,⟨Z3322,Z6404,Z3322,Z3322⟩⟩,⟨⟨Z783,Z4691,(R Z7694 u28 28),Z783⟩,⟨(R Z1764 u106 106),(R (R Z5281 u107 107) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,(R Z5678 u107 107),Z2662,Z2662⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z265,Z3775,Z7066,Z265⟩,⟨Z1077,(R (R (R Z4864 u76 76) u106 106) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5397 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),(R Z5802 u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4060 u90 90),(R Z7250 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z4986,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z5473 u27 27) u91 91) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6116,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4399,(R Z7512 u28 28),(R Z674 u46 46)⟩,⟨Z1640,(R (R Z5217 u27 27) u91 91),Z1640,Z1640⟩,⟨(R Z2502 u104 104),Z5601,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3386,Z6484,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R Z4750 u76 76),(R Z7738 u28 28),(R u1 Z817 1)⟩,⟨(R u40 Z1819 40),(R Z5308 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2680,(R Z5704 u117 117),Z2680,Z2680⟩,⟨Z3613,Z6924,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z6931,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4774 u76 76) u106 106),(R Z7745 u28 28),(R u65 Z840 65)⟩,⟨(R u40 Z1830 40),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2694,(R Z5715 u106 106),Z2694,Z2694⟩⟩,⟨⟨Z271,Z3783,Z7076,Z271⟩,⟨Z1092,(R (R Z4870 u76 76) u107 107),Z1092,Z1092⟩,⟨(R u40 Z2031 40),(R (R Z5404 u90 90) u117 117),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u57 Z2943 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z452,(R Z4084 u106 106),Z7258,Z452⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4993 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R (R (R Z5479 u27 27) u91 91) u107 107),Z2310,Z2310⟩,⟨(R u126 Z3195 126),Z6136,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z679,Z4419,(R Z7523 u28 28),Z679⟩,⟨Z1652,Z5223,Z1652,Z1652⟩,⟨Z2507,(R (R Z5608 u106 106) u107 107),Z2507,Z2507⟩,⟨Z3415,Z6508,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z6973,(R u65 Z29 65)⟩,⟨(R u20 Z878 20),(R (R Z4797 u76 76) u90 90),Z7779,(R u20 Z878 20)⟩,⟨Z1885,(R Z5341 u90 90),Z1885,Z1885⟩,⟨Z2743,(R Z5739 u117 117),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R Z7118 u28 28),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R (R Z4899 u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z5425 u27 27) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),Z5838,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z500,(R Z4239 u117 117),Z7320,Z500⟩,⟨(R Z1470 u30 30),(R Z5022 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z5498 u27 27) u91 91),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3234 u64 64),Z6248,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4539 u117 117),(R Z7589 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z5632,Z2596,Z2596⟩,⟨Z3447,Z6588,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,(R Z6998 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4826 u76 76),Z7840,(R (R Z966 u67 67) u84 84)⟩,⟨(R u40 Z1936 40),(R (R Z5363 u90 90) u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5762 u106 106),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3874,Z7154,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z4946 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,(R (R Z5443 u27 27) u91 91),Z2212,Z2212⟩,⟨(R u57 Z3029 57),Z5868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R Z4307 u90 90),(R Z7413 u28 28),Z599⟩,⟨Z1563,Z5046,Z1563,Z1563⟩,⟨Z2426,Z5540,Z2426,Z2426⟩,⟨(R u126 Z3293 126),Z6328,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z754,Z4623,Z7632,Z754⟩,⟨Z1739,(R (R Z5268 u106 106) u107 107),Z1739,Z1739⟩,⟨Z2644,(R (R Z5663 u106 106) u107 107),Z2644,Z2644⟩,⟨Z3509,Z6708,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z194,Z3752,Z7039,Z194⟩,⟨Z1047,(R (R Z4849 u76 76) u106 106),Z1047,Z1047⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5382 u90 90) u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2876 u120 120),(R Z5788 u106 106),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3988 u76 76) u90 90),Z7211,(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4965 u27 27) u91 91),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2257,(R (R (R Z5460 u27 27) u91 91) u117 117),Z2257,Z2257⟩,⟨Z3117,Z6052,Z3117,Z3117⟩⟩,⟨⟨Z646,(R (R Z4343 u27 27) u91 91),Z7457,Z646⟩,⟨(R Z1604 u91 91),(R Z5206 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2461,Z5586,Z2461,Z2461⟩,⟨Z3335,(R Z6412 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z799,(R (R (R Z4736 u27 27) u76 76) u91 91),Z7714,Z799⟩,⟨Z1788,Z5290,Z1788,Z1788⟩,⟨(R u56 Z2667 56),Z5686,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3570,Z6899,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z6938,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4778 u76 76),(R Z7751 u28 28),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5720 u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,Z3801,Z7084,Z289⟩,⟨Z1099,(R (R Z4875 u76 76) u107 107),Z1099,Z1099⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5410 u90 90),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u57 Z2947 57),Z5818,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,Z4113,Z7277,Z460⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5004,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2319 u46 46),(R (R Z5483 u27 27) u91 91),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3201 126),Z6180,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z689,Z4443,(R Z7529 u28 28),Z689⟩,⟨(R Z1656 u94 94),(R Z5231 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z5613 u106 106) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3424,Z6532,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z6979,(R u65 Z33 65)⟩,⟨Z883,(R (R (R Z4802 u27 27) u76 76) u91 91),Z7792,Z883⟩,⟨Z1898,(R Z5347 u90 90),Z1898,Z1898⟩,⟨(R u62 Z2777 62),Z5746,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3840,(R Z7129 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z4926,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),(R (R Z5430 u27 27) u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2963 121),(R Z5843 u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4256 u27 27) u90 90) u91 91),Z7336,(R Z519 u27 27)⟩,⟨Z1485,Z5029,Z1485,Z1485⟩,⟨(R u126 Z2390 126),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3244,Z6268,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4555 u106 106) u107 107),(R Z7594 u28 28),(R u7 Z723 7)⟩,⟨Z1706,Z5250,Z1706,Z1706⟩,⟨Z2610,Z5637,Z2610,Z2610⟩,⟨Z3455,Z6600,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,Z7009,(R u65 Z69 65)⟩,⟨(R u20 Z971 20),(R Z4832 u76 76),Z7852,(R u20 Z971 20)⟩,⟨Z1957,(R Z5368 u90 90),Z1957,Z1957⟩,⟨(R u56 Z2830 56),(R Z5767 u106 106),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z337 7),Z3878,Z7161,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z4952 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R (R Z5447 u27 27) u91 91),Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z5898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R (R Z4319 u27 27) u91 91),Z7436,Z621⟩,⟨(R Z1579 u27 27),Z5056,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2435,(R Z5552 u107 107),Z2435,Z2435⟩,⟨(R u126 Z3306 126),(R Z6362 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z771,Z4647,Z7641,Z771⟩,⟨Z1751,(R (R Z5273 u106 106) u117 117),Z1751,Z1751⟩,⟨Z2648,(R (R Z5668 u106 106) u117 117),Z2648,Z2648⟩,⟨Z3521,Z6886,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7049,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R (R Z4855 u76 76) u117 117),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2885 56),(R (R Z5792 u107 107) u117 117),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4011 u76 76) u106 106),Z7223,(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4975 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2261,(R (R (R Z5465 u27 27) u91 91) u106 106),Z2261,Z2261⟩,⟨Z3121,Z6068,Z3121,Z3121⟩⟩,⟨⟨Z651,(R (R (R Z4355 u27 27) u91 91) u117 117),Z7476,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5210 u27 27) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z5591,Z2481,Z2481⟩,⟨Z3373,Z6440,Z3373,Z3373⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4742 u76 76) u107 107),Z7728,(R Z806 u76 76)⟩,⟨Z1797,(R Z5294 u117 117),Z1797,Z1797⟩,⟨(R u56 Z2672 56),Z5691,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3594,Z6905,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z6949 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4787 u76 76) u90 90),(R Z7758 u28 28),(R u65 Z856 65)⟩,⟨Z1858,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z1858,Z1858⟩,⟨(R (R Z2718 u84 84) u120 120),Z5730,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z293,Z3808,Z7092,Z293⟩,⟨Z1103,(R Z4881 u76 76),Z1103,Z1103⟩,⟨(R u40 Z2052 40),(R Z5417 u90 90),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2951 121),(R Z5824 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4195 u27 27) u91 91),Z7289,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5013 u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2334,(R (R Z5488 u27 27) u91 91),Z2334,Z2334⟩,⟨(R u126 Z3207 126),Z6212,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4467,Z7548,(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5236,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),(R Z5623 u107 107),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3430,(R Z6548 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,Z6986,(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4806 u27 27) u76 76) u91 91),Z7813,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5352 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z5753 u106 106) u107 107),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R Z7134 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z4933 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),(R (R (R Z5434 u27 27) u91 91) u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5849 u117 117),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z4275 u90 90) u106 106),(R Z7354 u28 28),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1496 u94 94),Z5035,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2404,Z5513,Z2404,Z2404⟩,⟨Z3256,Z6292,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z739 71),(R Z4581 u106 106),Z7603,(R u71 Z739 71)⟩,⟨Z1724,(R Z5258 u106 106),Z1724,Z1724⟩,⟨Z2619,(R Z5649 u117 117),Z2619,Z2619⟩,⟨Z3470,Z6644,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3732,Z7019,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4838 u76 76),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z1971 u104 104),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2838,(R Z5773 u106 106),Z2838,Z2838⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3882,Z7170,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1177,(R (R (R Z4956 u27 27) u91 91) u106 106),Z1177,Z1177⟩,⟨Z2249,(R (R Z5452 u27 27) u91 91),Z2249,Z2249⟩,⟨(R Z3092 u64 64),Z5930,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z628,(R (R Z4327 u27 27) u91 91),Z7443,Z628⟩,⟨Z1588,(R Z5197 u90 90),Z1588,Z1588⟩,⟨(R Z2448 u107 107),Z5565,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩,⟨⟨Z779,Z4667,(R Z7690 u28 28),Z779⟩,⟨(R Z1760 u106 106),(R Z5278 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R Z5674 u107 107),Z2658,Z2658⟩,⟨Z3530,Z6890,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,Z7060,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z4861 u76 76) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4035 u76 76) u117 117),Z7241,(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4982 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2268,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z2268,Z2268⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6100,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z657,Z4379,(R Z7502 u28 28),Z657⟩,⟨Z1637,(R (R Z5214 u27 27) u91 91),Z1637,Z1637⟩,⟨Z2490,Z5597,Z2490,Z2490⟩,⟨Z3382,Z6464,Z3382,Z3382⟩⟩,⟨⟨(R Z810 u76 76),(R Z4746 u76 76),(R Z7733 u28 28),(R Z810 u76 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5299 u117 117),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u56 Z2677 56),(R Z5698 u117 117),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3609,Z6920,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z6961 u28 28),(R u65 Z21 65)⟩,⟨Z869,(R (R Z4791 u76 76) u90 90),(R Z7766 u28 28),Z869⟩,⟨(R Z1865 u104 104),(R Z5333 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2735,(R Z5734 u117 117),Z2735,Z2735⟩⟩,⟨⟨Z297,Z3826,Z7103,Z297⟩,⟨Z1114,(R Z4887 u76 76),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z5831,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4223,(R Z7297 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1459,(R (R Z5017 u106 106) u117 117),Z1459,Z1459⟩,⟨Z2344,(R (R Z5493 u27 27) u91 91),Z2344,Z2344⟩,⟨Z3230,Z6240,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z707 7),Z4523,Z7566,(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z5627,Z2582,Z2582⟩,⟨Z3441,(R Z6568 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z6993 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z921 20),(R (R (R Z4811 u27 27) u76 76) u91 91),Z7829,(R u20 Z921 20)⟩,⟨Z1924,(R Z5356 u90 90),Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),Z3864,Z7145,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z4941 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,(R (R Z5438 u27 27) u91 91),Z2200,Z2200⟩,⟨Z3018,Z5856,Z3018,Z3018⟩⟩,⟨⟨Z553,(R Z4287 u90 90),Z7400,Z553⟩,⟨Z1553,Z5040,Z1553,Z1553⟩,⟨Z2418,Z5521,Z2418,Z2418⟩,⟨Z3260,Z6308,Z3260,Z3260⟩⟩,⟨⟨(R u71 Z746 71),(R Z4596 u107 107),Z7627,(R u71 Z746 71)⟩,⟨Z1734,Z5262,Z1734,Z1734⟩,⟨Z2630,Z5657,Z2630,Z2630⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3738,Z7025,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1038,(R Z4843 u76 76),Z1038,Z1038⟩,⟨Z1975,(R (R Z5377 u90 90) u106 106),Z1975,Z1975⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R Z5779 u106 106) u117 117),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3886,(R Z7192 u28 28),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u56 Z1191 56),(R (R Z4960 u27 27) u91 91),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2253,(R (R Z5456 u27 27) u91 91),Z2253,Z2253⟩,⟨Z3102,Z6039,Z3102,Z3102⟩⟩,⟨⟨Z635,(R (R (R Z4335 u27 27) u91 91) u107 107),(R Z7447 u28 28),Z635⟩,⟨(R Z1600 u91 91),(R Z5201 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2452 u107 107),(R Z5577 u117 117),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3323,Z6408,Z3323,Z3323⟩⟩,⟨⟨Z787,(R Z4715 u117 117),(R Z7695 u28 28),Z787⟩,⟨Z1765,(R Z5283 u107 107),Z1765,Z1765⟩,⟨Z2663,(R Z5679 u107 107),Z2663,Z2663⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z267,Z3776,Z7068,Z267⟩,⟨Z1079,(R (R Z4866 u76 76) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5398 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R (R Z4063 u27 27) u91 91),(R Z7253 u28 28),Z436⟩,⟨(R u57 Z1245 57),(R Z4987 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z5474 u27 27) u91 91) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6124,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4405 u117 117),Z7514,(R (R Z675 u30 30) u46 46)⟩,⟨Z1641,(R (R (R Z5218 u27 27) u91 91) u117 117),Z1641,Z1641⟩,⟨Z2503,Z5602,Z2503,Z2503⟩,⟨Z3388,Z6492,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4768 u76 76) u90 90),(R Z7740 u28 28),(R u1 Z819 1)⟩,⟨Z1820,(R Z5309 u117 117),Z1820,Z1820⟩,⟨(R u20 Z2681 20),(R Z5709 u106 106),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3614,Z6925,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z6934,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4775 u76 76) u107 107),(R Z7746 u28 28),(R u65 Z843 65)⟩,⟨(R u40 Z1835 40),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2695,(R Z5717 u107 107),Z2695,Z2695⟩⟩,⟨⟨Z272,Z3786,Z7078,Z272⟩,⟨Z1095,(R (R Z4871 u76 76) u107 107),Z1095,Z1095⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5406 u90 90),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u57 Z2944 57),(R (R Z5813 u107 107) u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z453,Z4095,Z7261,Z453⟩,⟨(R (R Z1311 u28 28) u30 30),Z4996,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,(R (R (R Z5480 u27 27) u91 91) u107 107),Z2313,Z2313⟩,⟨(R u126 Z3197 126),Z6160,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z680,Z4425,(R Z7524 u28 28),Z680⟩,⟨(R Z1653 u94 94),Z5224,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2509 57),(R Z5609 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3417,Z6512,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z6975,(R u65 Z30 65)⟩,⟨(R u20 Z879 20),(R (R Z4798 u76 76) u90 90),Z7780,(R u20 Z879 20)⟩,⟨Z1888,(R (R Z5342 u90 90) u106 106),Z1888,Z1888⟩,⟨Z2744,Z5741,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z306 7),Z3833,Z7124,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z4921 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5426 u27 27) u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2960 121),(R Z5839 u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4245,(R Z7322 u28 28),(R Z514 u27 27)⟩,⟨(R Z1471 u30 30),(R Z5023 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2382 126),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3235 u64 64),Z6252,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4545,(R Z7590 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5246,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2602,Z5633,Z2602,Z2602⟩,⟨Z3449,Z6592,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R Z6999 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z4827 u76 76),Z7842,(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u40 Z1937 40),(R (R Z5364 u90 90) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2825,(R Z5763 u106 106),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3875,Z7155,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1165 71),(R Z4947 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R (R Z5444 u27 27) u91 91) u106 106),Z2242,Z2242⟩,⟨(R u57 Z3030 57),(R Z5871 u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z609,(R Z4311 u90 90),Z7419,Z609⟩,⟨Z1568,(R Z5047 u117 117),Z1568,Z1568⟩,⟨Z2429,(R Z5543 u106 106),Z2429,Z2429⟩,⟨(R u126 Z3294 126),Z6340,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z758,Z4627,(R Z7633 u28 28),Z758⟩,⟨Z1741,(R Z5269 u106 106),Z1741,Z1741⟩,⟨Z2645,(R Z5664 u106 106),Z2645,Z2645⟩,⟨Z3512,Z6712,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7042,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4851 u76 76),Z1049,Z1049⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5383 u90 90) u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2877 u117 117),(R Z5789 u107 107),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3992 u27 27) u76 76) u91 91),Z7214,(R u1 Z392 1)⟩,⟨Z1210,Z4966,Z1210,Z1210⟩,⟨Z2258,(R (R Z5462 u27 27) u91 91),Z2258,Z2258⟩,⟨Z3118,Z6056,Z3118,Z3118⟩⟩,⟨⟨Z647,(R (R Z4344 u27 27) u91 91),Z7458,Z647⟩,⟨(R Z1605 u91 91),(R Z5207 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u40 Z2463 40),Z5587,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3337,Z6416,Z3337,Z3337⟩⟩,⟨⟨Z800,(R Z4739 u76 76),Z7716,Z800⟩,⟨Z1790,Z5291,Z1790,Z1790⟩,⟨Z2668,Z5687,Z2668,Z2668⟩,⟨Z3589,Z6900,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,Z6939,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4779 u76 76),(R Z7752 u28 28),(R u65 Z851 65)⟩,⟨Z1852,(R (R (R Z5320 u27 27) u90 90) u91 91),Z1852,Z1852⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5723 u107 107),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z3803,(R Z7085 u28 28),Z290⟩,⟨(R Z1100 u30 30),(R Z4876 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5411 u90 90),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z2948 57),(R Z5819 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z461,Z4115,Z7279,Z461⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5008 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2320 u46 46),(R (R (R Z5484 u27 27) u91 91) u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3202 126),Z6188,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,Z4447,(R Z7530 u28 28),Z693⟩,⟨(R Z1658 u94 94),Z5233,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2541 121),(R Z5615 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3425,(R Z6536 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3689,Z6980,(R (R u65 Z34 65) u67 67)⟩,⟨Z897,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),Z7796,Z897⟩,⟨Z1899,(R (R Z5348 u90 90) u117 117),Z1899,Z1899⟩,⟨(R u62 Z2780 62),(R Z5748 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3854,(R Z7130 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z4927 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),(R (R Z5431 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2964 121),Z5845,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z4263 u90 90),Z7337,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1487,Z5030,Z1487,Z1487⟩,⟨(R u126 Z2394 126),(R (R (R Z5505 u27 27) u91 91) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3246,Z6272,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z725 7),(R Z4564 u106 106),(R Z7595 u28 28),(R u7 Z725 7)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨Z2611,Z5645,Z2611,Z2611⟩,⟨Z3456,Z6608,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7010,(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R Z4833 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1959,(R (R Z5369 u90 90) u117 117),Z1959,Z1959⟩,⟨(R u56 Z2832 56),(R Z5768 u106 106),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3879,Z7167,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1172 71),(R (R Z4953 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,(R (R Z5448 u27 27) u91 91),Z2246,Z2246⟩,⟨(R u121 Z3055 121),Z5906,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z623,(R (R Z4321 u27 27) u91 91),Z7437,Z623⟩,⟨Z1581,(R (R (R Z5193 u27 27) u90 90) u91 91),Z1581,Z1581⟩,⟨Z2437,(R Z5557 u107 107),Z2437,Z2437⟩,⟨(R Z3315 u120 120),Z6368,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z772,Z4651,(R Z7650 u28 28),Z772⟩,⟨Z1754,(R Z5275 u106 106),Z1754,Z1754⟩,⟨Z2649,(R Z5670 u106 106),Z2649,Z2649⟩,⟨Z3524,Z6887,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,Z7050,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z4858 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z5794 u107 107),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4012 u76 76) u106 106),Z7227,(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4977,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2262,(R (R (R Z5466 u27 27) u91 91) u106 106),Z2262,Z2262⟩,⟨Z3123,Z6076,Z3123,Z3123⟩⟩,⟨⟨Z652,(R (R (R Z4356 u27 27) u91 91) u117 117),Z7483,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5211 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2484,Z5592,Z2484,Z2484⟩,⟨Z3375,Z6448,Z3375,Z3375⟩⟩,⟨⟨(R Z807 u76 76),(R Z4743 u76 76),Z7729,(R Z807 u76 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5296,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z5693,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3595,Z6906,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z6953,(R u1 Z17 1)⟩,⟨Z859,(R (R Z4788 u76 76) u90 90),(R Z7763 u28 28),Z859⟩,⟨(R u68 Z1859 68),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2722,Z5731,Z2722,Z2722⟩⟩,⟨⟨Z294,Z3809,Z7093,Z294⟩,⟨Z1105,(R Z4882 u76 76),Z1105,Z1105⟩,⟨Z2083,(R (R Z5418 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z5827,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4211,Z7292,(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5014 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R (R Z5489 u27 27) u91 91),Z2336,Z2336⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6224,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4475 u106 106),Z7550,(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5237 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5624 u107 107),Z2560,Z2560⟩,⟨Z3433,(R Z6554 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z6988,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4807 u27 27) u76 76) u91 91),Z7817,(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R Z5353 u90 90) u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z5754 u106 106) u107 107),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R Z7135 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z4935,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R (R Z5435 u27 27) u91 91),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5852,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z4276 u90 90) u106 106),(R Z7358 u28 28),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1497 u94 94),Z5036,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2405,(R Z5517 u117 117),Z2405,Z2405⟩,⟨Z3257,Z6296,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z740 71),(R Z4583 u106 106),Z7604,(R u71 Z740 71)⟩,⟨Z1726,(R Z5259 u107 107),Z1726,Z1726⟩,⟨Z2620,Z5652,Z2620,Z2620⟩,⟨Z3471,Z6646,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,Z7020,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4839 u76 76) u106 106),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R (R Z5374 u90 90) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2851,(R (R Z5775 u106 106) u117 117),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3883,Z7172,(R u71 (R u68 Z361 68) 71)⟩,⟨Z1182,(R (R (R Z4957 u27 27) u91 91) u107 107),Z1182,Z1182⟩,⟨Z2250,(R (R Z5453 u27 27) u91 91),Z2250,Z2250⟩,⟨(R (R Z3093 u28 28) u64 64),Z6030,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4328 u27 27) u91 91),(R Z7444 u28 28),Z629⟩,⟨Z1589,(R (R Z5198 u90 90) u106 106),Z1589,Z1589⟩,⟨(R Z2449 u107 107),Z5570,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3320,Z6394,Z3320,Z3320⟩⟩,⟨⟨Z780,Z4671,(R Z7691 u28 28),Z780⟩,⟨(R Z1762 u106 106),(R Z5279 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R Z5675 u107 107),Z2660,Z2660⟩,⟨Z3531,(R Z6891 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z247,Z3763,Z7061,Z247⟩,⟨(R Z1075 u117 117),(R (R Z4862 u76 76) u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5395 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2935 57),(R Z5800 u107 107),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4043 u76 76),Z7244,(R u65 Z428 65)⟩,⟨Z1235,Z4983,Z1235,Z1235⟩,⟨Z2285,(R (R (R Z5471 u27 27) u91 91) u106 106),Z2285,Z2285⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6108,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z663,(R Z4387 u107 107),Z7508,Z663⟩,⟨Z1638,(R (R Z5215 u27 27) u91 91),Z1638,Z1638⟩,⟨Z2493,(R Z5599 u107 107),Z2493,Z2493⟩,⟨Z3384,Z6468,Z3384,Z3384⟩⟩,⟨⟨Z811,(R (R Z4747 u76 76) u117 117),(R Z7734 u28 28),Z811⟩,⟨(R (R Z1817 u67 67) u107 107),Z5301,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 Z2678 56),Z5700,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3610,(R Z6922 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z6965,(R u65 Z22 65)⟩,⟨Z873,(R (R Z4792 u76 76) u90 90),(R Z7767 u28 28),Z873⟩,⟨Z1871,(R (R Z5336 u90 90) u117 117),Z1871,Z1871⟩,⟨Z2738,Z5736,Z2738,Z2738⟩⟩,⟨⟨Z298,Z3827,Z7107,Z298⟩,⟨Z1118,(R Z4888 u76 76),Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2956 121),(R Z5833 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4224,Z7299,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1461,(R Z5019 u106 106),Z1461,Z1461⟩,⟨Z2345,(R (R Z5494 u27 27) u91 91),Z2345,Z2345⟩,⟨Z3231,Z6244,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),Z4524,(R Z7568 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5241,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z5628 u117 117),Z2585,Z2585⟩,⟨Z3443,Z6572,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3712,(R Z6994 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 Z924 20),(R (R (R Z4812 u27 27) u76 76) u91 91),Z7830,(R u20 Z924 20)⟩,⟨(R u40 Z1925 40),(R Z5357 u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z2815 126),(R (R Z5759 u106 106) u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3866,Z7146,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2206,(R (R (R Z5439 u27 27) u91 91) u117 117),Z2206,Z2206⟩,⟨(R u57 Z3019 57),(R Z5858 u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z559,(R Z4288 u90 90),(R Z7401 u28 28),Z559⟩,⟨Z1555,Z5041,Z1555,Z1555⟩,⟨Z2422,Z5526,Z2422,Z2422⟩,⟨Z3261,(R Z6312 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4607 u107 107) u117 117),Z7629,(R u71 Z748 71)⟩,⟨Z1735,(R Z5264 u117 117),Z1735,Z1735⟩,⟨Z2632,Z5658,Z2632,Z2632⟩,⟨Z3501,Z6668,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3739,Z7026,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1041,(R (R Z4845 u76 76) u117 117),Z1041,Z1041⟩,⟨(R Z1976 u104 104),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z5782 u106 106),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z3975 u76 76),Z7203,(R u71 (R u68 Z366 68) 71)⟩,⟨(R u20 Z1193 20),(R (R Z4961 u27 27) u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2254,(R (R Z5457 u27 27) u91 91),Z2254,Z2254⟩,⟨Z3106,Z6040,Z3106,Z3106⟩⟩,⟨⟨Z637,(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7449 u28 28),Z637⟩,⟨(R Z1601 u91 91),(R Z5202 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2453 u107 107),Z5580,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3325,(R Z6409 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z788,(R Z4719 u117 117),(R Z7696 u28 28),Z788⟩,⟨Z1773,(R Z5284 u107 107),Z1773,Z1773⟩,⟨Z2664,Z5681,Z2664,Z2664⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z268,Z3778,(R Z7072 u28 28),Z268⟩,⟨Z1082,(R (R Z4867 u76 76) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5399 u90 90) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),(R Z5806 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4071,(R Z7254 u28 28),Z440⟩,⟨(R u121 Z1279 121),Z4989,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z5475 u27 27) u91 91) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6130 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4407 u117 117),Z7518,(R (R Z676 u30 30) u46 46)⟩,⟨Z1642,(R (R Z5220 u27 27) u91 91),Z1642,Z1642⟩,⟨(R Z2504 u104 104),(R Z5604 u117 117),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3390,(R Z6494 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4769 u27 27) u76 76) u91 91),(R Z7741 u28 28),(R u1 Z823 1)⟩,⟨(R u40 Z1823 40),Z5312,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 Z2683 56),(R Z5710 u106 106),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39332 ok39332)
