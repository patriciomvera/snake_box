import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s27567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 128658296356966) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 16442245152) (lf 130305886871693) (lf 130305886871693)) (node (lf 860209) (lf 118759604551712) (lf 860209) (lf 860209))) (node (node (lf 900799099506311300) (lf 119852807553035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 1116987273641361452) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005335) (lf 6124994647185017716744) (lf 14967005335) (lf 14967005335)) (node (lf 2007229) (lf 8781695110963702595632) (lf 2007229) (lf 2007229))) (node (node (lf 96766755176584) (lf 109957874253835) (lf 96766755176584) (lf 96766755176584)) (node (lf 1548461) (lf 1053965465221333044) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 6051198665889813790732) (lf 15101321375) (lf 15101321375)) (lf 3178785)) (node (node (lf 990895282651824268) (lf 14630469672) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111747289221) (lf 981896875664425036) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 747678906701889556) (lf 7047258185) (lf 7047258185)) (lf 3457357))) (node (node (node (lf 1335429) (lf 10470088732) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1116978477548732444) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 7010555471708161441828) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703204) (lf 918828888695078956) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272277) (lf 972852292208558088) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 882809985267433534) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122323) (lf 1117004865827602443) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 954863183272247350) (lf 1581121) (lf 1581121)) (node (lf 140752589652184) (lf 828747003226963980) (lf 140752589652184) (lf 140752589652184)) (lf 3195179)) (node (node (lf 14966579351) (lf 128654404042796) (lf 14966579351) (lf 14966579351)) (node (lf 5973286983) (lf 1117009263874310228) (lf 5973286983) (lf 5973286983)) (node (lf 61030076801099) (lf 8560262109091584475156) (lf 61030076801099) (lf 61030076801099)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877965025444) (lf 119852807651368) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6107603027) (lf 134704671424600) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 101166210170918) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 6711312395) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 1116987273641754668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 7453232278088559411208) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178765)) (node (node (lf 1252030385236402182) (lf 1053965465221333003) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1153027620231151792) (lf 9150485886046581620800) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304280612) (lf 828759097855049740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717)) (node (node (lf 1017911383462019235) (lf 123157516910646) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 128107668906121) (lf 1103463281693196296) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 101165404782618) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 774704900767711243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 981901273039798312) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 630578719320277000) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988130267224) (lf 101166881308714) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695919) (lf 1035927978913873974) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 981894675969933364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1044936277747367944) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 14698111123) (lf 10469408796) (lf 14698111123) (lf 14698111123)) (node (lf 42336097181763) (lf 918844281857867848) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143526567) (lf 1044916484389994516) (lf 131407143526567) (lf 131407143526567)) (lf 3547567)) (node (node (lf 30239321546787) (lf 123158993305676) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314800843) (lf 1103478675124649996) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927759) (lf 792723697592205344) (lf 7449927759) (lf 7449927759)) (lf 3441009)))) (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 85765396955164) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 134702523777060) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958547) (lf 118753161953312) (lf 958547) (lf 958547))) (node (node (lf 1138699) (lf 9328951336) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 819749696892747820) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568621060246) (lf 7453160220494521352200) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1153055660864929980) (lf 107764488126532) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 3422724115) (lf 1053952271081603083) (lf 3422724115) (lf 3422724115)) (node (lf 12684992669) (lf 136347495727156) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 4228128799) (lf 15704342568) (lf 4228128799) (lf 4228128799)) (node (lf 954873085387358340) (lf 9150593979034708475980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032777) (lf 828759098391920660) (lf 8121032777) (lf 8121032777)) (lf 3244369))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 819749693805658152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 134702523875376) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 8781442902787499622436) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 1053936877918584839) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 828752500516749320) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 7969903274725300846660) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645083369476) (lf 116554944118795) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441187619047604256) (lf 8634058111277509328950) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 76968632778764) (lf 6778806339) (lf 6778806339)) (lf 3391789)) (node (node (lf 10625756950164884652048) (lf 13422362676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 9150593986731289870426) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164705535475754) (lf 6493992586751244533782) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 128649974415400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 134705744511046) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 855785095410728998) (lf 974903) (lf 974903))) (node (node (lf 1187975) (lf 128649974415371) (lf 1187975) (lf 1187975)) (node (lf 105015642841255) (lf 981884780365135924) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 8781397851398063046664) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 12282159251) (lf 126452897726564) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 954868680830386240) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1044936278015803404) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296242312) (lf 1103478674856214536) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 893005) (lf 7969732114849716273178) (lf 893005) (lf 893005)) (lf 3408231))) (node (node (node (lf 319495) (lf 1053928081825431563) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 123152013983784) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 6051198663690790535176) (lf 119311307415701) (lf 119311307415701)) (node (lf 136904835801273) (lf 118759604551722) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 112156897542196) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 8191237149027105013768) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 9150566955237920948296) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963174) (lf 6493992585651732906004) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342661)) (node (node (lf 88859811120682653817520134) (lf 126458065109076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478226456714) (lf 1103473178103300116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877774) (lf 1044925280483049504) (lf 131407344877774) (lf 131407344877774)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 10920940892388331929636) (lf 774704904525938716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062970472097415308) (lf 1103509463061299236) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974899) (lf 747687702794911780) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 94561490010119) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 8043645201829859950636) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 693629111553441800) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 127555697705030) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013707411) (lf 981896874993221643) (lf 12013707411) (lf 12013707411)) (node (lf 4228309023) (lf 9150449851752004452406) (lf 4228309023) (lf 4228309023)) (node (lf 6510288929) (lf 7453151215494289850380) (lf 6510288929) (lf 6510288929)) (lf 3227943)) (node (node (lf 6375596059) (lf 105564659515436) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 9150639015030982262860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 101165002440724) (lf 136355080093896) (lf 136355080093896)) (lf 3391829))) (node (node (node (lf 1597579) (lf 1138740) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1008900880973791272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 794703) (lf 1103492971191943216) (lf 794703) (lf 794703)) (node (lf 2007157) (lf 972878685588357156) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 105557411659787) (lf 112711552835717) (lf 112711552835717)) (node (lf 65425170161703) (lf 8265123224305089069100) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026697) (lf 8191093033839028895752) (lf 136903762026697) (lf 136903762026697)) (lf 3547567)) (node (node (lf 954848892909928580) (lf 1008926169741606923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 9150593966940080570422) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 6493992581253686394892) (lf 15504007331) (lf 15504007331)) (lf 3522861)) (node (node (lf 2617548835) (lf 15033172020) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 1053965465221365856) (lf 4899512329) (lf 4899512329)) (node (lf 131407411962059) (lf 101165136658454) (lf 131407411962059) (lf 131407411962059)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 105559827677224) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 1103512765085892696) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 972878685722574886) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 135802505322663) (lf 1116992771199516724) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867210) (lf 792708305905909768) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244303)) (node (node (lf 10404098780955983101962) (lf 136347495727115) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 8634058116775067467840) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 6051225691885624573972) (lf 61029808136231) (lf 61029808136231)) (lf 3277119)) (node (node (lf 88255274378863047984037892) (lf 136352327729216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 84667093303322) (lf 7315497005) (lf 7315497005)) (lf 3391851))) (node (node (node (lf 1368199) (lf 3489988619) (lf 1368199) (lf 1368199)) (node (lf 4362477615) (lf 1117019159478976552) (lf 4362477615) (lf 4362477615)) (node (lf 9002984002601856041108) (lf 7010429355525432049672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9187586568371679461560) (lf 855785096081817648) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288473609) (lf 105562176782400) (lf 3288473609) (lf 3288473609)) (node (lf 12685041819) (lf 116554944118836) (lf 12685041819) (lf 12685041819)) (node (lf 6510338139) (lf 1044909887320539144) (lf 6510338139) (lf 6510338139)) (lf 3195163)) (node (node (lf 1279038238836817932) (lf 136349911810076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1117002666804543560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 738671707447132180) (lf 7047274597) (lf 7047274597)) (lf 3260743)) (node (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996997) (lf 134700107087892) (lf 5167996997) (lf 5167996997)) (node (lf 131407076245678) (lf 1044926379994693664) (lf 131407076245678) (lf 131407076245678)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783114616842) (lf 954848889621086236) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 778319) (lf 101166210785318) (lf 778319) (lf 778319)) (node (lf 13651122103079349665842) (lf 101166075953188) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155085) (lf 918828887084204043) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8633941012189639344172) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 792708304429383688) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 1044953873154637912) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013756563) (lf 1035940073541779532) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 918834386253217846) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 8781316788803793485836) (lf 123709958095064) (lf 123709958095064)) (lf 3408169)) (node (node (lf 10671579287) (lf 119858310889516) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 9150566961834990714964) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 7453367392674450538516) (lf 136355080093896) (lf 136355080093896)) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 13422878792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1116987273641295912) (lf 130304007577741) (lf 130304007577741)) (node (lf 794697) (lf 134702926594110) (lf 794697) (lf 794697)) (node (lf 958517) (lf 7969903257133114802212) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 116553870114827) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512780695877238806) (lf 1008900881242652716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 6494001586253917896712) (lf 52232909905995) (lf 52232909905995)) (lf 3227913)) (node (node (lf 116558702747780) (lf 123154362826848) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197695665) (lf 9150639002936354357302) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162520133) (lf 101164465340428) (lf 59930162520133) (lf 59930162520133)) (lf 3309873)) (node (node (lf 12013838499) (lf 16643981364) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 1117019159478976612) (lf 7047028745) (lf 7047028745)) (node (lf 129758144512202) (lf 1044917583901933590) (lf 129758144512202) (lf 129758144512202)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 15704612970) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1117002666804314152) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 5534653800828964536328) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 882796791127900198) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 1008906378532012043) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 1008911876090232884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 855785093397463048) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178773)) (node (node (lf 10537361555) (lf 1117021358502264843) (lf 10537361555) (lf 10537361555)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 747678904554356756) (lf 128108608643239) (lf 128108608643239)) (lf 3408193)) (node (node (lf 11074289796) (lf 13422592072) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 1103463281961631756) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307833036972) (lf 1044936278955327514) (lf 130307833036972) (lf 130307833036972)) (lf 3539307))) (node (node (node (lf 9740205138888510980100) (lf 109960223064104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477609) (lf 981879282806980652) (lf 4362477609) (lf 4362477609)) (node (lf 14564352151) (lf 8191020976244990836744) (lf 14564352151) (lf 14564352151)) (node (lf 2105565) (lf 1071957878195994672) (lf 2105565) (lf 2105565))) (node (node (lf 401425) (lf 1116998269764829248) (lf 401425) (lf 401425)) (node (lf 12752224410) (lf 119853479051316) (lf 12752224410) (lf 12752224410)) (node (lf 15101321435) (lf 8781695088973470040072) (lf 15101321435) (lf 15101321435)) (lf 3440925)) (node (node (lf 990878240020267148) (lf 12885426216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 8265096220299510841420) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274569) (lf 6494001592850987663380) (lf 7047274569) (lf 7047274569)) (lf 3195211)) (node (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5167947789) (lf 134700509741082) (lf 5167947789) (lf 5167947789)) (node (lf 909417) (lf 96761721258016) (lf 909417) (lf 909417)) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 136354877866086) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 134705744511008) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479536) (lf 127555697704992) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 109960357789828) (lf 123154362794024) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751766673) (lf 7822239236948668891180) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716375) (lf 828744803935240200) (lf 16577716375) (lf 16577716375)) (node (lf 1941725) (lf 104465953243198) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 1204243) (lf 1204243)) (node (lf 1548445) (lf 1117015860944044084) (lf 1548445) (lf 1548445)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (lf 3211553)) (node (node (lf 1302559) (lf 15033172008) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 8634058123372137234508) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047258153) (lf 7969741118750436147220) (lf 7047258153) (lf 7047258153)) (lf 3490125))) (node (node (node (lf 1597573) (lf 10469212171) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8634112140179386712092) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103509463195516966) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 792723699068698660) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 94564711235595) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 8633995055385167888428) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564368585) (lf 1044909887320227848) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 972885277557702724) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1117004867103031372) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 8634031089679745056822) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 693631313126834188) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 8634112170965712289876) (lf 7047028807) (lf 7047028807)) (node (lf 61030076604459) (lf 693636808805924886) (lf 61030076604459) (lf 61030076604459)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 14630838362) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 123151745187880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586627) (lf 134705745166440) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 9328951348) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 8634112148975479734316) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 7969741112153366380552) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231119024) (lf 8043699256020504772672) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678058756990325784612) (lf 8560081960708442816524) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506485)) (node (node (lf 1351717) (lf 12214632502) (lf 1351717) (lf 1351717)) (node (lf 127557845983428) (lf 1103472077786349576) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742797) (lf 84667093221402) (lf 7315742797) (lf 7315742797)) (lf 3506533))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 1008922871206674472) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486509076) (lf 5534689829625983565832) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775456441) (lf 96761721258026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842271574581133446) (lf 1035927979182309430) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 109957874253876) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 7969849198544423469064) (lf 15101305045) (lf 15101305045)) (lf 3162391)) (node (node (lf 8043492070650799079562) (lf 100066027552796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 8633995070778330677320) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 1071938082556870676) (lf 135805726941351) (lf 135805726941351)) (lf 3178821)) (node (node (lf 56628540153895) (lf 13691027532) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 134702523580428) (lf 129207314768067) (lf 129207314768067)) (node (lf 909359) (lf 101166075904032) (lf 909359) (lf 909359)) (lf 3457393)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 1008892084880736284) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062962225558880396) (lf 1103489671851704356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958515) (lf 127550328717344) (lf 958515) (lf 958515))) (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 105564995960976) (lf 8633895976193365557292) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254427451542) (lf 7969669054559328321544) (lf 135254427451542) (lf 135254427451542)) (node (lf 7986733119) (lf 972885284000301124) (lf 7986733119) (lf 7986733119))) (node (node (lf 1812127763) (lf 1117002667811340360) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1117019159478976564) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 7010429357724455305228) (lf 6510338137) (lf 6510338137)) (lf 3309861)) (node (node (lf 6375612447) (lf 16643981352) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 1053954470105088076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032745) (lf 7231916391796985692180) (lf 8121032745) (lf 8121032745)) (lf 3260753))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 864785690750451752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 1103486374122078256) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 855785095276511268) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 1053936877918584843) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 954857685714108460) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 738665110377365512) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 8781695121958818873412) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 1053958868151468043) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926222913568) (lf 9150566945342316298294) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 101164465258508) (lf 6778806307) (lf 6778806307)) (lf 3440941)) (node (node (lf 87046201075363972919820304) (lf 13690830900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259986953) (lf 1117012562409193562) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535279146) (lf 828753600967917590) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 1106020) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 100062269456424) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 134706147213382) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 136348502523956) (lf 1302673) (lf 1302673)) (node (lf 105015642841239) (lf 1008906378532012084) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 101164196904968) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 12282224791) (lf 126453166162020) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 8634031095177303195712) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7969876222341210996748) (lf 61029942616135) (lf 61029942616135)) (lf 3522871)) (node (node (lf 55528357437477) (lf 123158187999296) (lf 55528357437477) (lf 55528357437477)) (node (lf 127557845983368) (lf 134702523547656) (lf 127557845983368) (lf 127557845983368)) (node (lf 892973) (lf 828753601236353050) (lf 892973) (lf 892973)) (lf 3424615))) (node (node (node (lf 581639) (lf 1116978477548142603) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1053965465221333032) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 6124985639985762959368) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445854497302812360920) (lf 122058139484202) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 1117004865827602484) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 8560172030501967134728) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 15944730714125) (lf 10469802012) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1008916274405441608) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996326) (lf 828752501322055700) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3162439)) (node (node (lf 88859811120685952352403462) (lf 128657088397396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 134700106858516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344877742) (lf 792724797103849504) (lf 131407344877742) (lf 131407344877742)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 10920940892388331913224) (lf 85768618278940) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 1103512761596231716) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8191102056431446442020) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 94561490010123) (lf 1155211) (lf 1155211)) (node (lf 3691405347) (lf 8265006130714777223212) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332425) (lf 6125012661583527231496) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640521278) (lf 130854232637510) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 1008918473160097803) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893667069982) (lf 8265042165009354391606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 7969660049559096819724) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260711)) (node (node (lf 4228112407) (lf 109962706092076) (lf 4228112407) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 8265123246295321624660) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16644907238) (lf 972878684514615316) (lf 16644907238) (lf 16644907238)) (lf 3424597))) (node (node (node (lf 1335443) (lf 12214919222) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 94564711235624) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510190665) (lf 1103500667773452336) (lf 6510190665) (lf 6510190665)) (node (lf 991349) (lf 999900283352629284) (lf 991349) (lf 991349))) (node (node (lf 112711552966797) (lf 109955995041803) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 981879283478380588) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 8560027915313891016712) (lf 136904298930377) (lf 136904298930377)) (lf 3383707)) (node (node (lf 116558702747794) (lf 119853479051275) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197744825) (lf 1035927976699265078) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772442819) (lf 828752500785184780) (lf 15772442819) (lf 15772442819)) (lf 3178801)) (node (node (lf 2885984291) (lf 819252) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1117015860944076896) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458690250) (lf 1044936278686892054) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1103509466953613406) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 999900283486847014) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 918834388602028086) (lf 1433739) (lf 1433739)) (node (lf 135802505322647) (lf 900825483422728244) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867162) (lf 7969786148149640167432) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 136348770959460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 6125012668180596998164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887)) (node (node (lf 94569074278532) (lf 112163608428616) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1103509461182251016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 999883785980166170) (lf 15906726093) (lf 15906726093)) (lf 3441003))) (node (node (node (lf 1122313) (lf 9328558120) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 819749693805723692) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 7231790284410349322248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502318700) (lf 101166881488944) (lf 25502318700) (lf 25502318700))) (node (node (lf 139273) (lf 105559827677195) (lf 139273) (lf 139273)) (node (lf 12819259547) (lf 1053958868151468084) (lf 12819259547) (lf 12819259547)) (node (lf 6510338127) (lf 1071931485487415304) (lf 6510338127) (lf 6510338127)) (lf 3277083)) (node (node (lf 86322065875085) (lf 11543085096) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 8634112164368642523208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 7969732111551181389844) (lf 66527500755045) (lf 66527500755045)) (lf 3293511)) (node (node (lf 819750800901554310) (lf 136354072559706) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167996941) (lf 1103509461987557396) (lf 5167996941) (lf 5167996941)) (node (lf 1076488969238724782) (lf 12348375072) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 981870487385358364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 909391) (lf 134702523793446) (lf 909391) (lf 909391)) (node (lf 2023669) (lf 972867685371428900) (lf 2023669) (lf 2023669))) (node (node (lf 42334217707533) (lf 954857684640038923) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346960968) (lf 101164196823048) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17248821441) (lf 1071975470918910040) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 1035940073810214988) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 9150503894947532996662) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 6051225687487578062860) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457321)) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 4899528773) (lf 1008922871475208276) (lf 4899528773) (lf 4899528773)) (node (lf 16644907208) (lf 972858889278636052) (lf 16644907208) (lf 16644907208)) (lf 3227993))) (node (node (node (lf 1089541) (lf 13691314252) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 100059182432296) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510157841) (lf 134703329247300) (lf 6510157841) (lf 6510157841)) (node (lf 2040053) (lf 8781623046772594769956) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 119852807651339) (lf 139275) (lf 139275)) (node (lf 105015777091763) (lf 8634085127377715462188) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 1237015) (lf 123152013983755) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 8043681241621995257920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 909804095509184524) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 15235063971) (lf 112162400469046) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906181) (lf 1117021358502264932) (lf 128107668906181) (lf 128107668906181)) (node (lf 130857656139978) (lf 738675003700281370) (lf 130857656139978) (lf 130857656139978)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 981896874993221672) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 5682227753418909384712) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 972868784883286054) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695879) (lf 100064618643510) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 105559827677236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 882806691161735176) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 120407060603027) (lf 1117021359777448042) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 1035933474257403968) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 792714901499150356) (lf 135805726957799) (lf 135805726957799)) (lf 3440961)) (node (node (lf 94569074278532) (lf 128656283091016) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1103466580496564236) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 882790194058133530) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 112159246352424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670225) (lf 1008900880973856812) (lf 3288670225) (lf 3288670225)) (node (lf 16577716441) (lf 8559955857719852957704) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 882802288686039088) (lf 2105533) (lf 2105533))) (node (node (lf 9731940489) (lf 918844284206678088) (lf 9731940489) (lf 9731940489)) (node (lf 12617924762) (lf 1053962166686400564) (lf 12617924762) (lf 12617924762)) (node (lf 123710025195727) (lf 5534689831825006821388) (lf 123710025195727) (lf 123710025195727)) (lf 3473693)) (node (node (lf 990895282651873428) (lf 13422362664) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 954875277900152908) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274537) (lf 828753600833699860) (lf 7047274537) (lf 7047274537)) (lf 3244363)) (node (node (lf 8486322024707295297670) (lf 15435874404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 134701985955872) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944113) (lf 107764488110112) (lf 7449944113) (lf 7449944113)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 136355146301546) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 1103473179177041956) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 104458302767136) (lf 974965) (lf 974965))) (node (node (lf 109960827576454) (lf 123151745089547) (lf 109960827576454) (lf 109960827576454)) (node (lf 864788446912544912) (lf 8043600165833586163756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830153938) (lf 7231799291609604079624) (lf 135254830153938) (lf 135254830153938)) (node (lf 1941693) (lf 1044939579503476798) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 1035937874786959432) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 126450683117620) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 666609713483513868) (lf 14967070879) (lf 14967070879)) (lf 3244321)) (node (node (lf 2214846491) (lf 819240) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 9150566957436944203852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 8191102047635353419796) (lf 66527500738601) (lf 66527500738601)) (lf 3178833))) (node (node (node (lf 1138823) (lf 1105960) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 9150638988642703196188) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 134701985955882) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7453277329477995986980) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 94567328940076) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11363716796102272647188) (lf 9150503889449974857772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885013) (lf 6125057697579801018376) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 999906875724578884) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931262867980292) (lf 981901273039798283) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 738667307118886924) (lf 6913040483) (lf 6913040483)) (lf 3309867)) (node (node (lf 53330676293661) (lf 12214255668) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528713) (lf 9150639019429028773972) (lf 4899528713) (lf 4899528713)) (node (lf 58830516477995) (lf 693636810684973078) (lf 58830516477995) (lf 58830516477995)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965025420) (lf 6711312424) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1745107) (lf 134703328313412) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 792724798580326438) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 126453166161972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 8191102041038283653128) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244301)) (node (node (lf 100615985488019) (lf 1117015860944044043) (lf 100615985488019) (lf 100615985488019)) (node (lf 1153027620096901296) (lf 918839883811356736) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076771388835266596) (lf 101164465569804) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869)) (node (node (lf 55528088969251) (lf 126456051843126) (lf 55528088969251) (lf 55528088969251)) (node (lf 118760746287240) (lf 1103473177297993736) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742765) (lf 6493992588950267789338) (lf 7315742765) (lf 7315742765)) (lf 3539301))) (node (node (node (lf 73735) (lf 1008892084880637963) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 116554944118824) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 5682263782215928414216) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956185273) (lf 1044931877552914474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 1116992772206690358) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 1117002666804314164) (lf 12886417590) (lf 12886417590)) (node (lf 15101305037) (lf 882780298453483528) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996386) (lf 6125057704176870785044) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3195205)) (node (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 1103512759985618956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 90164651393056) (lf 131407411994831) (lf 131407411994831)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 85768618180636) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464460) (lf 134701180829732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974947) (lf 6494001601647080685604) (lf 974947) (lf 974947))) (node (node (lf 221195) (lf 136347495235595) (lf 221195) (lf 221195)) (node (lf 105564995944592) (lf 9150404810258172526636) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830153878) (lf 8191029983444245594120) (lf 135254830153878) (lf 135254830153878)) (node (lf 7449862207) (lf 1044942878038360132) (lf 7449862207) (lf 7449862207))) (node (node (lf 10134659219) (lf 1117002668079775816) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 1117021358502264884) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 2080595991) (lf 11543150636) (lf 2080595991) (lf 2080595991)) (node (lf 954875284611965060) (lf 1117004865827799116) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047028777) (lf 7969786154746709934100) (lf 7047028777) (lf 7047028777)) (lf 3342673))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 954857684640038952) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130856783569098) (lf 1103489672657010736) (lf 130856783569098) (lf 130856783569098)) (node (lf 1728691) (lf 882806693040783396) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1116987273641295883) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 8634031084182186917932) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 7453223270889304653832) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 1044953867785797702) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 1117009263874179083) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421881) (lf 1008906378800791606) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772475619) (lf 76970511826956) (lf 15772475619) (lf 15772475619)) (lf 3457325)) (node (node (lf 10625756967207516225552) (lf 14227767348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286981) (lf 9150639022727563657306) (lf 5973286981) (lf 5973286981)) (node (lf 13355929156955920744490) (lf 747680006213517334) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3162463))) (node (node (node (lf 9463472261) (lf 819211) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 1103509465611436106) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 101166210400294) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 136347495333899) (lf 1433745) (lf 1433745)) (node (lf 100617327796375) (lf 100062269456436) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 74771488653320) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 128649974808587) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 972854491232124940) (lf 61029942616103) (lf 61029942616103)) (lf 3162431)) (node (node (lf 55528894308389) (lf 12885721152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 747682205236772890) (lf 7315693645) (lf 7315693645)) (lf 3457383))) (node (node (node (lf 1122439) (lf 94560953106443) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 126450683117608) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 6493920521460625080328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360888) (lf 127555697705002) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 139277) (lf 981890277923356683) (lf 139277) (lf 139277)) (node (lf 136352328261814) (lf 981901273039798324) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 909801896486158344) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021381) (lf 9150593976835685220424) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 7010501419716539875348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211591)) (node (node (lf 100617059360931) (lf 136353669906516) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 1103478675661520916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 101166210138144) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 819740900799725596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 647243) (lf 134701314818086) (lf 647243) (lf 647243)) (node (lf 811059) (lf 8560036937906308562980) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 819749693805658123) (lf 1269899) (lf 1269899)) (node (lf 3691405331) (lf 864785693166534700) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769429) (lf 738665108095631368) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014103650366) (lf 972888582535184458) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013723795) (lf 112159246549068) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 9150485880549023481910) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 8191020978444014092300) (lf 141302345490649) (lf 141302345490649)) (lf 3309863)) (node (node (lf 6375596055) (lf 112161729380396) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 981901273710936148) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638249672) (lf 1044936278552674324) (lf 15638249672) (lf 15638249672)) (lf 3490133))) (node (node (node (lf 1597587) (lf 12885426183) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1035922479140667432) (lf 97318390243469) (lf 97318390243469)) (node (lf 630857) (lf 1103509463866605616) (lf 630857) (lf 630857)) (node (lf 958565) (lf 1044936279626416164) (lf 958565) (lf 958565))) (node (node (lf 6346382602072256233604) (lf 112155286732807) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 8634058105779951190060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 8781388844198808289288) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178761)) (node (node (lf 116558232961156) (lf 1053962166686400523) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197744817) (lf 1053942375477182518) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442787) (lf 8560027917512914272268) (lf 15772442787) (lf 15772442787)) (lf 3211569)) (node (node (lf 2886000675) (lf 15435874356) (lf 2886000675) (lf 2886000675)) (node (lf 7047159881) (lf 9150639026026098540640) (lf 7047159881) (lf 7047159881)) (node (lf 130857723322594) (lf 882787995034877974) (lf 130857723322594) (lf 130857723322594)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 15704580202) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 109957874253864) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1103512766159634536) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1044936279760633894) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 918834384642424843) (lf 1695883) (lf 1695883)) (node (lf 135801968320663) (lf 954868679756480564) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253801626) (lf 8560081958509419560968) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293455)) (node (node (lf 10404368998033136959498) (lf 1053968765970890854) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 1008911876358930496) (lf 14161584323) (lf 14161584323)) (node (lf 108203214755541699262988326) (lf 828747003763834900) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3350935)) (node (node (lf 11544076450) (lf 116561655005256) (lf 11544076450) (lf 11544076450)) (node (lf 99740291233317385788735498) (lf 1103512759717183496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 792718201510559770) (lf 15906726061) (lf 15906726061)) (lf 3457387))) (node (node (node (lf 40134926016521) (lf 100064618266664) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 864785690750517292) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834291348) (lf 666607516339306504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105589) (lf 972878686393663536) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 1035933476472012864) (lf 3288604689) (lf 3288604689)) (node (lf 12752224434) (lf 1117009263874179124) (lf 12752224434) (lf 12752224434)) (node (lf 6510338079) (lf 8560262102494514708488) (lf 6510338079) (lf 6510338079)) (lf 3375389)) (node (node (lf 121506572230797) (lf 426024) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342723) (lf 9150620998433449492552) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498665) (lf 8191093040436098662420) (lf 57731273498665) (lf 57731273498665)) (lf 3342663)) (node (node (lf 1035923583015338118) (lf 15033204832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1103478675795738646) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 4697964576) (lf 909421) (lf 909421)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1103489671985922086) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 1044925280483098660) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 981879282806915079) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 1549304248486494280) (lf 882780298318970888) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 141303889002688) (lf 1044957171689521246) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7748434236364146507923) (lf 1053954470104891403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292319) (lf 8043735279319965663286) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 6125012663782550487052) (lf 140752589668572) (lf 140752589668572)) (lf 3522857)) (node (node (lf 14966579355) (lf 11543543852) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 9150593983432754987092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 1044916484390305812) (lf 1925227) (lf 1925227)) (lf 3277145))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 105557411659816) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644405983100600336) (lf 16443179078) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2007253) (lf 8560289139485441769508) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 123154362794036) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 7010510420318724866056) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293449)) (node (node (lf 10256632915856606773254) (lf 123154631262304) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595545776) (lf 8486403099391829803072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162274341) (lf 999876089398771724) (lf 59930162274341) (lf 59930162274341)) (lf 3391797)) (node (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 9150639029324633423974) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 747682203089240090) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 1008918473160097832) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 630578716770140168) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988264583272) (lf 1044926379994955814) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 100062269456395) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 1053947873035026484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 101164197134344) (lf 14832853205) (lf 14832853205)) (lf 3227925)) (node (node (lf 14698127515) (lf 10469310492) (lf 14698127515) (lf 14698127515)) (node (lf 1017928978064244931) (lf 1053947873035321408) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407277777063) (lf 101165002129428) (lf 131407277777063) (lf 131407277777063)) (lf 3506497)) (node (node (lf 11544076420) (lf 136352864600136) (lf 11544076420) (lf 11544076420)) (node (lf 129206375243971) (lf 1103472078054785036) (lf 129206375243971) (lf 129206375243971)) (node (lf 909419) (lf 909811792090808346) (lf 909419) (lf 909419)) (lf 3375473))) (node (node (node (lf 9740205152083120300038) (lf 112155286634507) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362477585) (lf 94564711301164) (lf 4362477585) (lf 4362477585)) (node (lf 14967054487) (lf 8781316786604770230280) (lf 14967054487) (lf 14967054487)) (node (lf 2007277) (lf 1071953475719970864) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 954873077803057163) (lf 11879456909) (lf 11879456909)) (node (lf 12752142490) (lf 1117012562409111604) (lf 12752142490) (lf 12752142490)) (node (lf 123710025195679) (lf 5682263784414951669772) (lf 123710025195679) (lf 123710025195679)) (lf 3490077)) (node (node (lf 990895282651873420) (lf 13690830888) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342661) (lf 9150539935839179931724) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500754985) (lf 7010510426915794632724) (lf 66527500754985) (lf 66527500754985)) (lf 3342667)) (node (node (lf 26940786663461) (lf 15704342628) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 12348989472) (lf 121509793849541) (lf 121509793849541)) (node (lf 909361) (lf 12348604448) (lf 909361) (lf 909361)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 774704900767809564) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 1103478676735262756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958563) (lf 107756837699616) (lf 958563) (lf 958563))) (node (node (lf 109960827576452) (lf 6711214091) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995961004) (lf 8264961094718503436332) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060287918230) (lf 675614715594063880) (lf 122060287918230) (lf 122060287918230)) (node (lf 1810621) (lf 1071961177267748926) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 1053952273028038728) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 128649974808628) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 6493920523659648335884) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089)) (node (node (lf 2214846487) (lf 15435874344) (lf 2214846487) (lf 2214846487)) (node (lf 918844288368394372) (lf 1008918473428697164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139051561) (lf 792714901499232276) (lf 57731139051561) (lf 57731139051561)) (lf 3211601))) (node (node (node (lf 1204359) (lf 1138728) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 94561490010152) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 134705744511018) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 8560081973902582349860) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 1035922481624170540) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461588500) (lf 8043735273822407524396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272265) (lf 6493992579054663139336) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 1044942872669372484) (lf 3252619) (lf 3252619))) (node (node (lf 10182981046450943836164) (lf 1008922871206674443) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028256) (lf 981884781036519478) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 747674506507845644) (lf 7181475939) (lf 7181475939)) (lf 3375405)) (node (node (lf 10625612834976808796176) (lf 12885426228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745223) (lf 1008926170010091610) (lf 57730333745223) (lf 57730333745223)) (node (lf 13355938164705535475786) (lf 82468069965846) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 126450682724392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 1103512763743715396) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 8560081975002093977638) (lf 974951) (lf 974951))) (node (node (lf 1187979) (lf 128649974415367) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 954863182198259764) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 8560036922513145774088) (lf 122610379350219) (lf 122610379350219)) (lf 3260685)) (node (node (lf 10671546515) (lf 1117015862219309152) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 8043735284817523802176) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 972878683977744396) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359031)) (node (node (lf 55528894275619) (lf 128655075131446) (lf 55528894275619) (lf 55528894275619)) (node (lf 127556839309448) (lf 134699301552136) (lf 127556839309448) (lf 127556839309448)) (node (lf 893029) (lf 738675005982015514) (lf 893029) (lf 893029)) (lf 3359079))) (node (node (node (lf 188423) (lf 85768618082315) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 1117009263874179112) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 666607513789169672) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956054201) (lf 111063023042602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140957193) (lf 1116992771199516683) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1008918473160097844) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 7969876220142187741192) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 9150539933640156676168) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999206) (lf 738671705568083988) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 14227898452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1103472078591655956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 972867685371379744) (lf 131407411994799) (lf 131407411994799)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 774704901304713244) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 1103500666968145956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 136348770959400) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 7822284272944942678060) (lf 1466419) (lf 1466419)) (node (lf 135254830104726) (lf 8559964864919107715080) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640652382) (lf 118759604551750) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10403094675) (lf 954875276826345483) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 864791190724673590) (lf 4228309039) (lf 4228309039)) (node (lf 6510338081) (lf 666609715362562060) (lf 6510338081) (lf 6510338081)) (lf 3211559)) (node (node (lf 4228112411) (lf 100067101294636) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 8634112166567665778764) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835915977) (lf 882806691967041556) (lf 136904835915977) (lf 136904835915977)) (lf 3375445))) (node (node (node (lf 1335435) (lf 1105972) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 981879282806915112) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 647241) (lf 134701986136112) (lf 647241) (lf 647241)) (node (lf 1108019663920054450) (lf 101166076182564) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112710479093893) (lf 100059182432267) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 7969732104954111623176) (lf 136904298930389) (lf 136904298930389)) (node (lf 3482023) (lf 1071984262045827142) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 1117009265149542484) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421873) (lf 8634085132875273601078) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 738667307521572876) (lf 15504007363) (lf 15504007363)) (lf 3506477)) (node (node (lf 1335331) (lf 14630469684) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 1035951066443448416) (lf 7047028805) (lf 7047028805)) (node (lf 131407546245347) (lf 792716002487304214) (lf 131407546245347) (lf 131407546245347)) (lf 3244383))) (node (node (node (lf 10000343173) (lf 1138788) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 1008911876090232872) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 1103512764146368586) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 909828290939273254) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 864791193073483830) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 1053942375476805684) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 828759097586614280) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 1269787) (lf 136348502524004) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 981890278594658368) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 1044912086343794700) (lf 57731273252903) (lf 57731273252903)) (lf 3244351)) (node (node (lf 55528894341157) (lf 128655746220096) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 134699301781512) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 882790193923702810) (lf 7315693613) (lf 7315693613)) (lf 3359083))) (node (node (node (lf 1237127) (lf 94567328481320) (lf 1237127) (lf 1237127)) (node (lf 3288719401) (lf 136347495727144) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834406036) (lf 828743704423596040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812229816) (lf 111055641034794) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214731785) (lf 1008911876090232843) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 1008922871206674484) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 972852292208869384) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 1279039888305635340) (lf 128653330300956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926090784102505085681668) (lf 1053952271081832520) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 127005338427555) (lf 14630551642) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 134702523645972) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 91264163037216) (lf 131407344681134) (lf 131407344681134)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 9150503880653881835548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647239) (lf 1103478676869480486) (lf 647239) (lf 647239)) (node (lf 679987) (lf 792723697592254500) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 864785690750451723) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 8486367059599694495788) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 747672307484590088) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 1044946176573243466) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 112156897542155) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 8265060179407863906358) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 8559955859918876213260) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247)) (node (node (lf 6375858207) (lf 116559775957036) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 8634058127770183745620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093896) (lf 882786895523250196) (lf 136355080093896) (lf 136355080093896)) (lf 3539285))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1053936877918584872) (lf 130304007577765) (lf 130304007577765)) (node (lf 794701) (lf 1103512762401538096) (lf 794701) (lf 794701)) (node (lf 958549) (lf 1071957877390688292) (lf 958549) (lf 958549))) (node (node (lf 7526974222789667537028) (lf 112155286732811) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 9150566939844758159404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 747672307753074696) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 1117012562409111563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 1116992771199893558) (lf 106115557171377) (lf 106115557171377)) (node (lf 1053968771877191842) (lf 828753600296828940) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3244337)) (node (node (lf 11208532131) (lf 15704342580) (lf 11208532131) (lf 11208532131)) (node (lf 5973286921) (lf 1053968763756265572) (lf 5973286921) (lf 5973286921)) (node (lf 130857723322570) (lf 972859988790263830) (lf 130857723322570) (lf 130857723322570)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 15704342539) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1035937872303685672) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 1071957877524906022) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 981884780365135883) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 981890277923356724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 8781442887394336833544) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326223)) (node (node (lf 10671595675) (lf 1117019160754192486) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 8634085138372831739968) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 738671705165398036) (lf 131407277777123) (lf 131407277777123)) (lf 3375425)) (node (node (lf 94569074278532) (lf 123158724870216) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 666609718516678668) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 101165405093914) (lf 15906480301) (lf 15906480301)) (lf 3506539))) (node (node (node (lf 9740061023700435124228) (lf 105562176487464) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362477613) (lf 954857684640104492) (lf 4362477613) (lf 4362477613)) (node (lf 14967054547) (lf 7969660047360073564168) (lf 14967054547) (lf 14967054547)) (node (lf 2105581) (lf 1044936280431722544) (lf 2105581) (lf 2105581))) (node (node (lf 270353) (lf 1053947873035026443) (lf 270353) (lf 270353)) (node (lf 104466222563482) (lf 1008926169741606964) (lf 104466222563482) (lf 104466222563482)) (node (lf 12913153249393756454942) (lf 8560289124092278980616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391773)) (node (node (lf 846763051944411276) (lf 12214255656) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111478853827) (lf 9150639012831959007304) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032807) (lf 8781388850795878055956) (lf 8121032807) (lf 8121032807)) (lf 3162443)) (node (node (lf 1035927981061849222) (lf 126458870415456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315497029) (lf 134702523662358) (lf 7315497029) (lf 7315497029)) (node (lf 7449976881) (lf 101166881308704) (lf 7449976881) (lf 7449976881)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1008892085149630492) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 134701315047462) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 828759099465662500) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 8265060173910305767468) (lf 1466515) (lf 1466515)) (node (lf 1549304248956297288) (lf 74771488571400) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162371) (lf 1071984267011932264) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 864796144030826654) (lf 8265096208204882935862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668568) (lf 693631311247785996) (lf 140752589668568) (lf 140752589668568)) (lf 3162411)) (node (node (lf 12819095703) (lf 126455380754476) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 1053958868151599188) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 8191327227616722354196) (lf 61030211084363) (lf 61030211084363)) (lf 3342681))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580074636) (lf 116553870114856) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 134703731900490) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8781695104366632828964) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 123151745187851) (lf 385055) (lf 385055)) (node (lf 101717107957911) (lf 1053936877919043628) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 747672309632122888) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326217)) (node (node (lf 1252017190627065862) (lf 1035951068658057312) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1153027620231151800) (lf 8633977051981774651456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304280644) (lf 1044912086343565324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565)) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 666607519493423112) (lf 128106595131529) (lf 128106595131529)) (node (lf 893035) (lf 84665214173210) (lf 893035) (lf 893035)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 85764591550475) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1117004865827602472) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 6124949611188743929864) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583256) (lf 8560289140584953397286) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 100064887078966) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 1116998268757737524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 972878683709308936) (lf 14832853197) (lf 14832853197)) (lf 3277077)) (node (node (lf 14698143899) (lf 94568469331996) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 9150639008433912496192) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 972858889278324756) (lf 135805324288167) (lf 135805324288167)) (lf 3522881)) (node (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 134699569987596) (lf 129207314784459) (lf 129207314784459)) (node (lf 909415) (lf 747687700647411744) (lf 909415) (lf 909415)) (lf 3408241))) (node (node (node (lf 79174032212100) (lf 116553870016523) (lf 79174032212100) (lf 79174032212100)) (node (lf 91880723694654925561987088) (lf 1053936877918650412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577667223) (lf 5682272789415183171592) (lf 16577667223) (lf 16577667223)) (node (lf 2007261) (lf 8560262124484747264048) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 109960223293512) (lf 11879456905) (lf 11879456905)) (node (lf 1581245) (lf 123152013983796) (lf 1581245) (lf 1581245)) (node (lf 15101321423) (lf 666609712812425228) (lf 15101321423) (lf 15101321423)) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 14227767336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 8265123241897275113548) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032805) (lf 7231871355800711905300) (lf 8121032805) (lf 8121032805)) (lf 3391821)) (node (node (lf 22542605918217) (lf 16643981412) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 16443179040) (lf 112713566560397) (lf 112713566560397)) (node (lf 893033) (lf 111063023042592) (lf 893033) (lf 893033)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404e2eb82409dcb12ac772473584a203d4191827e8e431cd439050118a0e403e22684d68ea71ecc3a943438cf21a1c19e433b868619ec19d477d8eaa1df2377c7fd0ddd4036082813ca017091c804c0fd0515401e0e68ec8a00b00dc1c54f0980a23c227e8c6491d951b4e28781aa818b1b4c0624f51809a01b47a8407f8052008403f46ad8d5a028a043c053010d1b9e131828a8dbf1f6c36f46d180ca031403286d10fda1b9c7e8813ca0070c8c0d35001869a3d723b7c0c50da21fb43b78fdc9fff1dac35a4ffd80ca02443558fde9e77094c79d4ffb8eda1de63ff877887d3025c1f44fd780ca3f5a7fcc0651ff11b3606286cd0da21ff43f686b50ede3fe603c8009071d3fde25385209feb03f47f943ed812e0fb27f9c07104be038a7f8c3b108793fbe03e8fed9f2e06b27f5c0cf1fd3038414447d18fa22014409868e8e2b0abc38a4fe78b423b2a7f2c03d01453f8e067828a9fbf1054032834d1fbd3f860328fdf874a0e427eccfd901893f7603283a507293f6e13485ee9fb31b4435c807a9faf002403c46d78dae03127eac21d051104fe032813e9fa7032c06e82889fa30aa40f94fcf8d721e22353c0650d4d3f3636680c483bb07740f347e9900a1fa430c47378d721cda7e5c0ef0406093c38a4f4d86420a2a38ac0651ef21ecc38a81e50026001c7a64f7980ca1af43758f789f9301940a047518fb61d427aac0c51eaa06b27e3c0cb01ba0a2a7acc21d05091a8e00c80c51eb21a8a392c7b30e491d9e3f687669f8b043479f47758eaa1dd27e1c33105151ab635680c48d9f1b3c0624f5b818a3d6c0a84f6b836e3daa7e0c06501ce027c03c8fbf8d721b1279ac0711e69085604782149f4718cc7d14fbd80ca03bc0c381a7027a3eee7ba87049f73016c0ec4f6180b63d827d6c0fd1f593ede3c687550d953ed639287b30d913ece07e823505093ec612f828a9f13024c07e82351f113ebe4db89eb024625ba7d6c23505113eae12f81f29f5319747d3c6730fe220144014fa58e821c6e3f2871a9e6b097c79a4fa38c8219727d0c033003e07627cfc8130f4720143d14f9d84f20c923f9c7f50fe51b5636a80c48f2320143c8480f9022203c792473381f21cca7cdc42b0bdd3e6621585069e7f01bc0cf8f3e8e3f1ff438f4f0780a23c1a388c7ed0e213e5e38286b98fda1ae27c8c06904063e427cac067027d3e4e03381429f2300fc03b46c38ffe1b0a765c6190ce63b2c3f34f8f8d661a4a7c6c6330d663c927c5ceb90f753e2602b80b49f0f1c3c7bec7ff0e413dc60348f7c8e1b06140b480c501421ab636687fd0d811aae3ba80c50d5a1b5a350c70d0e2a1a8435586b50ee63dc27c2c6d101891a9e06286cd0da21a8435386b50ede3dc67b8807a9f070d2406283910da23e063f6876e9eff1c543d987729efb06d40f34f7b869a0e5a7bcc077000a04f239ac7ff0e693dde027807e9ee73dcc0624f758fda1b9a7b9c6e70fda1b420a1c0c50da21a9c37381428e731aac39c4f7180120e4278cc1b71e311b8e3fe86e29edf019c02080ef1edb01dc79cc0c51e721ad27b5c26500e20b040f946f38fb61bca7b4c321034d3d267a4870c9ecf063409e4f6584ca0b727b1c0571ec306dc0ec4f5f8ffa1c32378c7ff0de11dae3fe876a9ebb031436886a70ede0e3a7adc6f11eb31ffc3674f578e0206a27aacf390e013d4e06286d10d4e1b9c09f4f5181f601fa7a7c10d02993d3609e80771e971b8c7a4c7fd0d693d1e38186db8ffe1b6a773c0971dcd3d1635587149e87204c7a0c8050fa13cfe161814c83bb1c5406286ab0da907560ea802103b93cf61de80829e7706d40f2473384fe03143998f398ffa1b3279bc07104ca3cd60db81f2810701b40414f3388d204d2798c07104ca06dc0fa47e38c061abe35787e29e5f19043488f2d9d76196a359c80f0d66200640086729e5703fc1444ebf8c823afa3a5c63d06f613a423646b18d621d2a794c63d094a19ba793c1bd037e18ba258c63b0962163c3354f258c821a4a791c7f10e7b201439e4f2184d60c9278fc6510c761a64171866e9e3b1d741934f1b9dd200e278cc05703ad3c5e32486928e8f20443a34eeb85461cfe3398eeb0e7d197e319865e8fd71fac30c47938fea1e4a3d0c7a110221bd278ac05b03ad3c4e33485208f1f1e3c788c8110f413c3e3fa873e9e1b00cc01a85369e17192418682b49e1301b407f807e9e0f01b41e080829e0b04440974f03821a04ba780c3b5074633ba77fc12f0066076277ec30105f53bee06580cf0a0d3be632786708e9b1ff43a64ef7860a1a221dac3b5074233c277ac7710dd31f6c3744ef381aa036c01c4ef18b8e3bbe31a85471ddb19cc3df8eeb8fea201a774c1b9037618ba773c42707d93b96327866a9dc710ac0714ee189ca103276fc64d0ce13b76036807e8f5b1ff43d64edb89ca104276cc06d01fe020276bc06d077e020276ac43d0ed61ff43c2448d84c617c2243c48d0c4a121a769c673064a200c40287589da313b418486889d9f13b43444ecd8ce61e84765c81110013b26319865d0a823b1e3f887bd900a1ef2762c6730e5a1f944044ec38c3e175c27286889d830f3c2614ebf8cba3af63488ebb8fde3ae6408880e9d6f046c0b14eb58c66191432f444b8892112c01c4eb383c6084232dc6330cb53ac621a84391711) (ReplayFast.packedGroup 6 0x144a880c4dd088e11ba87fc5c1216d43f630a853ea1f71e443de853f0c26117287cc36b07f543de22284a108dd439e2df90e6a1eb111c23945ab8b8a20043da85aaa1e7195c24750f18cae0b6a877c44508e143b63f387cd0b5943ae222846ea1d30f7c84350e78bba16aa872c30b05ed438e26f83df09a14386270815d09a5437e27884c0a1bb1e543fc865ea1b7023404890b308821e9486cc79308bd435e320865ea1ab1fc432f50d386be14fa868c12d08e5433e0ae90cd889a134a865c3010d114326250851aa18f09dc11750c5824605c2861c7cd0fcd42de048808f216d43063f987d2a17f3e9c32f50bd811a022c85dc1a502dd42e63d287f30cbd42de29385aca16b1a6c34450b38882130a858c0690ee63e047a28f85001e079a857c09302f942b63428687080d42ae26f84d6a09b069c826809ea153016405b50a787d20fb41a98edaa14b1b0c3b650a3869a0eac850c391213f3ffc03d480980ce202477a813ca13b05b404f509b84a20c8c189509989ce060284bc043073e0e4484acfff00f1424e02680b6a123175c20744cb89963ada811c0cf019a408c28fc52d0bdd146628f86790a31423e04f904d0351423607f8ed780a63b5a845c199029942260c982af0279421e22684db09f213427dac253036a3ed2842c0ed00920fe405150838d6a01ea840c04100f5405629a9014a0ff14dc317507d89d61a2283dc775071d3d6e04782551eb541e609a84eb02f941de222846ca0eb10643bb507380de067c0715071806604ba19bc3370d1141be01e83b107f201e47dfcfbf014141b60d0814ca0d7017c1c550698ba616e2833cf3f003e3b72832c31f0606417a831c263051141862748688a0bf0a5c17d505d8632038a82dc1a31dc541662f885ef20af14b42dc5055894611143a550538a2210f2828c349071d413e2ea8246a09b1b0c381504b9f820e22824c42b20453b8e1348ee2a08f14b42b450459f2e06a2821c3f9014141061df8082a07f13a4237503d88d20e2281dc03703b140e6150873d0eb20c9281bc511035140d677481d8a06719a42cd433386660bba818c5490b3140be1998688a05b00dc1c350298eee1b5c35a8775205140ae1db807ca05301ec813c009071d3eee28681a91f763e527abc7771ead409622d8126a04709a42f850218052074a79dc07b1e923cea80fc2a905c940361a483909ffb17541204243831a042c7ca423f84861a1411f4ff18f0a10f27b4c03f030a01e435d87071ed20b927f7c6b900f93f9639282169fc317541224fb5813e3ed410b4fcd9eea3e527e5c6730ebe0c9a7e0c35706aa18ba11ec057047a101405c4f7f80ee3d2c7b34f7b84d20c7a7bbc0770d6a1b8c7ca473b856a1d1c39d4f6f8d661a3a780c04f1db93bfe3c188068e271c4c374813c85bf195c16c42d785ae189c16f4ef99efe0e42368c0710da13b960328fee8d5b022c35641dd80d20772386c0e90e19204620e8ffc8d4301ac350480d830e3dba405c0f31fe1202620f8f7a900b022c7e048038c763be23ffc56f1e011ff602d8efe8feb061c806413f830e04fa3f6c1871f951fae20b8fe08fcb022c7f243b5876e0ed203dc06500f501de032807680f3019403c407d80ca01f22a1c6350a85151631a854482a302340a841e580d20792051c08b0145085e047821682a702340a94155811a05521c9c06b07250e460358390813f022c04f43d381220f4a1c7c06b071d0e5e0358396872b01ac1ca41e980d207a20f5c06903d5079e03481e68283019c0a0413d80ce04f21e8c09107a1028604580a0814b022c05242a58c720a92151c63905450a9e31c82a688c718dc23144618c6e118222fc63708bd0a8631c82a08437023c10d43d581220f5232ec6330cb91986319866088bb18dc22e4219811e08622a3c6350a8d14fe31a853e8a8318d42a047db8c763b923eac06f1eed1f3e3fa87ea8f971fd43e547498fea1d223dfc7f50f7d1ee640288028eff20143bf4729900a1ca237bc8050ded1a963f686a48f371fb43cd46dd8fda1b723bbc7fd1f991a7e3fe869e8ec31ff43bb475f8ec21d7a3a2c7610e891cc63b087308e3b1d8438e46ff8ec21bfa3dbc7b90f6d1ea63dc87a88f2b1ee43ca47838f721e0a37ec7b90df91f363f287d48f8f1f943e647818fca1e023e0c7e50f81186640886188f6b20443e747b390221f1a3aac7550f691e7e3aa879e8f1b1d543c647698eaa1da2385c7b30e151ec63ed87b08f3b1f6c3ce47078fb61c1a3b2c7ff0ec919ce4068672900f202c3394803900619ca3f3c8090ce51aa640386728c331f9c30c40198d520062352c6a500311a7e34f80189e7701a479d4f678216019c7b35017830a405a7d5c0711f5512c632684b09e53193c7944edf8c763b7a80ec05f1dad0f9604b83e48173024c05c41f380e207ca1f3c09707cd0fae04b83ea83f701c40fd41f780e207da0fac07103e907e603881f88cd718ec335446f8c7a11ba0a6c06f029902160368084816f024c05b40b5812602d223ac63d08e911c631e847088db18f423644738c7a11ca040c06d010119b631d866c8ce318ec338466f8c7619ba75bc0951d6d058e04a8162a037014476c50199dd2076a7a7c06f1e9d405e046810702ce05427f7c511076e3fba80ac53300713e463a0872d8fca1cb20bcc0f11f2105de0bc868702ed)) (q (ReplayFast.packedGroup 6 0x31bc940807118d601bc6318bbf1782018c15682b318fa0a3c2ab528180da01c463580d9019209641278c711f8631b2159cf851f020e5c00a8351069e3e4c1599280855b154412d8f851f020e5c00a8351069e3e4c15982ad2503196c30c87eea4ff1dc47c086e91f0a00347ca527d8a4e17042a04cd58c52188c2454cc799aa331a93dc4cd0a0d1c36046870ca4f3149429f527784b21c5293ac65324a149b639e82a68ad749b41cb45678ad6188c2b34dc389d243aa691cd231b8605ac6964d2382da059c69152738c821a3a938c3df0b6549be2eb80b3082149b67fd83d0a4d70d341e84c918fe2319639e82a098bb316c6338c5702d2319262dcc5b18ba05ac6484c5b82da059c62d5269a4c23372850c06d18f60e8c63a4007802e001c8504c8f80de01b464783a3190d492e92584ab107147262e791c8a4cf492c2559259107149969328d97874a0ec46cb526580da498e63a839b18e549861d283b11d11429685280a0a4bf00ac00d8388a4bb194417191cea4b7193c33652598872211a81cc2912071425e13c832a9c8b0d2484b4e1180e201b465f8e110412391292bc07100da0e841db8cbe919f09e4467524d81b6035c037924ca4ab0c2c17052538c9e4946037924f888a122a926c48b089a141a91cc825247220ca28fc5690a3e15aa925d16501b6035c03785070c9e113424552498d32460a389c71303d5491e013801b026949162ef868ea4870c8491a5241861a3c5c91fc325247b1d7c40d4cd583fa3352894c309225148ee39e82a2a473078c4285237840a329a91ac0d901920a2a919c4e10d1148c610181ff1c3d48be0ee8017072d38be0368cdd03fe38ba916c3c1010948ae76e802103e53fe635d8771074a3fe284dc189213548a612781dca44f1a840f352258c5218b40e05223823204440bd522186920e741c7521f8362487612d81e6a43704d4097921989d611b290bc3910186079a902c04d24093cf60298f3ca42b0ffc909c35307c9484679381f29d9f0c0c767520f89760552906c44f06b618ba905c021025d482612981eaa40f01741c3838b08d20f2a902c0fb0101480e3f387cd0b4d48063e687a6a2570bfc89551ff936625ac8fec12313cd47ee410883f024620ba8fcc07103ea00bc07151f78fe21ef429f51f585fe1a228f9c4450cae18ba77bc69b1ded47c60278082a3df194488751ed8c2a0a928f5c36923d3149c29f51978c1e18448cb51e789ce14728f2c5bf09e24794309860f0fa2169a8f2c4f10b7e44d425e50fd9e1e1efc87e82a2a21b171c2ee8527221a169a25ec4f10979478e18485d7016609128f0c5cf039609cc11951df861a0c9a82bc09720ad477665d91db9c960e7c72651d99c82393c2d18e56a3af1efc3f051d583c639528e9c6990fb5223e447858312a5474632691cf8d3219b28e6c6a923973c3c1504d39844a34e28e4c1cb0a8d471e04b85b701aa034c04b9058a38b12ac8c151c381a6470601781f2a37f12a48c151bd9d721a428ddc0970126174c20651b98f2a11728dbc5db0d2135566ae8d5502d234228dac2a30e8a1fec32f51b38126463411f51b1895a11b28d7c7c10e8146b62bf884ea3570a44151519d860e024c04a919ca353047c0bf51a78ca6122a87bc4e321ed46966ab81691a01230e46181c9039e2222461c8c310e5467e319919ea347149c2a0519f9f4e467a8d0c4a10a41467e2c5865ca33b139c0be48c38396230a8cdc5830a814666220845ea327025c04a84dd2325465e22f9195854641e63a2879682ef024c016801d012a41e40bb5193888e135a8c8c28b047d155e2ab862e8fc71f8c3f3518f8fce1f0429f50a3883a428a8c6c01d005e07628c5d0c30b510ade32282b6a2f71d148bd42b7856e197c35887faa31313c425f5187812e0254807518581260254341868502f9460e327866ea3031abc3f350d9a1b21aa28bfd10908b945f63438344a2f71fec32e51799e9604f28bbc25f22e545d6047824d0da945ce0db81f486ab0d54222838a8d3f01a40d8869ea2e315441ca516f87ce0fb426f90cca2db09640cb8f84a2d7191c34851698b8e448a407c80f0fdd459e2bf85471d8e19728b2c06f090d458e2938544a2c3025417d515f87e60fc4686515d9f4e3ad28adc2771da5456630186af0fed425684a838ea2af16ec2e983e4a2ab1a5c32784a905ca19ba8a9c417074a427e84f8394a2a300f41f980a0a29f016c09a46c78de61b1c0505025809640928a6c5d30b69452e13281f2a293116c24d5147820a042c67e514584c20c7a7a9c0671ea5450e02f81d8a283017c01c513f8366088c10a513d8a5e1954317513b819e03342f740ab85060c142eb80ab04891c86126827f0e42085289cc4230a960e427b9c1871ee6050289bc30b05e944d63d488190f4e1f342ee85a72267183434751318942129c1c2512f84720a3607e80b8850f0a340668286a25b3c3c3ad512b862a0a5c17a512989da02cc0c0512788561232892c5df0af6180a891c5250a8144862a9911f8f661eea88ec6990d1104e6271846c826704e400f8132a2371774348511986be0fea88bc5c710014456223874aa227111c23651118c6e1f9a887c5950cd5443629f87bf0fa50e3631c87e687070e0c011838ca2170a443a282a0a2131e5440351078d2e441627c851aa2071e041fd451389e2) (ReplayFast.packedGroup 6 0x33a40ca8d9c8dcb110422e46c98d1e3aec32f42b3855a0e6421c82b3108d1a960d892288a2b047c87b4465866e0bba202c4cd02c50e1610a872522e90d86074904c80c70adc031414380de121c06d80d70285018e05f83a100c5050e880850680c702fc20b806d055a32840388cc30626018c15482af19c601b405f8399073610e46738847070a4a0c2904063903a061c082806306c203dc0a1436180e201b4661824f04b2334c94a8ce28567047c1594313856e01b405f8417055a01bc6418105193620740c380f71f9a01b40378c83030e01c465d806319963e1215bc3a5017d08f60c3823b820a3e5211cc1951f29078613b832a82f30ec41dc8ea6817f1b941568071017e37f46f781791bf2078472d8239047608d46f281ff0192006c05b8c0118f621ec2738433110508ee72d8239180231ec20183b11c0d0786696806f1b4e04140388def007e0364064823b1c0a064c12c82af21121bac3a983130642078211dc0d901920cc40f0cdf51eb201c46f781b504a6039c045839900c600ac00d82150e461c9435286c90fca0fbc1b083871c0d05e637280bf00e237bc10188248213171c33940bf855a1b9401f839900e201bc0f0823b047a02fc0c381891b6236b46d783b1076e0ee40bc82031b6a36dc6dc86b50d6e19a47af86db24be115c09380130212079415b885a847b1b9415680ef007e0e64038806f076210e40d487050d721b7420281791b5a08f472c440580de39ec6d7823da4be041422b81268477078411d86e501de0ab401f811f01b20324038806f0a2a10e42028c3d1c9a36c492c9261030e411427390991c5e08f485a8fb2880b10e437283b9076e078415680ef0732018c2328187080a0cc40d487051eea407c3fa440587320ab437281e107620ee420283b708ca04149218714880b0e640388405127d119603784648e2b03bc01f81871f7a069c15787051d421b74093845724bd145641081e18dca0e6403783b7077207846d884659b6e40cc6dc41e18dca0ee41cc807103c224fc7268405a06639720f0c2ad02ca1b941d883b9080a0edc0b6839903c2321c6a2442f89be10320f0c0d7004e058c11d86e5055a032400d80b7016a137c2eb81e1085e44fc61e925924c21a248fd851507fe1194268442f89be0e642178ead18f510be6228c7a83c310bc5fc80c9003602dc05a85d701ae009c0b184df030e0ec407783ff099a311473d8ea50d12080c3f6850f08321c5415481e11d424a0c40f442f97f2348c21781e09a47023c0488e6e97f3093c1298e6283c3032400d80b5043a061c08280ef007e018c3bb86cf02861ad47be807702f2078410a8e62880b059c0b280ef019201c4037806300362fe46918dcd1bae36946ed80b7030e100c1ff84051bba31ec04884151baa05e41278f3884771b9415680c900e201bc00d86850cf61a0434392590a3a35340b28167076238446918dcd1bb602dc05a83ff047637746eb8c7b1ba2371c04884151b4a353c129880c9a9b1b9415692590d0e19ec28e88210a1203bc01f806f1c22353403b86bb0e0e06a40c381851b493536183830901b203246a64e1189f24a3a6a6c2851a9a353e9458e1103fe388a6a6c01b2041321e6a690331a9d1b96036806f190e0ab464f8187020a3e547ba870501ee10e40d4816502da318403680c9003602d410e8ccd00da01bc6438187020a3e543728f7d00e232fc12981b504294a660b680e9014131de27590ea870b00ac00d84e30709318e274844508e50ab61568c7700da4a6463b82ad18c64a7264ecc9d0736327a94ec06d253633941d78cf0a5370e8c675c39b19d54a6666e92978736336a665c2531995491e03892358ca615a2822d04500ed0ab61d882ac9e67089405142ad874a31dc15683991d120ee48198ea69b3b3e5427b87550dd931de156802700363ccc63b4c7ba46a0cde19c833698ef31dc1d29247074601b463d8c6398c60ab263bd247055a31dc0368c7507723674631c66918c54a56198923498ef31dc15652938c52188c24752918bbe0c348b5528f81ae009c946c30302c54a263a282a6a48f0ab4036924708d231bc1d28d90a48f4a2403683a5248d4a261568c771b21491e9238c6e855b0ab42779164a50f1974791cf2305454a0e06c80d70d360c7a89fd283074a4a22622c3b118890ab694383a5055940c60da81dc98e7094c89f42ad855a31cc943847b073240c27b8c2531ee14a2e13582031c214a261db8e8ea50f31cc156839900da1ffc943903119e14a1e03687ff07320e848188cf4a50b203c7d15031a062491a1c2c4e507094a0e0368cdd0742337a940c3f507a148a60fe9228a4cb111409c5257830e06b2850d17b235540c693a92530b213ab6015801b0c7a0e2272dc0d901920a22639c2ad18e649626cdc3a51bf931f61d28e0698ef11a49234c738942491a631c3990b352f0630882a2977f1fc439e91aa927f01c492b8e5a88f70edc1dc8eac855b4964156806d18ea0ee41db83b11b3636746c8866910b643dc41f8fa30fe21e4423142ad874a01b41569267095231dc1ce847b18e50ab60368c79087201b4156839d18e6211c23dc399056743dc92f42ad80da0e6463b847708f60ab487b925f24c90ab61cc89432142105c1d182b3177e40c440f82ad127d2efe03680f718cd0ace037806d18c6061c63342ad80da))) (q (q (ReplayFast.packedGroup 6 0x47283bc4f12509401e2c29006a0df008c0ec506785060922826c63b2239203e407865e980317746004f2f8bba3cba822c05f08212efe5df8eb4a087439c2ee87cd102e1a42819cf0f054540862ef916aa03f070c1534ff98afe3f363dc87f11f453dce0338f729f7b048c4b44fbb8b8e19048cf4fb3a1ce16fc8614fa78fe2196a7add0c121cd3cce31a8ee49c0f16047034c53821e04da601cc030a1e314a772c5c11dc9367e6af850f1b3d3cb622f8eff8c2e0a8a772c52721d93b8e32090be9d7f3e9c3304ebb81d2423a756c18b1f753a9e0c78f5a9d4b03cc77247f58ae21fd2375c5730dd53a860798ff89cf715f48ea4e6f80d245b2731c0ef03513976079915290130654404481181e62042262c5c70989330e2e08cc2990f024c6434e5b808e3cca72cc25f245538be2ee91e49c2306449074e078b8247aa702c63d23e537e62df91349beb108c8b84def81da410a6f2c04521393776076906e9bb7095410a4805807a20126ebc6331d7d375627191b08fa713843e948b989ba22e26a2c1bd1a892fe620a8bf8941f097c5074a09833a28226e8c19d0809050e87b81429b9b011494c4dc789da49ba6dcc4e5237536de2e091629b6b15c48b44db1861a3c5a6d7c1a31ef5369e27090ce9b4b044c845492781fe419a3f6c5590fd924062529252917f1a5c8df44cb833a132a43ec3e907ce111c1a9847290db1544671484d8c26130a3e9c15d09a91c9e31682fa8b57128c83b422d845a240411686390b7a3bfc2ea822d117e13bc43e85ab0c721a0c33b85bd0122022c21b83fb0e4e10d44938521092221344368929113624b43e98c018afe3002493c5ab10fa10dc39386830cee4682480c87d10ad21361b5884c917f08b443e85ab117e10dc39348fd839e08c245fc6830cee1472393c5ab0d0616f4048808b011e25042ea88a11276073c118872b0e4e1cbc7878f110f060fec1af836b124e22fc239811f054d22fe0468091087e111c26189309173057463d487d8122023c43e90e6916706dc0f9487d8b7a18e4861486d896612bc480836b11f91f4e045808f1d8a17f411745ab8b5618e42de89170ba625348618091011e439a2d5c5bd10da16ac2ea85d7123a42dc29387d30f7e131443e486d8b7a023c04581cf04621e9e39886390ce516ae2de88990ba622ac85b85270fa61efc262886c8a2f0a5c16c44c5839a466a116c22d0f4e131445985d7086a22da262c8c10a2e22dc21b84c5117d145e11685fd0c6a024404785d70ba6224c2d588c8898b131434186770a2d1e9e449827510e1145e27c84a70a2d131646085bd0c6a201c26288b71b5e22fc34185bd0122022c3c187a91b4a0fea262cdaf117e22ec3d388b9095a1a0c33b85bd011a02442e9874b1182232421f8517216e13bc3eb87a909891e9e2de808d012242cc3d387cd1b4e023404890b30f4e1e042de808b07f60dac4604daf917602340488daf0f4e437a6d7c5bd0f9a10dc6d3c8b70ba6230485b88c89b4b0234048835f06d622e42568db508d908b633b85bd10e208b44668da5119217542e98daf1126230445b872b0396160c3df91230a8e36c44294da590e217746d28da7112536d621f8447098622ea6d8c36706d622cc25888b8845b08b44384daf8b7a022c0478db0845b36bc2c585bd011a0244045808f0c82439c46485d50ba6224c46088b7039608b439587270fe61efc788865b23921504248835f06d6184c21b84c3117222fc45d8447027136c62ea88931182072c1164daf8b161f4c6d6c7f31f45369e2de80910116023c11787270f6a439a6d2c5bd0baa230446490b70b063d043ef86029b3b15d40e585cf2245353e12f81f88d9b1b3400180112129353601982fd05ea3c9c181844d02c5351615e81f69a5b06dc0fb4d23a2ae16d267ac0f119c533a631682dc87270d241c94735843e1cd2671c007244d334e21581a30a0d332e0da920899870dac8b1458d8b0216325bac5810af216245dc4b73874a05e252bc5df0bba2dca3ffc7ff0aee162c52b47ff94b215ec5ba447b88f61ffa5b8c0ff05150ed623d83b519e911ee1d2847a94ab16345b8858b14a916362c6858914dd323e2e385471917475c3014c8780da03ec7714c8381f6424a63dc44709a5316e3178fc1188b14c401c4c018c823cb43474bf986960fc41e84a13863e0bfc17d4a0f8aba07e2504c42724f5281e0898f3e8b67174c29983dd0b6524fe49f8a07141e07345084a078392072c509493f940e28340e78a0890f7025c03782d5059a3c9c317835b0071211e01183532435208608682bf0299207e32985648bd7067c18f45e98bd203842f5481d8bbe1a4440a87490f960ad430a85528feb14948b485df22411fb6311861d0c523c9c12f81f48fcb0d2420b90850d8a3e041c7472581fe48b238ac5cd0a7d1bae321852523ee197215bc847092a492c42d40bf8aa24872031c2b700c602fc1d2806f00da0e84645431389da060215bc063056e0e641899033191d018e05f83a500c50ace2748472855b036c06c85ee80c70acc0318313017e0ab41cc86eb0e4a1c5425a4725823e035c064806d004e006c222847309d613a426e882102c602dc62d471580da19a494d46eb80c61bac254885a8dd70acc2c4806309220ab408280bf023e43dc41f86610fe21e441cd84170dca1424036884309f2) (ReplayFast.packedGroup 6 0x4b9c875812b025a0de4979843915a62cf42b8929ca6eb4d442c18a4ca6e7160c3015371879a09dc31a86730e6208cc04c87e70f8236dc1af8408a6cb13b418192e7120204b49b282faa6df1ee43ac81e0a07316fc81c536d8f7a4dae1af8544991f160464742a5839e0a929b4c5270b51184631c8f8f0c223baa8c3c30302ba13848c38da7089a140c26b82fb07ce0a7c011835302f64b9c09a518789c205741819187089a42ac93383db05f64c5c057817ca6cf072c4ba536586f24c5a9b1c3690b02110495753618c722a4494e8b4ea6bf078c2a9535d86060bea9adc1cf23994d661af92e6a6af268493d89c6a6ab0da49525353879e0dac3c7814f05f54d465a48ad5151e18d494e534f85ca4712776c63524113aa631b8eed1985352e1b28ea907e6352a9a6c17b02fa015409a4ebd9d7a197a997c5cb0aee177c997435d889e0d728dbceb9236d4d2e3198ee287d3109c1f4534984ea180a9a3c6db0ed94d1613b87e2a68701640bf53418bba45aa99fc13502f54cf613b86030872295a99dca9f1d822ac2549ca9304f228c25c9c27726752de65c98ec116f14cee13a8a4ea6731f7475c91370d294cde2ee86490d1d3dbe32485dd1edd4cd621383e6a6671fdc3e38552a61313c42ee9308a2bb0a447754ac9a2ba2b2286ec64521ba1b920a8c1510de60062998c4810c5d42fe33987450542184485f518988824622997c27525fd08ae13a822a903b192440e532d84e60c92995cba908822e7241cc06310714ca698b82f4a64f025406880d3264b0c7c17c532389e22bea990c6330f714c7e181817aa63b18cc75f531b812a0be298cc15905f54c5e14e829f00713bae31c8eeaa3370fa48cd848ea62b049c7a381a8a62719048da5311879e12f2987c3cf1c5d4c36307830b253e12fa985c5bf0ba14c263599272a60f0a3c1505305a47e1a42981c1c905413b062ee83cf2352169c185861305f2053c7605301879e1f9c40087cd1d720bd418591a8a5ff45647d152fd89d64b9e22292e6a03f047c80f52fb843e180a25ec8011e2213c486f84bd029e183c96b8f8ea5f3053c26151a98bba169c3068690854b18e435487e71e1e1cb41528231013246a297bc1c924dd48a63229228a5eb1ee43ac832aa5e700e414e8c5a93b712644ed52f1a0722aec5d892ef839e15fc976c64118c92136222884ca073172c2e38abe9d9309dc0e7903898cb3e8c76487f10c2a3192975c1cf25854ba60e781cd14612136252884ca5cf129423652e5956e49ec59551ed9e1e47b2971cb2b061a2d4a970c1cf15454b7e0e781cd14714b761c08410a06718cc81952db8c6642fa96cc1cf145d48ee08f923aa5af0c2c17c52d58c560bd2961c6a91e1e1efc15292c30a894b4e8038a28a5a30d4c967c05d070d40ce91486a90c2240ca966c35f023e4b22965c1c914d14b269478db6a58f194c62d52c58396290a961c35f023e11ca78ec6fd1e394b0614b831b05e94afe32a8c5aa57b06948ef52bb89ba111c95cc05f00b611ca872cf25029e4392551c63915454ade1868ed2a56b18ec14b86510c5d4ace31c87b8a5630a5c17e516da2da1212957d1e9237346e43e152ad839e073451552ab9dda47a2954c1f30ad14a9e1479136a54b11048bf52a3852243563f490d4a543072c7644d77892a4a2a6b8cd651aee15446b8529f829e0be294ec1cf24114a6e30d861d0ac9396607f8e58a32b465423152998ca20b8c16c4f2186163c8294ac1cb147d4a3e8d782a6a51719049145289a47e45aa267c4cf0c5d45fe31b917e9923324475a5283834a26c22b9c6430ae549ee0e7926f85220a82772c36b0b8618dc40386a91dca1e0c3df83fb0446330a936d2890ce5496617f904ca217170492c4aa3a21619ca2e8c5d10b9e173455145d1957e17445c5525f839e330a92cc5c50b862a82929c49502463cb2925c06311a1491602b80b6a48706947e55197861a3f2a85dd1af05493cb68cb8f2c86531bfc3af81a506023bf417a814f061642ec194809904d60912850c6430afa42822b9c5730cb91bae2e686ea9dff3bfc23052298c7242fa913c2972279487658385851491486e1e1805307953e361868f8ca41f0bd40cd8162a413149c2e092039dda1502648c291192148060588244a3f7149c2e09202a3ef194c31751f38c9a15b28f5c1a513e942d685a865ea3cb025c225846d08de0d4c0958038a3af27d48eac49913b146fe06f831e92df06944b750fda1fa1aa28ddc5c70dd54346274838121a146c6182904c9217018c48548e980c623a28cfc6330c72232a8cdc0df0299454e2e39152a2eb00d40118134a2e318ec34b8688a2db18a42b2516b8c920c3434850ed8ca6121285cc6530ad9213632784848c13213430386090b5a4804261484d900243b4788884ca13b190424a90b9213945a62bb911d1b5b36b440a51638332044c0b14f2d8cbe1fc439e87911e59455e3f8865ca2a715fc75f4bc18f721aa43f88f0f1782197289fd20d07d944d629285710b8e463a884d10908c144862df90eca23b191c92250cf9b6a180c0fe8552a187193c25584849747177c5d150c19e1e0a9a85bc359006a18ec327848f241a0a5c0a650b5a4da1fc284ec4410979424e01c829f08f7114431743b588f60ed23c7c44121661e3c22e508f8c52123a845c451029243ca844c14908a2)) (q (ReplayFast.packedGroup 6 0xc0c14a8b2917310a562a28af50606057455781cf149e2a8c82f8b2485273edc21e4019892a18d453c8a7f1126224453984410a4e191475a87f10f221fa4372845f05260a541b1836d00321b7c0924b5d8c56207a564c5cf0c6a2b240e790be96af131451c4b4f961a49ec59c4b3b8b9e18d457e873f25c92cbe5868b5f1d922ce258bcaeb24f62c6a589c7610d812bde2e786350f72200490487df0f6a180c10f9368870b09341c24a458b0a2912573c64525452ac66db8aa988b60a9a527c5cf0b822ab2522c65b1d8e468a49ecbb517522af456b8b888fbb41e423045798f8a1c7475945458a8a29145d88ab90b8a15e48958b2d15fe18e414886a91e1e4c0c53445798a8a29145d88ab90b8a0c0c2bc8b870fba0a5c8c38ba715fe18e498047dd948a151455c8bb10b8a2cb43ee8b9b09d62bfc1488eeb023e2d0a3eeca450a8a2ae45278bb08af315145228b5517622ae42e2893d127218ec18184ed04ee2aa45968297159e17745588b9b088a415497390d116d64afc5d786470af20bd4301830b237a1f72558c545148a2ec455c85c5060618dc9b94aa9948a15145aa8ab904ee29245d84a4f8b8a18dc3548f0f15fe4b2c9374a49861a17749444a458a8a29145808a4922562cbc55d81cf0b9e0a4431a91cc949315145228b5715762c0418181cf0b9e18d45519373165d291652491870c6a15141818a45149e2ac454f8a87879e17748fd4a4f89d64b9c1af85c10c6a0c0c40087e71d723c443da87c11b6e073c57b8ec115cd29162e0863510023ae478887b5267618d42e087e70f8220043da8f111d72291414b8a87149e2bdc92f8b7e950f17045bc4a458b8218d43f386a90f823c3c5228a8719862b5c0e78af6950f2b9c93d8b16948b29145774a4f8b8218d452781cb26022972527c6350b821f9c3e08cc32412160c52e4a49a30e149c31a8545149e44ac5248b1314f62ac45438aa90c920a4422086190f762cea589c9b1039e1a642e086350d524a748e5856f0b020a443ed8b12949f15145278a7b0a4e170431a8b4e949f13b42a28a4f15b2073c9624ad98bba2d42527c63515b24a742c18a4e96a3170431a937123f52d3e3f387c116752d2e2e0858304f2322c8d14b3b898a28c2567c3032631296e0578312948b2aa493d8b1e8ce31efc6da45458a8a19c44fe49bf823e3baa338c5450ce244ac34c863b169e296c5248a45137d292634c863b09d624048fa8b4b0bb1291631c87b910260c0c4f784f113924cdc59049bf95f213c452245d1862e0be22a2c67122561a6431d8a5b0a8a26fc2e8863522561aa47879356937f170431a83030d522ca458391cb052226fa2a2ca5b0c6a19c4327912b0d3218ec181854515f64c8c53f8acf0ba219243f38f8f0f820c2c59d8af309d61294973866b06be15bc8e48a4896772004788929f231115162e08a5b0c6a19c434c830316761f9c3e08b290d3229e45768545039629022a2c5270b8218d490485450ade0da43ed8ae094b719c489586990c760c0c0ae84e11b4e11348fa85030a0a135c17d829f029a296c200817c969f16f4767910a960f073496c45d18b7a3b3c2e84ae3829e05ea522ca7d160e2b3434c85dd266e205c3578a4504ea10e43018ae30ade1f6a5a5c4ed0c763b3c3279055088a129497390d10cd643ac1bc8595025646149794b458bbe38ea5a1c4a521d52ba62c787da94b7193c1f3848b0046129499f46718606461c338930b14b62d0c5a284f115d24c3c58386390f7220044098f111b622d2c59a4ae989e22ba431c87b91002204c7888db116322d2e14b8a90968f44cc2d44b45886e2e025a1c30316ba2d145a793110c722b6a59dc64f0c6a13ac25292e70cd60d7c2b792aa95af0f3c7724a5b8ce24c2c1818a5b1652268431a867310021d1478889b7039e4c1c548c4f105ea0bec185814f1f1e183c25f4a5ba30e19c4548930b0c6a2d2c52d84371705296e31a87b90fbe09dc2ee8603086e160c52d4a91a6162a441818b29139d2a4631a930b16862d4456b8a91039e4d843f3856f0b021f0459d8db719861f6c1af8b470cf24b9a4e4c5dd167919c64e4830309da40e48c38177244e27bc3388b070c724dd2338d187060613b481c89c902ee489c4ce830309da40e44f785dd09e2499c327863b167a279c82a8445094a4b9c875812b025a0de49b2931725e6055c99c933d09160bd42b7814d058619c2913c64f0c760c0c5ae8b4f11e22b6c27885dd0c721ee459e881316924cdc88e8445094a4b9c875812b025a2c3c5ad922725e52cf631b8b3c965318d43dc880110263c4498649c99652272431a830320721ee440088131e224c349bac4f1060640e43dc8813223a36c44008f1124ce05dc9ba89eb2312053c9ae8297138d4dd632784ed0c76111425292e721d604ac096837925e62802986c4f10bba1a54986868e965318d481c918716522d2e53c8ab50a4e1f9c3e084c5145d2ca64e48635060613b481c918716962bec0e78aa316524dce14b82f50616456a5a5c6350f721f7c13b85dd23f6180c9b88583039e2902569c27926e527264c889cf230e0c0c81c81771392499c56986350bba2cf259fc4ab0ce12cf627887b91002204c788869523120c2c94f4ad389da40e45698add1696073c82a92e7167e0d7c2c08eee95a718d432784ed0c764dd482a8445094a) (ReplayFast.packedGroup 6 0xc0c448836d0b8a2aac5598495088219042788b4e86db4d2c152c49513cd0a5614889bf2451054600c854515822c2431c85c502a218b41478297166e0a545d584f11edd0a5600c8545052a13ac181815d21c224f426b8503102648ec43e4151803215145608b090c721714181889115222eaa090d1370649006600c81211602151458b412180322664147862d024213ac520849108de11b408f835f02a21ccc4cd4151803226c2090c151024200644cc8297054a00644cd42a58b822ac49708b1e82a30a5400c8999052e29ec5658645054904865ac8294803326643168545003204842758151092211bc236812d140a276c1bb885510b24c5a0a8c999003205441b68297051e40e431a86730e8a0a840e78b7886db054409084eb0032266431685450b522cf45624151803218d42a28b0d14fe173c77141218032266414b8295024212545798a4f16464b84556412193320a5c14a80190c8218d40b284f316522e0c55a88ab11522ab4545844109e22b9c32f85290a561fc43f787910f463ae4372845f23123c941b6812102a113ce4cc829500321904147863502ca23244638a7f15e6173c5948afb2646110490e86610fe21fbc3c887a30fd243ec75c845f231214a4295836d1e4a041c0a8c18f02a100664cc8297053e0a74313828f0c5a22e400c8a8f147e13d427584f309221264928846f08da047c096835f0e6620b428289928e67073c85d8db689e729ac2798abd150913ce2e085270c82401c190830309e513d651f88b90a4e170427a84950e6619048038a2c8e67170497744f5947e22e44cc8297051e29145648aec89e7190432f87f11e8243fc3f78eb90f4617042bf85dd18024c3479792ff09e613d444e830f0e6529162e08b96947f22e44cc829f053a189c3168a3f148220c45414a4196b222e251fc8b9147e12545638a76947f2a3c45c8999051e28fc55e8a78947f149c31a8641148a290451f844121a90fa61f4919a951f22e44cc829d0c4e18b4181815d09c2369c26b8503165221f40968a8f092249448f24a8f82ba369c2778303151d2ca65b5899895db149c2e0864125a52a3e3208a8f0cbd2b1e3208b28951f1fbc75c92d71e49006645c8999060600640bb8ac7151d2b262e09228958f13ac2e0828f0c5a27c44dfc491137e11ba547c29f053a189c31689f1150713ac248849924a211bc23689a9025a14161bb80388033266428288b90b820a5c00c8ac7159213c49458495151e3e345414ac7803226642e0828f172d00664cc850511720a5c0b28ac7003229da563c9990a0a22e42e0829715da2d6424a8ad5158e13c47c64b598b822dfa576cb5915d914162828b6a972f18d49ad4a6b89d6149c2e08a618c6a4baa45cc29513320a3c316854511724b7c27585270b8218d496148b98a8a26e2282c30302ee13ac14b829f053a18b445c815d09ae141498f9325025a0364066803907b602e40be487d89d611cc0bf83ff10f926662a2899914c229ac58bd2f1176929ae4cc899b14d611142e08a6109d62cf2581c6530c5e2aee2978c4494d729844cc8b031576073c2e782950c8231942c28a6a96072c0c29385c1052a29844cc8641200e2c5c5188ab18b8218d40e786a91e1e1efc5584b17a00e298a581ca61052a17049454a6193322c044cc8a7b14c21904152c2a514852a9e1bc847294c326642a28b0293330c0c58b8999154e298427889a10c8218d42e781cf1f1e1aa4403830b1e1e1ea417b82a1029e185c25f4b3b823e2cea5bcd22915152d3e58e865e96530a9451f4b1d8fe21fbc3d18eb921ca12fa522c5c10396291255ec4f118010a9629385c105492a9e4db8a618b8226641818b2893e318d48a9480f8c82203a4cccb1706062c7453084eb05f605745a78999088a073c5538491157a11b496689f0954f19042e78e050a46073c22290b50cbe047c3f8936d08e5298658b889116f22a9c32085cf170612545308b969707173c5bfc6351dc52986293900714c12de631a8a7915da173c24a8ee2963b2c5c5a78891159213ac4cc84450b9e2cf2564cac9154f2ad455385c11aed2b262e78ac925c2125458e4b59892a2b225a7c891135d2cf631a81cf167a1aa258bcb170a8a16a418186351523201c3d48a90967b1efc78782a70542047c30a936b08e52cee1af8474962f151418182fb02ba27ca55ec49121d5272625190ea897b017c80c42a58b0a4a8214ac54506060a545d98ac117422eec2e28637054a18b41478297166e19243dc8813127a2eac22084bd1fce2cf249ecb37177643842779336854b0a542a28bb317422eec56085c5060622444e48baa852b15142d482a5157a2c0c14a81cf052e2a8c5984295852a15141528b03176a149c2d4863511224cac35487cf22562cc214ac545054a2af458181cf176a16a414a863506062d644488ba9127a20042768f1116fd1f3e14886490f9d0a962a289a316f2151414a85a90c6a19cc3a28b83051e0a5c5a78b3b0c6a20047889189029e110433987450606149c58b8ecb09da12f459e86490b460a945684b838a8a0a542d48b790c6a2004788935d029e46244f94b819d52073c57e4b1796762b5c58b4b7f85f6053c9b890b296f322445b5c4e102ba0c0c14f934c912305749ae46df8bba160c57b45a98b9e170456243638bba4cdc7a185a8852b15145d28a4f173a)))) (q (q (q (ReplayFast.packedGroup 6 0x5f242cc5c90ce52156053817c8dcb09e443c45c588aa134a2d2c205041e32ea2d0c2790fc5151631b90b30b923b32294cdad24e513fe38f870089fb0c5c82e44078baa139c77b43638612029c14182448057006c015806d07160f12174c01909ce0ba4248873305d212441b184070a0a0c0c14b801909ce43dc32b84fd05f5101e20389a120720db400c82e909220d8c28290390cae101c4f58529052e18d427382770a8a2c340e787e70e5a08cc04c84fe8a8b0ba4248801909ce14aa294c4910c6a2b745af81cf0d2e19ac2b786a91dde3c3c5544407a0720db41b1865720720ba424885050032101c29482971322124431a83030a8a201c3d488b905f514a655786970b41101e29482e906c640e42488505052e006427385a50b8a216431a86730ebe201c3d48441052e00641818277080d171644e8b528b4b1244295c6970a4114a62d2852a8a0b0a5c4484407864a0c2c45482f687af3b8485383d71dcd0d8e1b1903906db18d47fc4363a0720ba431a85c50a0a0d8c54d836d15190d8e282852709220064273840706c614a43728291088a2982372c8551629101e28285270c6a0064273893d0dca101c0e788c908821aa43e78ad91621101e56f8ad106db17741b64363a22a101a174c01906c60ba425080190e97139c399c69b0a411986245906d090913ee1e5921b1db90ba61748635207213ec75f44fd82e613fa27dc57f05d1101e273837b0e9611243308677080e3b9c28c43e982ba135a174c73306c618f400c84e7060640e443e82e9052e458456790f7088a24f432b812d08da0bec9288fc125e605cc80c85e909fe0fac1f48ac5161a2ef40e78b4487d318d427e899309f6073c9808ab685d321f439983630032139c1818505118e43dc222893d023e04b4095846d05d22664313829d07d2076c74a8e3109f60f3c4648afc93330d7c28290390c6a264c46492c9150e13ea4c9cafd26022baa463c5050c7a00642738303118e458456790f7088a4154096846d05d2242c96385e90bba3a6a463c3030c5a11b43a590d106f2242c993931690fb006427386970a421cce1b184a10031141659c8b5f061a14122d4c0cd01960c7a294ca8110aa2b92282cb2f158913f670d8e390b4638ea27dc9bf15490d8e4f8836289730c34192436386c61ccc2d482970c420a3c31a801909ce0c0c28285d90d121a6c27d84b909fa232422092a506d62e4458d85271fa113f65758b0d15022b5c57e44fb80321a6c14b862d09ce0c0c0ae90e109ae13f427d83e702fa4c9401180cd017114162d48297051e0064273893d0a521a6c25c8ff70a0a21f45d645058b52006449e84e70d363fdc28288c6897316a431a8ba5164a2e642938fd10bba18d43dc91fb102612e499b4529803224f42d482970c6a139c18186e50a52232422092a5100e0d7c3ca87a908be047c0bd814f097e42cc27783cd23ce19dc20348c996a62adc59592e31d9114a62d48adf161a2a042948afc8dcb16a45578af525c22c921b1c63500320d8c464893d132626645c88bad06d61b943c9930b0d5126661b188c91326006449e930b0606276c00c893d26160c0c4cc935326aa2d924edc635094e26649a98aa50d524a943df835f078615bc8d189bf8396297a4cccab717022e124c9c363119200649858ba516fa24f45cc863506064c0249ec4f91b4d232600c84e7060617648b843638e660d8c502487da6aa2dda1b1c87d0a4e23241b145058882141454e86df14b1232600c869b11222b3c273830323ce148427784a7269a44ac0a789f30c6a110425f87a50f261b941b48b150f9e2b921b1c0190b5244ac1b148c796561a6c27391e70a4213bc253933716d2204c3de8e0686c72abc59285dd0a4e1a6c273830323ce148427784a706c64cdc99c8b67102616043de92fb234521f62d486350032139c448852b10fa2eb422086a910024a943c98f1106d2117c5bb811f094e4c7c45cc4411153053c25f84ef0a3121f629385a90c6a21f454087e70f822d5a43ec8910a5616a400c84e710fa2274294c4410bba14a244ec52b112216a457e81cf04ee17745518b2b0cae22a444e8b6891530da4647489d84ee2bf40e785a90032129c454809904661cac3df91a3113a36da454c01909ce13fe28c852109fe19dc33a913f1dc121f631a8b5315be21f422084a7253a45fc44ec56f06be0f0a43ecb5326c62d0242cc6df14a514ae5a68aaf174a17742958a6690ab16042ee8af6909f1a5c416c4a90cc11cce00c869709520064330c4e70a41151653c8a2f160e15122e2d1550031169600c86970c9e12a42d0c66b0ade4d442d08a77145a17740e68b4a8b4318d4904929d252915162ee8b4a8a57072c5a5452996a245fc29d8af68a071934281450586d2160495745038d2e12cc2c7866a89eb1a5c259852089e70c34359902086db1acc8b5415189d611ba00cc01913ea00644fe836d0c4e18b40a8801909e613ac27a849123aa43ac2369251109e04b41bb931689eb40e49a5815089e70db481c8297051e054431980190a0a13cc24a9309172913ce27984f509e21104281450596d60db2281c6410c66197c84e87f10fde3d043f48eb90b4a16845a344f595e248a459044f395661714593922915f10db60a8801906060db444884f30c664d2c8ea89ef20aa4c444f144f38b8a26721b6c1510032) (ReplayFast.packedGroup 6 0x14b42da4ea189d22d1a74ac64b26bd3a1672a8db3055e3a12517cfa5145d39f631e830920f90d661ac84c907d939a687d8fa69cc700848164e47859207ca6f2cde521d538560e692ec8fa70f7c3e94a9d833a2a72663c44d14d532ce70a8cc71965385670a820303fe389a70ace150412391a199c6670665398620b841b1cf9396e03280f1049a031271dc037005e00a4010830326511cde5d882090e6d38e631e84dd0d1138ae27892729c3704140c39314968b13ac5a24ac5809a2b1270cc44521d611b402e8f029c0f125486e4defa1ee138c2508de580ba11b2267c4cf05f537062ea82f905ea18ac08c8dd10b7136de2158fda998718dc31c89ac991f36dc6478cc288e713ac2394db782da330a68ec16d02ce3472436c42310d936b60c480f70dad1ace2df8dad0f9a169c8d486070d6536b640b87e70c0a1a426cdcd9b1c6a39dc0fe8e549b37366c10582011c85366e70f82051c1d35de27484749aa748f48ef4d4d8c6e1ee269cc697095e19aa690cccf1a0533d62f790470be1333e6a981691ab12bd66868d031a1e108c0d88349073a2bd2661cd2b02ce3482647c16b1b8129be6618c8f14de15c45384cc38b1615fc2bb8a6c94e729cc56681c9151129ce0e681cb14e5323e2c1857b1771321e8e080e2976301045d84c7b808201e2632c30702f9311621384cd242530062139212976b06140d34bb3896e058a39bc73704fd2ec61048076975b1c1c0d64ba9869a10741c84ba7807a01e25d2c4e323412e8600f8035070d2e763b486ca973301440ec4b97861217544544b9581ee40da5c8c0cd1db92e164a781f9022e03740a64b8381fe3ec25c0c04f1e052dfe027813483bb42c41c88011002e07725bed02104f248fa5bcc2631fc612325b5c3a120a52d9e1a9933496bf019c03482b896b30f7c8554b5784ce07e25a9c05f200a076a5a8c05f03b52bb634b8aec967f193c59f44d38c52134c26b835b26692d3e21383e4891318b43138488969b266c24a89969697172c9774b478ba641325a2c44b08d91f1e3e38816967b0f8c2684b3988a2122a59bd0211f1636d2597c6331f992ca602f8a7e964f1a5c259866a95f7093c67a4ac180ca3f624a7cf2703ed08ee01f810702ce03bc0a98ac100f106560ca823a92931084910491f882e488248cc41d069a0e3a48ac107030a054a485c50d0316398a47dc195027923961a4839d08b60dba46dc4dd18f5234e078807a8d3f07fc34f48cb8a5a2c6a375c64f11f11b2618182f68c7f048c8d542958dd6212a0d3c0ef034e3e5c03c41438c9e1b2414a88cb0c9e195c47282911216128c82a8143123e047c4a785cd1dd50a5636486530cae189406d80d7105e018c31f88e11206128c82a91651232141c26e89490b9a0a5231fc6250cae1b2441780630c7e234c468829111b623ec63184e9023e11b424891b491f71b24417806311a623ec2e486c90cae20bc31288d300c6234414a80db01ae1374283916509224d2a46dc8d306be018c8dd88fe91a7195c06d80d7094641548b281430a0e047c57d835f11a60a4446d89151e4615ca46dc4dd0c4a172414a48d391a61bac46d46c9964e194c4418b2910a24594277883f092a177c3644b298c9e216a593c64f10b6193c8cf849122a6212a4a1c07100de22f6315862305b91a7e020869f2105220e45e8882927317043de91230386090245ec8bd127207342e392671286162c9764b2586020bd240ac5250b8e204c40a88170f7a1f2c35790ce96474b5458d4b1f8b1609d42e592fe963717542da4b1785c218b424547f58c8e1fd2588c4171d412bb63278aec913b02cc44e44f589ca13d21f4c4e107d12c362e09368961317048f44b078346321a580c3011ff903ae0758e5a95fb03a46f24ab389b62aca2e2c4e10b892bee26e9112908f0d644234af982ce3da257bc29d1a99102e033927e8813102c341840895eb154477c80be95e70ec40218078827f3a841d286e9027e0054002909485070a0c14080e295db12a43354aeb809e0202573c5bf0b922e42572c4f11e2d2b7e053906695bb014c0414ad9812a42ba56bc14909152b3e0a482dc959718b48784ac98c4e122a563c303012a0344069906526352b1607d80b895831bc435b4abd8ac618ba55bc18102fa043c8a74ab58072056417c4ab389f24332558ceb90c0a1a4a557c68d1c5511ee329847a955b398469c8e18955339a473a82211a8d29fe04b8a7e954b141c5048a9d83460bda548c0c701a60a12547c2ef05b117160ad85c49517404426a4a8784c616d2542ce311a8e089473a4a83809237ba53fc353007129e67ca800d0eed29de2d1821694d70d641f24a6784ca07d22f9c2690be529866cd8c9a9123138422a815b11224cd426b489189c2224426983e702b63bca527c0411cb9291632a89db0c5d290601f8078947f061c7a948c9919232a49188e0e945f07241084a2d8346121a502ce751c62087c73442bf857e122a4f9c3a3077233724edc29913b527ae15f862e933311e431748c9933223224edc29b007126fe13381f49343190475e46c98c821b224ccc20903fa32ea4c9cce11cee080c72a493d89d6112c01c812b08dd23267219231199d1b3603586cc918f017409a48b98e922052454c4e722e116962d28e43040e333a44ec4ed2121224627084d090fb09e49204879821e)) (q (ReplayFast.packedGroup 6 0x6146d28cfc924f249c68b82011e123402493cd0f211a343407f808f04b601a42a88423069233fc68489271a1602141cc8f870721156e2a8834908460e5a2abc55b0aad3216996912d260532061cd83a519cd31062878df29817323c6aa4bdd98160fe45ee491b8602246a5a6cb4d1345265e4ed90f092bf265c4af812313192f461fc83f11a212f365e68c5917a12a2e5458c4098ff061c0a04be38c760bbc5f14c5f80aa04da62cc0590c7a0d4c7654ab38c760bbc5f74a9192ea25fc091895c8d3f0d3434f4a8b88b22fba51ed177048d264e17790f092af18ec1778bca92ab18ec1738c4292a73d4c205894b802a0e3a491c9231c6a39540ff8ce09247248c10382011951248e707820d1975246e77e819b05e916962d28992921b377c1038c94920b08341008c96918714b48f948a7930625e40d2895c89b332cc46184d9114e32cc46184d9194d238e51e92ad14a1231632784a50cd5230e659820b041a080465c48a7840a3292452c3a519d5131e07f808487fb0ff42638c00911f0e2401b8b509117008401b8388911311148fb487382463baa00ed1ad00391aae6a98db08b0f03540688097012a2a2a2b5c6790cf62b620e9c223044235a20c6c5d520ad05e631a91fa8063175c768402f8b96456a012c56f075605e200ec03101a6031c4478025003a0a2c8d9401d904e15ac01280c701a60a14106820f00ca025c0498089003a00bc04a81d30b0e387c7128dc51c4634c470b81f5058a0b0420e834d0756039c2a48da91c420e440c682550d5521be8d28d5082d734946dd816b1aad15ae01282e50ad5161e06980c7003a00bc14281d309b115ae06880d3004a15bc18f925b012a19ec17c4025804a034406a80c701a615bc92e8c87003a00bc04a8ccd1426189c8e783312366074c41384d9840e083c1068e0c87933e0448c41db852e458204ec16b1a4d026e680853b1a1900c601880c7003a3b72018c09b00622224069801d005e025414b8efd03b602742a783c9114a230c0fa8ca4879322242a7801d005e076c018857501a600bc0fa887310de073c652409d803a00bc04a82971dfa076c89580d3018e252c46288a7039e07d44458285246e329204dc0311112034c068809b0a9e252c4ab88e3013a0f244aa85c109b20c7c34c856a89b3231463992e1114d0f2604b85b70cee15aa04ec0d301aa17c204dc0d301aa17c4069802f03f6025c660841d0126317c04a8c93196e01ac06883c91992152c4aa85b70b7617542e9862b114e246c50984d9013a026c7538cbc8ad7153c4a5856f0fb624142c3888a89b3025464980d1005a042c0a68c80879332dc2d18cc88063034c068809519da00c43138655142500c626c8923006204ec2b783c9211e15921e4c56f0ad633b4069802f1c8e0f222b5c0d501a6147a26cc097012a1364676856b0ade222406a80d301a2025c04a90110d0619e43298a9120b20e8c2b38565121a18ac65f866c8ad7025c04a856f09b6135c31286290c5a15942b483c9997e035406980970ade416433b866d111d00c62a488890ad60f244919193096e025c644834d083a024c62c8031003a0254226839721561db41c5877925023212491c88901aa03442b7850719e6248c25383a31219251e22284a109150f262b78653090211f41e48cf31247248c4a9492f82d206a2491c56f0b020f2c48643c9812e024c018801d012a464c8078ab3215619e41c5866b079224bc4a38923121a124c6a5456b8ad615bc67680d1005a053406a80d30caa0b3c28f456b8a92222404b809518fe323464484bb08420d342b580971912024c1f98c5899db33b44474fbb9f020e427c3c7751b5933ce06a80d115da141a676c56f19a2193406a80d32386147a668c0952561333604a8c6098e7025418082f898c30bfc17c4a91806200748c984df12b70e2c1e348898ade22245488cdd18e6194c069802f12b618ac14b92a892b72f3c04a862f05f614b43428c6112b531ce06980d1012a1894314862d0ad231cc04a82fc997f034c068809518e70b045094c61999a025c67685a319e6035406990589523024c06980c7003a00bc2b78c7324ba07646559191012631846668223152221bc1058cd098e71524069802f03e632fc00e8fbb199a08046398f871ee131ce666809318e63182444cfcd0ae215ec44444d9889a13627e6c88b01a6007401781f5197e08047ddc1d919552c7e2ee8b1e9c2b0c0413082fb0336038a2c2c5851c293e9e18093289f4b0c045808f8f848e3e3607e80b69edf18cc2bb87e29ed33d0c5e949bd934a26f409189629e870e9462441e9836207fc0f44aff8c8a45ec9374a7b9ffe0e52521ca4315fe072c53d4f2f80be40ec1c44f25a5d24b2c55c4f238b8e459a77cc61505413ace31d859a95c71dac3cc44599d66116431d89b90c7a27b422d89ff13160734778463192ea3eec4d9445988b23acc3188ef888b33acc248811f0cfe1a0431e91ff13ce116424a89f51f461fc43d18f0309de13e44f78ae3097d3c0e30d861f09093be632085c71f513b967ff89189dc706c40f3c24f03cd3b863618dcc9dab1dac3b14ecd9daa2462765c3ff07153b26076891907e64292763c525231d3b060798af29d7f17049554ebd9372073c4ff4eb39d663af42bf89849d7b3acc31d898a9d67160c31d858b13fd239602588e49d53) (ReplayFast.packedGroup 6 0x85467f409b80ea026c06580211dba17b210acc5700ea03bc1d38d19013606dc6808d05008201dc35a86bd0dc61ce41c98d0b042a1cd47b9439383060e4a406d1471f290e9e62b80ef00ea060c39b880d1166000c00283a6916701d440680ef030622cc03b800d22f122ce0328075030603bc4068f7f1eda33f412e819b1a1501fe06580dd245501d606580dd00ea48ac67988b300fe01d2459c0dd03e60084065807501020e6467f8d05011e07e42a481831a1e03dc20b839512a61dc412a86e91a160e4e7ca819b228d01fe03f85490726157468c8d0f0abf032c76b8d0d055233fc211834901ee0e6c35383911a161dc40cd81a30dd2451c47d8d14872707c409d8d170ef6341c1058b991a0101fe06580dd00fe07d21acccff07823b5c6898d0d1a1e31fc77a891e80eb037462b807522e607e46808d3119f63424160835880eb0e4c68b8c5700ca060c06580dd0a9215742af8d191a1e108c03a8cfb033e06646858cfd19fe097404680ef1c8a1b3c6868f7d116607cc0d78d051bb6087413a8f498512341a459c0d701a22f640f88d31059a05146928d0080eb0e4c68b855d1a32343c2118c5700ea315c06580dd03e606dc68082091a0e0a2c62b8d090412341c198835986b233fa03acd0f1a3215240c182a902821bb43ba8395072e01d40088015074f3e1c7c9439398ae03741068d011a1222cc16282c1074d026e06e81f50aba345c68781f3055215240c180cb0726026c62b83ab1ece34542108cbd19f63d241ca4f678342068c1d3ccfb042a33fa04dcd171dba3cf4028809b13090e4e68780dd03ea157468b8d13074e07cc1548549019628b47b38d15034233ec67f821518fe3b7437680530eea0e4c6864f679a1e03740f984211ece052c67d4a2d833e28b22f6cc57030606dc68080411f9217b4685819f033633fc67d914701de3dda2f6ccff1a0a09541858c57036e3f240478d01008201940c180ef00ee3db435e87390e6a341c7e885ed1a2a345c0d0821519f53f462108d0e9f93340410682091ee7345c2f68d069ecf060c06e81f503e615242ae82a91a1e345c0a083a70dda1dd41ca480d8552341412b808f01ba07cc0db8d010042060c065880d01020e64687842301ee254a406cc57101a1cde2118d0e86b3085468b8c5701de342c0c180dd00ca0d6415488b303f23404682855d1a1e34642118d530d720e9463d4359842a345c62b80ef1a160d6468082091a0e17b468c86a71a1d17b606f80cb01ba1574831828b0bda0c1482746a784ba108c6538f7286b3085468b8c5701de03740db91731a1e15242ae8d19084639148a18d0c842b315c0778d0b01ba08541ac820d1a0222cc8bb82a90a92343c1d58fc91a2a067467e8f670dda1ba43ba86bb00f200243f54359842a1a9c68c8c5701de342c0c180df01ba01945ec873705523cd4680804116ae07cc03b85490ac606bc68286b50d723c9c68782551aa61c7c85184211a2234541ac8fcd8b3a086a39bcc5701de342c68783ab1f9201f468a86b5033a1b8c7b38cfc842b315c0778d0b03060374683820f042a0aa47bc87532135085662b8d0b0646094407788b31a02085439b46a798ae03bc3538cfd033a34546858d0f1f9303bc0c183ab08421b34368c2551a091a9e7c3818318ae0234687854b08460eac35386d1041a06dc68046d1821602340c180dd0da13e1e12b8d04958303cc5604f6b8992348c1ac4f538a923f727a6c4271a291dee07f877b1db93d267a487708ef733ec67f8ecb00a634241608d0b1a1a345c1d78cff01ee019c07f8d0f082e0d243bd8f811aa634127a5c25f22ee07e46988d008e27105c3c48f812441003e0c98067055e003c7c28f930e22004c0f5400f801a003c3894f498dd20502768c6d50ea60aa484d4ecb830e062467d82cf1a153a9e2ae8d17019e032c06680c71d4e315c6d48cc89d4f157468b820d0082152472e8d0e9c8f3d2403d4e259c46389271acf4b1f9138966878cff01fe315c072813e9c47105c6874e17831633fa6f9cd091ed6340253cc7890f0a3dd453c4dc5812e00746888d171b770f546874da980da03fc0714d55831209443bb4d53811e09547c24d4b84a63412698c1ff1a4f34241628d029a4b3f048a04bb180e22f645d880771a0200ec0db804300723f046864cf39a120b1467d477b872244e42a4854f1a32340c03f89be8e4b180468b43d5941e03dc1a6806b082a024403687251a0e339c1e4877b1f0a06240c58187030a342c68a8cfb19fa025420a85fd1a32416c89d859d07aa12dc8b18cd306064262676cf4d03591c96846915f01ee10543928d1316d60f243c44ce7849a3412507c39b1a1a014c1cc8082899f17f46834215843e34120dec1bd1dfa00cc18081b7048e1a0c0c0816319fe175c10e8d050a9206bc20b80f7099e346412b821507320e6c7318d0c899f0c040db823f17b234040f88549037a06fc50785631a2e2bd42678c571a22083402090a295eb06dc11f8af5060a339c675c3311a11085610a8c930e45339e0de82f495eb06dc5c1823e924f3fcc6818af5124e3412664c6011a0d3306079807a997f062467f4cbd858a342265cc423072932de213835899670b046844ca9811e40c2653c08f1a09329607c825b04060e944364c939f020e52647c47d0742344a644cc8919fd32362fe8d189913))) (q (q (ReplayFast.packedGroup 6 0x1d42098d05049a0aae70b8f5c827b17e468b40699a1201a409e8d0680d309540478ecb01de0aa40388065002e09ac15582091a023b440db82d305aa01e41588d0d00be01a216ac071002e00ec0218d0d00d329fc03442d38d6a1d3484d42b1873e343a155cd071966342c6688ecb055201fc00b829721361d3c3a986b91ef22ec416a8cfa83bb07746a741fba0da34520eecd09027b0aa416282c119f604f468541918082157a061c20300fe3fba04dc14d08f211fc4f540699a22107468740179a1e105c67f8ca700ea005c67d809b020628fa013cfdf1a21005e00b80271a3209a408a811305f9009e00b85fd1a0e044c130811505f9005e68780171a320aac0168027001e07ec07180e50186340c0898cfd011a026c2a8842319fe0614858922e802f07ec2f88bd9001e044c08a8117002e342c0c881dd1a2215240348d0e83bb16c4158862e832307ec2f74069855600b4013800f03f6038c07280c31a06044c67e809b020610740348d150322061467f4191991e0772034c069011a064406286f31c210aae0168027001e07ec07180171a160aac68c85fd1a0e342416183310b510aae01680c31a0607ec1558d17022e04545ec85570be10ac61698a1283f7005c68580c31a0601a40898cfd011a045404d80cf082601d468781fb0bfa341c68483311dfa0a120fdcd19085610a468a8d110322046c80041eb828a315a0c7c2c319110556103807c802f044c67e8103002e07ac3798155085610a468a8e111a2105560f586f3002e01d40898cfd0186340c08b8115005a2f640fd85490aae343c68b82ab1a0a063c04d8103006a06d46548f7102aa107438784b71a223df47e683ec8557003c10282071a0e36a462b41fb8be2005a0f5c075022633f40c780c31a0601a4046809b1c46031200bc0751a32044c67e818f0186340c034808d01362f5c0fd87370daa3e147a28f811a1e15442ad8df5072e34341cc801706a20d3c0f582b105562b74684861918ae1fbc1d483ab0cb6344c68b8669140507ee3298d19022633f40c780c31a0601a40468117022a026c081803517b218bc2968d05036a07ec10d85a31a221cdc06286f302aa12dc773868d1a2907ee046809b1efa1cdc36740c3997a00cc0f9409b8136092c01981f30136030c68c825d0725030e04d824b020600cc406842b0852343c68a8d11018607ec154811b0da233ec47d8ef512311b46019809b0496030c0fd82cf0da2342a08dc3a5141e315a061c80d1a1e10a4688834d0856345404d80c3020600d400f8027005a2f642a4855d1a2e0e8c1c8876d0de24c5c708877b023633f2404c80919f5203604d824b004e00b4019800f01c6341412a8d0b03ea3a9c6f9477b8ac22af22f5c2c30496339c68383310bd51dbe21485b122dd1cd62c98a6f1a2d04f60c9813d1c6a01d403c83a51a1d04f60c98009000a010409e8d010dda45dc3ba85490fd6343a374c0691a0a023c35a87770daf32fc68543a78406234a03bc5df1a1e105c2fc8d170bc6329c1d340619a1a343c1a4841700d6025c1cc8075001e109c03b8d1919fe018407f8da91fe609846818d051a1615440c48fbb1aa5018604b842700ee34646878d0d001e2f6462b83c70dae15242a88d0322ee097c7f987ed00c2353c0fa8033006e38947b5887b19f51b5e20b80751c8901de6878d0d19fe003c21382631b52315c20b807500ee15247224077882e01ac03a90491a0a342c047818904aa01da353c0751a222f4420a843c8bdb12dc27b455f99fe102e077807884af385c1d28075084601ac12b808f018a1ddc36b86e90d6a1dd4205855f0aa2340c8bb8d4f1a020aa4020807b1e9633ec4a588fa8abf023c12b842300d601d43b7440b80d601d436b87751ea50e9e03a806b211a33fc686818b07363e0a10cc25f0512087421381831a223f7c3b68f7d1a0a095c2d18218842b095c53b41838a92060c681825f1a9e0a2c2c982e31a11060e2a48551224e346206fc40b071d01de7c286b915e501d607b8cfe801f343c03a8d03001e33ec0cf8d0b04b2060c0cc8cfd011a33fc07b8069042a315c1d284171f0a3e0406f80dd00ed08561d38214893f0e6c82843a7882e003c67d819919fa02340c180751a0601a467f80f7033e342c12c8f851f02037c06e839900ef0e546fa85490be23462007ccff01ee105c03a8d0300d2060c065813f18ae003c685819b19fa023403b83a71f0a3e041ca839901090e9e03a809b9a96340a03bccff082e03dc09f8c5700ee344c03a8d030196026a007ccff082e03dc09f8c5700ee344c03a8d0301960964007809b8a9e48b468b407799fe0e8420b80751a0601a40c180f70a2201dc3768f750eea1e343cf838f072a37d421e849f002217247c2824f1edd01de03a8d0318fe01dc04d43598a9e343a10ac0cb010905160778cfe81370abc685407f81ea33fa03bc183033e066c4068cfa80eb026c03a8c57197a01fa03ac145013633fc077819f1a1601d406580dd00ee1ad435e871f0e7208540f981af036e341468087351bb63f546834215997a026a0a2c09b01ba035c0688bd90082010c6808d0d036e07d40f98655059a0514692409b842a343c1ac807f055233fc04d8d1919f61dec68380f50d4e0e4e6598d0a86b301fc154809b1a3233ec06580dd1a1e157c2a481f500420d64040421599f6) (ReplayFast.packedGroup 6 0x1a4681800f1c46001c0028cff01ca018462b80651a120b0c685818904b2329c3bb400f801e01a4681400f9a1e001467f80e500c2315c00b83a5082e341412986cd031607ea003c07500c2315c5ec80071a060774329800f1a2611e47938fab000e349a007c00500c2315c03a80071a06077432986b501ca0324063801717b20edc0c88af31a02343479a81b7059a3492003c7850d6a0014072806118ae001c10381ff1a2e3404684800f1a260edc68282531a1e105c366818f0dad003e0028cff01ca033c0308c57002e003c5ec847908fe11f4334809b1a1e3ba468a83a5082e450c287843d1a1a0fbc353873506b614b41f34007800a33fc072806118ae40ac689847d1a1e345420b818b000e096468485eb1a1501d603081010009001e00280e500c2315c03283a5000d01a600b800f197a0532003d02900060512002cd0f1a0a001c681806118ae0014101824f082e01fc1d28ce30a92329468c811b036a01a468585f301861674391821a80d3001c68181b5011e105c0308c57074a0014127820300fe0194814841700c2315c1d28005000e340c127820300d2079438b8f5f0d6a0e9c004907a80d3064c03a4007800a001c1338c8c804f06dc8a14007800a09ac0038cc91a2d001e00280070aba3232003cd0f000a09ac00784cf056247e2002cd071a0a343c09e806118ae001c6888fdf0ee63d1403480051a06094c6658027102201d61548c8919f500160348005001e01c412f912b190d01a60038d111a1e01a47d88d0280d304f40308c571fbe1db47be81b504a620443738d190dae08541308f58800f343c20b806118ae0e9403a813d00ca001c682828b04c2342c36b8c931aa5001e002800f012e3fcc6818d0f027a001c68c826301c601bc67d8d05004f105c0308c5700ea019468483311a161b5c1578d530e22332a003c41700c2315c1d28075027a019412d8d09066233fc68581891a0a1ba46a98f811fae0e42002cd0f01c2001c1458413027a018462b80051a0633fc07780691a3210ac21480271a2a34447c080911cde33ac685406980c2315c12d8d090662341436b825710220b52013c06118ae10a401340059fd21a1c34180051a2e28f42ae80691a3102fe79a824680d3001468b806118ae08640aa40079a1e0384003828901c2018462b800f017e0a2c11b8d051a0207fc6818d09066233fc68580691a9e06f47d540bf81c20a2c5ec80be800f04f4687806118ae2f6400390630dce10a46888fdf0eea1afc0a280411a0208dc05f40079a1e018462b8d19000e344421381559a2a095c68240bf866e3422003c4131a1e04f40308c57074a01d400386a11a3202fc68180051a2e0f3410c842c828b0e94660413d82aa1b9c68c813d028a340a0aac13d1a06060c83181548307343c002813d1a0608742a48d170aa2105c0c18d1903d2341215ecee500f507a668a807500c2315c032808f04a606d46758d0b032e17a436a859d1fc907460ff81b1008233040e8870b0d79055668c81458aa2343a09ec549000a345c682813d1a32343c0308c5704ae060c68a413d84be418c1458305147a17542f4400580c2315c002854907aa0d64002401d83d2010472340059a12001400e80d91f8500760308c5700e2340c103806f028a33ec685819324ed001600e806118ae005c0078bd9000a081c1068d031a0234247f98f35036e0b1c20982bd028a34946868e451a1d0016002856f027a159c09e8005003a15bc0078ff31a1e2d740308c570756007400b8bd900ea05546808f35036e19546928d0d0556010c3ba86bf198104f60308c57027a0f560ee8d0283d73c9c0fa415580c2315c1d580410826427a09ec0051a32018462b825b03d6343c21183ab19c5001600e806118ae003c13180e300ea0ee42148d0f1a223f7c3ba86bf000a055485180411a0245dc09e8d0282ab018462b8207041a340c8bb8d00800b00740308c57085234446878fdf0eea1afc2158d15077201d409e8d030ac601e40308c57002e2f640028043008234346808f35036e349415482cd101104f6030815518ad01861ea854907da018409e8d0680c3018439243d580c2345c1ea8d0f00c2345c2ad8d030a9e332409ecd0f027a34640308d17003a33fc036800f04c60e4c0718d1100ea105c1d1842b069a34541c8850f1f021e2421e915f0abf014c76e455b827a34640308d1704ce26fc1f68af50c023d221f6c0611a2e0f5607f8cc885ab3d34688413d80c204f2169c1b7173101866878cff05aa33ec03a80611a0e339c03b8d130782105c0c383d505a6254a1eac0611a0e339c16a8cfb082e33fc0c3807500ee344c1e0801101be0b4e1cd8add1a1901de20b8187074201dc008895280ef0e84169406199fe371403b80611a3101de67f800f0726156a030c4c7211a33fc687807707aa34540308d1085ab33fc00782d51a0e423407f8dc50abe0e4c1f68d191a2a11f42138d1300c2249c80d8d008abf33fc2adcdbb1a210fb616a8d0719fe371400783931a320b5403b8d06872710a41318da885ab343c16a8d0d069f014c82042d586920e6c20b8d0919fe005c007814d1e7e0aa4685838f0ee21d4484d42d3830e037a155c4170736403208dcd0f1a06093c0358075082617f468c84290856344468a8091069a046c15542b19a3210a4688842b1a2a046c1a6809100d6)) (q (ReplayFast.packedGroup 6 0x1b4647484a711d201bc8b28cd509de2dcc47c8aed0d2e2ba42b7887711ea1b444784b738dd245a447a46e980e2491c85c856f0dd1296602e934294ab3bf417c862b052e068c7bd8b1a948718d489a48a596e62294678480990120a8c30b910890df3c94521416b90de05ac0b681671a3528f651e858d14aa160c52c4a6b843e34ca4a9c3010491037e4a9801101bd1326264842714d5156e2c5855a8d6717743594a5f94be160c5c64c75882a0fcc21e8fb70145319622a84530071315e74d85fd1ce9294e2eb8eda947328e413b8a5297b3136c8834403880642a25ebc11b08522c6a5e0c05703b12ef62ea85350b692ec61808fe085fb18e4091926c837b06f417e4afb874a2bea2d3c3f707e2169a5d3c63d20c12e7617f82f49733014c1c541d383a600122ddd31705f5035606a83e109aa135c82d86290b752e0e77a824296eb023c1268f8496bb24147fd891896af160c23b4b51a0f24662584c9a91362124c4d64af98c6a3afa57ac645250d2bce3198bc095bf128c0994abd93b600e429a8e04956b190c2be865c954f38c473a81fd1ca126660768998954b10a41f24a7787660e7463a4a3f83ea097c11f4a3d8afe2952507c035004604da4f6c5c708ed27ae4f58704932f034c4ed899693d73dd412149978cae3d944cb499987e61054356496f8b124c724a3c9ed12e2048c4dc492f8942441212cc5c904b119b62ca866c924f171c2df89fc84b3171c4f1425584b20954720477b828649423b7c1850ef51c462a187108477061411d42cd80860b321adc35b0edd01de07b8076914b0e8c45248898c7a222248ac3011b8124360478e5a8fff00cc3ff490b860e2b7a482c41d24d51d461dc875089cf1a6c273449f882e127a1c9c097072523f62748aa691f7024c7fa48b383762d42448c0e7174d21ee0b38914904311146f747e587361f92408c0ef15f120362138aa4901318dc39f47ff803e22423e7c6390f9d1fb62e788fc8fa313ac8f247c780b63c6a3bdc0e9125d1d4e02c835307fe0e1a3a8c041041a3302197c32f066a1a223a7c4cd1dcd18963128ce88307060c1d08c808307060c1d683b719c9060e0c18ea28e9b04b40958aba8e6f0efc6e3473584ca07e2392c96f139d1c8e1b584951cd11c6625281a11e511c4601880188e1f175c90093168e1713ac2d5432b8bfa0caa378c58f23a11ba62ed85288d57069435546e78996122a36bc1f103811b565c18e7e8da3191c366c5df102a4472363d1590cb91a9e329916c8a37194c222848489cf139c28d46a18bee0c92349c5d721951a362928e948cb7172c354422b8b9608aa311c1bb1f710b3e2ee85df1779067e0cf82cf1e9d093e13a824e8c3318ec3278cc70c5d17ce274846c86b311a41ac45ef80ba40f22f5c4a109f214622d8c48b021a19822d1c5df20421f1c2a94563839a4a3c26242db85b60b7413281ea8ab709e473b45518c6e43620d0c44521d611b402e8387006a0d5c242848b034205344108e048a87174c76745418c8a133e3198fa888ff1c643ac8211064a077c92a4477839a103a216c44d21c5104e024836f173a0282207c6390fce19cc3e087451df215021f6c81b0d250f562ee87d0855b0ab431e867d07da104c23f83070302043c1ea842d1412231c207442d8cea18f433e8ff706b210421eac2ad0cfa09a41f6841308fe0c1c0c0842b07aa282482c43d58c7a19f4134842b09f210b482c42ad855a0f541f6841308fe05741798cd30d364124329902308ee18ba156c47f0a860ab42b7830b0bb6133a156c0c9060e0fb482692670d2e0ab42ea90631e260d122a1d04904d210ac038865319e911fe1f684131b5e0c0c0ae81590302334c32b847f003601bc4a38134899f375c42d447fa0920f546d78657052e11fc33e90230c5e0fb4209815d19a611fc33b847788ee148223fc3ed082605746d7842b060606040ac82971b6e14b470285b9085a231c208413f882e04fa23cc187035110b68ba83e488270c0c0be43ed89c2139c66943d5834609a482d809520ca31948ce84e11f3106460c885371e1a482a1d5c55d16ad0d6602e917507110cf604c822115590b664b689e9024626d216ad3371f162c22060c69b23e902f624d87990f361dac382838f018202f40d442cd8766242c7cb840a858f2e547a390248587043c0b142b380aa02da158cb750ffd0abe2e9927083cb07340f282a684b7096c1578c9903fe37aa157c20903fa325a12dcde1192a080c6ef4257809203a40b486c702a5094e0288082849f160c2e585df1916367211bc5d504530c04123421b8c723b4a100c21b040224342878e13040e32c2100c905041a08042878cc48437086c6f4850f1c79086e10d81ff1be2143c72f421b9946143c67b421987020aca0fdc52d004600842b681f301c2348a0f4c679082107968d7854283bb171c2c241bda51a0bd20c8c035004604ba03ac0751a8634d410f8d3e831f26fc2da418399020ec467741558c76194434c925d1e3e4a6416d833d0fda26620a2c2291f220a8209ec73f25ed046e2ea85b8820300e429a80c387be41a204dc62b0c460b6203fc307068101d603a8e650446389a03ac22504423872034c0f720e9018602c8a7e802f17a42f884290b71001e0498303015e2ad2002ce23000e33ec00280e500c2315c67f813f1a1d003e25582ee800f) (ReplayFast.packedGroup 6 0x33841d88e8c93e727cc6544ca7994e49a2658c3b707423372654cce1074a3a42653d261252d299e1d88dfa85bb299c16e453f8c6e1f9c3e083690a7e184c8bf4ca589c612cc22289c90c9e16c264cd13d107e20a2423c65d0fe6211a230c61308c1325e0498246939f481465d49c7992a271c64a89970c8a273c32e87ef0ff63ae43af916b097217dc5974c95932e16fc5974c93852214549434c8f8b7e1ee24fbc9f7086e27923ffc7ff02ba4d32646d1ff1ab9322e90291f10301150681c85409913080c6fb4a75a55a238c0e58a74990f03dc70d4bd9a506258224ac96b23d6273206dc49501b51896276862490ab0c1442a4b6b89522f62366c6470d9929e607b8b6a8da703dc369413f81de04fa15bc301056d1ffe01a87fe91fb112447e415585c60552423c6350d511c6601a88468e1f193c38c42f185e21c3a033c06714f120ce0498832902b160c40a46cd8b061b3219ec26b0679320607a8d5480d3062c034401d83fe007263fc3b91e8531ce2ea8fa496d7105c5b546d383161b4a417cc73105d1fa698d87e898db3a341cd8e9098cb02c402e841093bf0da41b389de98b7194c22284a30cc105fe1af817e978319dc33d8240851b08d414649018d3624025d3c4e316c52dce0cd8f7a953b19143218b3282bf057c5b984d50c5a2a725b9c15f09ad02766908d1d013a36f25b7c4eb16c7194c251844516c316c44e44b47806a113c3304b458996121a481c2ff12052af655e824090e70a444394b3d8bae2e9a594c515177d220e31e8882804b00941d183af19c92c8e3208690962f04cc0024497892e279a581c0fd05652b5e2288ad6801f003c26841f583ea097c120432d865a40ba57ac14905c12b5e32b8ad6957b491412242a5854a27d255dc3770ef529fe26d868894ab29f455592531571183e25184fa863b111418e451b8946146a18ec4a308e10c6e18d831d01c5170e2e1860f16dd29161208bc10489170e30785c316c128360a4812e93b72084250838724c9265e2bf858b1309250e2c58a68927b162c506492f86022c8a41dc44f1075241e1988b00920713f43f4490189c624ba47fc4a124c923e627190c891eb139429048f18d3601fa461c1c3118523a64ee89d90afe2764470c5c7165d05fe276817e8bcb17942f380e291a318d48c745798af23672467c7bb0f6a2c32461c35f1e45220e222883a8897112c237428382ae0a0a43bc4bb16b921d66a4803d01ce3ed2436c099085d0de6184837890b7402c12048519dd2450a007c00f18c9212e0078abc8f8f003c3e340d5801e0352421c00f132d16ee00785ba8e9b003c3a6470f801e1c3a41fc00f157520ee0078b02800f003c0034061801e018241cc00f165120ce0078e14905f003c7d34829801e2912412c00f212520760078b448fd3003c9944283801e0a0a3e8c00f14fd13f600784fc8ef7003c49e4723801e276a38ac00f262d1ba600792f28dcb003c3e846d1801e316a357c00f20b5038e00780e28073003c01c444b801e112a331c36b13a5197e3548f0f2356047c89446258d26150c174460f8b9a17045b145398b0627b228fc5d72361036e1b580db0c1a183c8dc871482ff0c24059889d02fe0f3497c447f860e13b45a343798bae02cc12342bb8602295215bd2d502350a16215901084e7174c1ef80c30b6e14b482441dd801e319459e80388203003c1c38b5902c204020ebc62f01b3003c80a40c98baa1a22031c3790be5003e03180c9095245942778aed0ade003c45f82e3107220cc41285030c922144366884a8193499c031407186920dba031c063104901be0fe8bc480db078c2bd881c80c7212c42d81dd105d00ae6bc8c6d03fe35a2014c4b31e3d006e26e90f4801f20e415b82bb061600ac15b884b00c620e4412800f01b20324038806f00da006c0148829050a075c13981cb09b2383433486630b1e2c5c91c42bb856e212c0318839104a003c06c80c900e201bc036801b0052147c414828503ae09cc0e584d91c1a38842b786630b1e214491c8db505761ef423f451f856e20e4015c06f060212ac480864f0916499c34b8ec300550b5e20b838e856f0bbc031429585222bd20a1c3090166175c12440db8b9a1c8a031c83900c6036c42d883f028612b482a926524ea20ec1af829510a1050e06d883f1072128c3bd40db905e20e41cc8063001e147c0a1888310b60adc06d84ef0c82197c3f78eb905ad036e31b806f01b6123c419843f089a19141488eb510861fc470387b90fd214e4425451f894e147a2bbc18b03510b5e038806f101e36c418582d68a3f01c4037885b22ca335427786e910a215dc942830b061a0b5e16b883281b701c4037862521e5035e23488c680c701c403780630c4a250c95a406381b6035c28f856f001e018c47f85c70da245ac40b86af0dca180a368c0710bb6177c2ee89031186241a06dd24b01af147c2c780d901b617c4064828b01ae238443a85df119e39e206bc00f0a3e163c06c80d7063e036c2f880c905160e64186807100da39c47438e8319b2392413c827104fa21b228fcb3f01b2035c18f806311fe147c03188d1120615c4368451f81b60364038864d0a3d003e06c80c9003600a443b828b03b2003c038806d11911bae29293328da301c40378e84801f1b44375800f11d11bae037916519aa13bc9268b730dd5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4722b9c6430dd615ca0e9c1d31a11327e0109070952b2a546514b07960e0e941d08ca0960f327c1db8e08952b0e8c1dc8c9e855b2c1c1564a2f82d2352245cc1d513463042387c4eb0e1d1efe32482b511723c5a29ec7910e7a14f46a6472b8af609d40f18a2f25ed08ae0e6822b0e563c3c3df93030c2a1312528cd9d14a209d454a4ca399d2328a6e2c9f313b920e63178ee9023220e253ac0ef00f921e63628f81055615242c947c7821a3f043e341e98cee07a20c0c8790301238e53a88e315b6072454a42478cf619dc12382869b83017c02c82469b7b265c59746718b8e19c26a5cd4b1dd9349e6938cc69b773bf4315811a850b0f7c142862920d115d631c926c8aab15d4292855483db398c8a1418f83da063a4a5c41507e2202a210c6e30ed610844a58238932309d413c899092db270418689ca81c303847f1496392da258a671c01f19c536e67a88d1901092dfe00f829b209521e643c8b7e9a0b0f0468249a39d7a268a6dbc67922f936d64cb8dd69b53177c16c466da38a19b26cec27904ee28ca6ccc97304ee25e21aec44f06ba123c21385068a3f137c28f4acf8cae2b3a2d1c6470b451f4e3e98dc69b2f0a6c84444ad89c612b26c3c5cb1501331e2e5918126912b2e5438cc694a72b2c24548d18b9e294a467c5dd119d184e8bf861311a128de4db81cd136e073c51b41d3800a074c1128d869afb25f41b5897e998333044b981cd13192b3e14d8ace9af3365c9314155852e0c5417f815487d748341f546858cee1a141a24a5989d604b452c84728ef704b41bf84728703018c3bd8381025a11d26b6d03f070e11c2687c5c71a1d355614b8b249983073c9b34a53839e18d46aa481d9daa01c232ac4eb0caa2724251812d0e9a15a40f8881c8daf02b436b437d81620df45294abb9dda26da40ecabb10390e261c48cc114b5359e27680af20891f4e059830909da44a43e9817c82bf0c0c142862902bd077627085c503b90dd61ee83750a660d726aac6a923da33fa6a5c1c306f11f4e08788c687d3350c3e3428385062ec2157c5e522990a161ef83e882bf13b41ef82af0fa605740af82849a8700dc8374cfb86c613f2393c15d0e4e4382503cfc5140e05ea080c8fd088e006c10c810090670c04580823719a2024c05887150fd233ec4194d17854e0a3c0e18d169a7f08dc68b80b10e2934d629680c28157175c2728db91dee188430e80aa9a671d847f84d318bb6232a139c3df04e60ada055cb2517ae02ac27e4d278bb6453218fc8cb0bce0c7a307c29d0c1d148629082469a0f23fc6838e049a2f2c947908b008a7b048c153853d1dfd31ce4cb88e08463072c1184afb8bbe1a32423c633108e18348c749df93c6279c1b289d88cc7277c331468d8aea1a32307c535038111261018afa853314c414c40638892018a26ac0cf0c1d077626a81dc84e709cc2164afb882e2bea06ac0cf01a90bc604a82f084af061412b483381fa20ca4f0c99713c11ffe27087fe9217175458082371216024c056828309fa2f5c31580d902b23bf24f0c259165d246e6398d1713c2007c011801b1a4e18ac48d8efc9a4f046c5eb83e49a4b17349594d218c7a3482141c2b718c224bc21482829a4717742d34d218baa153268ec57f0b1628ca26ac095012e135268dc3072465003e3e8800e90b7216c0fa4c7581da31d2290c055166d12b625685208daf13ac096818085330a6436b4cf399e620ea0f6c1ed19911f7632b933121e118fe09187dd0c7d346607f8248953f17242e58a9e992719146494cd99d060e9466c4d1798e6345602c823690b707b442d4c718d3629fa54dcd7d18e207fc6b64a39953628e2689c093018e034c8c84bbb9ea23c241224bab886e25f254dc27915352e365c68bab079e2eea467c8cf24f9246e48d8162851b3ba483f405780ae0a3254dc275153534462e585c71465343e2c0853e9a1b172c9a246718ce21aa2685c5b50b6e14cc1f249e198e6015411b49d393c2274a684c1d31acd341e29190d29a0b0efc236481f8a5a207a681c6351d8d32765a09197162931f664e83b118f934065bb8b65079e2da218fc2f5063e275617a819b05f527462348d0092e327444b8466393aa198c4ec4d01941e33022d7c5350b5d33f62e585c7133916be2d78cc487c70574270845307c6135a67dc0e1237d2e8e2ee8ba299a314cc67d45f1819a033c2f845af8bd203642d780d319f92cde7c7824094073ac466849f994062cdc4ff49d193f206944e84cff8c6a480a533ca67193533f62998cc51de617c267dc3dd20d133de949883a99eb172c2e485c7154133ce316848e99e33abc1d28cf899df0b3c74f4c5d8bd2295c74f409d813a3172675c6530b6133a61d28e0a99cf14b441d496d83c625b241dc47b107600e25e8cbd122be3662672c52d111131ae63481fd18d5338e01a838894bb10e421a8a5c99a32d9421b8b6c93a7274c21b89d6813b05ac0ff809c996332c467149e1887210d44f0454f99a232ea2a6c4e31ded152e2a5854d0a9e3a4a2a5ce4d0a96395a671ce8f074a337a668c3a51c99332600b85b4998f331424680170a663bca662c5b50b6e025c06c43419f56452c1a04cc180ba0e2265fc383194d32f60748f549967383c69b82231c8132a601f803d0009229607781ac804b009445243af99520ee41d78cda9953) (ReplayFast.packedGroup 6 0x1c2c76b84828abf01c41108e4d20aa0e64728845700020acc69b83c31c960efc241ccbb16221e741fb849a8787127c02483f91039088603883cb00e208841e143f78a2237b2038c4a300e10bce7808cba80e301c425282f280e311a472583e908ae00045758cbb008601c476043e987363932179c4691c96124408f83f907ee34dc9028cbb076226a481989dc855b2b8c24e40719c9a1adc3b280708527231c725426d894204ca110c0010abd05a61f9887682230fcc76640ffa31a0fa2075c10d01ad031e10e8c74814b1ebc3b1407380023b72027c10d01ae476a000c0011a6e03ec65d80fd1c8603ac7298ded1b3a039472080650316143c20c890d16ea1c1c35c81ad04f229d2000c0eb1ca637b428784191b3a03940458073087a1e1c3c2878b0d861c1c02786d301420004023803d00d2383c65d8f091c8609b4052404f818e35ec6f6804f019605940b482ac80e70fe40398e4a818f03ac7298ded0a1e10646ce80e5008a05b42408e4b00e60a4c0504073809e033c1f783f32426393a027c4b70906013c6e580731a6e05a46f6407381d6031c25b804f11b6372c24181651bda059c6bd811118bd013e0758e530832031c1798e49032e39040278d3701f603f465d8e431bda243428783230e0e2292027c0c705e6392472080eb1ca6065c20c80e5009e390c07f8cbb00ca37d46a9404f818e120c0b28e41011e0bcc724825501d6394c0cb826b044201cc65d8ded02da35ec0278f0480e703ac7298419018e18ac313862d1b3a039460d807300ca00f456089990d5a232472783f91072392a241cded01d6394c20c80e50a1e062c27b87550e1206a2240c3f905262a0a209c06b1c9906ae1de91f081d703ac72581ab19763b0435a82cb8ed6127c72641ab9c9a03ac72580fb1a6e01241fc849f0eda1de4361841281d712040758e511e7a32ec0988dec81d703ac24880c70c4e18b424580c70c4e18b416581150cc103ae6f68e49035632ec07f833b01d60d5679e8e5081d706ac65d80ff1c860c8c128818901d634dc288808b106a32f20d5c18901d634dc0458d9d01ca019401e840b0d6a09543bb40eb9b3a039407d80fd1976390c6f68323031204c47288ea501d6000c07841319bde3932075c5111fda102a063cd9d01ca03ac7288131197606ac69b80fd1c8637b42888481018e0d542058e490d760c8c0c48bac8903105c7264355835634dc3868e4b00b203ac7288131197637b428880fd1c8617b46ce80e51836031c20586bf0bfa18043c68e571caa10f482483ef06aa155a063c70d1c9637b40988cbb0bda031c60d803f008235ec7078e4d027e36ac24184810f8d03c60328189190203c2386c1ab1a1234da202c4151c9d06ae6f68131197600f40758e510bda3674288840b0d6e1aec35f86c30e0e1e343b78dcb0356392c20283ef07e63112202cd9d01ca032c6e680a1087a35ec20a8404835704c465d80eb1ca200f46ce840b0d7e1e3435b86c30a2217b406583f91506252c6e68dda82a7393c25b84151a662fe2098ce4d01f634dc0458ded01fe390c0758e510bda03940638c1b0262392c029870d07de0fcc727835309922d9c6008643096e372c0b481850356054c081810b03ae120c6d541ab882e01ac28886f30dde0314380827103551c3620b8ded01d639442f68d9d14f21e243c38f810ef21b0c813841381f634dc6f68dcd1af6039406580a1120a05940b484b7055b0b0c6e541319bda03ec69b83f90e2629e2075c5ed1c9a37dc69b8df11c1a392c07f8e431bbe01ac20b83f901d639246ce80e50262334c28482579c1610f2075cded01fe390c0458c810d8218040758e5482630fe41a4841700d6367425b81311b9613345ae8e4e826301241fc8ded01fe390c6ce80e502d21c3412b841304a2040c08384571c9235ec156804f0261383679e8df19c9a37c42f64e099c121b12705c7891c133e0424f4e079b9631166228e4e920b03940658dcd014224146ed4df78bda393407d8df1997637b46f7c47d027e36aa684c0fb197639346ce80e5008601e435a87af8ed6127a2f6ce530bda143c6f645ed9ca639346f88d371bda022c03584191b3a03940c585ed00d23e143c28df5087a32ec1f783f307f203fc7278e4b1c86014c3008e55077e34222f6c5ed197603fc6f745ed831610646ce80e5019e37d43c487af087a0fbc1f983f91c9e392c2f692129beb367435c88909be73e0465c4df19c9a394c6f6818b01fa390c035841901ca37c435c8b751c8137c66f6818b01fa390c035841901ca39045ba8df31f0237c26f9cded01f632ec6ce8009081537c66ce8419071d37be721824d1c8137ae0b48dca9bd30e847264ddf8bfa395a6edcd7b080b10147274d9d8732153c726839b15ba392a684c353070d03ae0758f071c1d33a61d48e4c880b05940b48dcb021e10125f9c635222d03c638080f10a2209e40d64bb997e61a222bcc275039615e222ac15d19d1056e0ad845516b12c2e2df918a8e471c8c16f4a71977229c45854ce98576369a2dbccd3101a16da55ec3cf0d65202631c821b0ce609ac3a29129203e050a178c63710110ade1828b25125e0adc66882f90852123417845f1860a175449782b7085217c42468abc99471754592862b199111863ca846094e314e453846eba3fe31cc4a34643899a2d3a08ec6290c56)) (q (ReplayFast.packedGroup 6 0x142c03c86b50d761e7403b803d2292392a03bc76b1c9e10a47268e570bbe32e201ece510a1632ec1db8419001235ec01f80790d7e1e3421e83ef242612dc8808383197639441db80091af600fc03c86b50f5a1dac28584191c9a0f2c2b782d7072a13dc1a881970b45005600a854f002a32ec07580091af6021c0838dcb008a01dc1f783f31c9e0d4c321803c802b03ac00a805f001235ec04381051b56041c6e58199008a000480e8e5501020e641de8ded1ca214442fc86011cae390c1c982631c9e031c1444015813232cc07680091af6011404f86c51f02035c72a80eb0142014c04381071b96025400a800101020e641de8ded1ca239342888ebb082e0e440c4818b0a9639243578e5281af028407580011dad02860508cbb0a9e2012043c0091af6011407580d71ca237a40438cbb11221adc36d812708ae201410e807707de2d4c050c0991965021e07580d71ca2021c6f480091af6011405083ef01e2049c36c86e10dde1e7c0858e530a16126a085c353001235ec3218c011b9612dc43d8dec81e3021c075835301420fbc22b8b988143393406b8e5101da00246bd804501421b2c3c68a791bd9021e06b8e5101d600246bd80450002393c1f980f11976042c1cc8086821700246bd80451c9e3b2472640f1876e01da06bc0d701d7392c7268e091505039e07383ff000242a40048c7707fe0d4c02c838a81cf0ffc02c83532262274c02c83ff06a6128c1c540d781ae0e641de8e4d01d632ea06bc0d701ce32ea06bc0d71c9a03ae2418dab08fa00f67298ded001235ec0b6850f0079039e000808681af39341d083550a9d01f613182691c86392407a9002809f25249a3902480933b047e7894a8013013c024800911fe04ca039c0430815013e726804f1ca2012400083a100e61e2435c807d1c9e035c69b889105e5035e1ff82b280e7393403980d7009e39441d0841700ba002428480e7197603cc21e83ef0715039e0008f0081af0124507407d809e39441d083c880e739340278e510742105c02480090a120004039835300c6393c8548d3701da0442039c4571c9a013c72883a1082e0024284849b0f321e6c3b587891232393c28c84f9084e2d3c90a83ef1a6e03b421e404f801209b4024c0090a1205940248d3700aa05cc6f68dcb030a013c72580f703521c1435c8ec100e632ea027c0491a6e37b40b98dcb030a02340b280090a1203dc0d487050e121ae43c68e4d00d6105c7ab804f1976153c53a8c7b00e209bc70780571c85013e72684171bda0024284816501ee00040d58e510742013a038c3ef07fe101421e40498012059428480491c9601c465d8ded00fa372c087803d076e035c728403d81ce224401e86bb1ca61c1c2bb407d9bda01c465d80090a121dbc38286b90a9e2242038cded0012012472580ed000206ac72881650a1239341d08417009f013c3ea8daa809f061c23c80710e01012603e81650012142400080491b56013c5758e4d0732105c240404f86be05942848cbb1bda11e438286b923ba2242024c0491ca200240b28509000211f472987d5197637b40c581a90e0a1ae40278890809303ac6d581651c9a0e741fc8049000201dc3ea8cba81d703ac3b8891f1c9903ae0b280090a121c1c23c8dec80fb03a46f640779122039c7df40678496038a004c0eb1ca20fdc0338e4b01d639440d38399000237b407b8009077e1f547268e551b56105c03b8187049601c438092570c020c845b88e4280e31dac371838f002a3e52004cded00e2394c0338e4b00ba03ac72881a7073232ec09d8009021634da004c0f70002024c15983ef07fe393c0488415087a1e243c386b90ef2102c03e8c7b0012383c1e98f8923b2390c35780f11c9104ee65d8ded00e2394c0338e4b034e0e640b2803d027634da01ec0f7007a224435b86bb0d861c1c05091510ede0fbc703413b82ca32ec0758e5102e6372c0c28b950e0e2c44726407180e204ec6d5810d00ce0a4a09dc0eb027604c62778486821701c46298deb12d1019e0758e51034e0e6400081531ca6142c20c8ded00ce36ac3ea8cbb1d820b3435f81650f1a04c44054067831603dc20c850b044213dc25b80671b96042c1218ead0dda05943c681310879019e08783e90262058c21e819b0f12019c7248f75061e05021f4c16502e6120469b422181ee1ec43aa878b0e1210f41f4847882a737b41af80eb034e00040a98dab0faa0f120a9c0eb1ca2144407b81a7073210c409882211b96043c0ce8dd102a6058a110c2211c9910c60c380eb1ca205945ca87030d862a0c69b817313d6372a1f4c16502610a2e72a8cbb1f021ae4448807900fa34dc00485a512461fac2a582631f5903ae00080eb05e508865c1849e81d703ac110413180020fbc1fc82b31a6d03ae0758e4b1d821aec3838ded01ee05946ee8d3702e6372c0c281a90a1e04c472940eb9bda0a2c0758daa8517069c72683bd027e32ea0d3cded034e08860388132834f00045758cbb0442392c0b281a71bba34da0d3c3e902ca000402a81731b9602340c2808101ee000465d806500863b040d386b50d760c8438381a908621ddc12582710516390a110c22100e2338a110c8c700e301c472882210abe275c03883f71ca1157e00083ad076e392c65d805d0101120e09f8dec844308841cc80711ca2115c0008e4d0abe) (ReplayFast.packedGroup 6 0xc2c1868d551349029605589a5061a02944d340aba256027c4d340a589be174c92c80a18c6226e204fd0e9013e1d740af827317b207844c6409fa1d211345ac814f07be174c418809f02b60f7c2e9842f015e0364061409f8dfa2f644b0886d02dd021e6ba8d8503fe31e2038c0710b8e26ca038c92719fa171c12c8087092e0a9405589cd00e20df44ec407199a20c043f4830b00e1021e4938cfd0b8e09644f38f2d023e47fc13990d713de1fc422087910f4605fc22e4071932e01c203ec0ad048901e6272917080ef2bbc5cd853914c501ce2df87e280e336d47d187fb0ebe1a82035c639027901a61869304809f01a4026804f11c101a652881d5050e0bbc70f8057933a26cc0e48984809f265c026c28703aa28e44d182ef1c3d01262078aba807b18b450980191d6d004e4149210801f003c0098cf9041238fa009c20f041632d2007ce8119ae0834714400b81a2067408e8038801325cc0178978800337b40438d37007a000403289ce8003004c07b800b1c9e107c0c58091000200247c24001809a36ac0008009807a021c69b8e4d001248142a7400980160f247274001810e34dc0248e4b00b2024c009850f01ee062c277800b001235ec0008705035206b40b2816704e202d42018dcb1c8608d40899163001e4894268404d8496004c28780f7031600040268e43009e3dd43828cec809f002411e8d7a809b00246bd81050026143c07b818b04e206b43828f750471012601e80871a6e004c287800b1c9e01244e7403d9c9a0e640438d370026143c07b818b0016393c000834d009e392c0268e5105ae1dc47c087070f1200f45ca404f8016393c1a680130a1e03dc20f83f1087a1e247c082d6809b0e640438d370026143c07b818b00020ef41dd828b0e0a1e2401e81a880972c4c1e840138016393c009841d1c99004e0278e4901ee104c12a8012802b1da437040139ca6004c72b842b009e39240c480151ca2002c7278091001235ec00087770e02021c69b80930096059c6e5819d01c6098c72183230a2206b2025c1890016393c04887770e022e52009c013010e34da009c0151ca2004c674804c8027004c725804f1c92097400a8e511c9a01ac0c4800b1c9e024400080f70a2236b47ab878d007b059403890a88027104c0058e4f01220054728804f1c92062412e8057197600246bd8013007a34dc07483f51dc21b3a009c0151ca2013c72480f70016393c048818904ba015c65d834b001235ec22d804b1f0a1b3c36e87671efa0dbc1f783f51a6e320c5628165043a409400982151c81015e03283b301de3ce4039404f802a3944729800b1c9e00246bd8001010e03dc2888d3701261abc72b804f197600fc02483b70816392c35a86bf0bfa016438f878d1c8601c405c8057043a3904707806783660852027c0151ca2002c72780091af639340278e4b07e2019c034404f8002394c0438d3701261abc72b85f91caa0efc027406987e22392027c08700d10056729804f002a021c2a78069a40a34da00ace531c9a002c7278009002a35ea027ce4d0016393c0048d7b0732005623e8919009e36aa005c00b002a34da026ccbb007b0e64902400b9c9a00246bd8ded0016372c0b38185020e0234034804d007a0fbc03b8e4b012e000460c80790496038c0d182551c9101e61cd8417069201ac07b804b0eee3e1435186d90ec63e0409283710556071c338400b80d2013403b8e4b0736105c6f680f70016025c000819d01c6092c23e8dab030e037a034c03d00ee392c1cd84171bda03dc1f78e530a1e095a026c03d00ee392c1cd84171bda03dc1f780091af6109c1ec8e53009a062c28781a9087a05940b387851b9610848b18daa807b37b403b8e4b001600246bd803d08fa39346d5841707364144027cef5047900f66f680f700ee392c729818b0a1e01340d48165190632ec760803d0d690136380803d80ee0b2c725400b802a34dc01e804d1ca200246bd80011c9a002c05b83ef07fe01a4725400b80f2394c7288e4d001235ec0058dcb020e005469b8165009e039c725403d80f2394c1e6803c80f301e400a8d3707fe392c1f78e51001235ec0348e4c80f300246bd80771c96109c0058dcb002a34dc7288079004601341f28cbb096e0ecc11d8dec80f301dc72580151a6e000405b81651bda00246bd8e510016372c0838185058d01de00a80e71a6d01a605288e48017005469b80970002002c7298427033a038c03481651ba200cc00f8119016e02d459284010602098452240699ca2005469b800b1ca6109c26692151c9600246bd845b009601a46d58ded0a22321a034c00b1ca6109c04b8001022641b414b831b05bd019e3b3878914f1002e00a8d371ca20f340048d7b0a1600f403c8ded0316027c07b81a90e0a1c047ba81951b560664089800b1c960ffc6f48077012e0004071807d07cd002e07b850b031606a438286dd0e02025c1e680091af600041d690250016003403b806700d101e600a8d37079a00f4728850b0832059464183ef07fe392c1d680a1087a01e43c440a181ee37b201eccbb01e600f203ec59d049601345628039043a06bc5de8e41042e13fc03e409f8a1a00246bd834706a6392c726845b073a02f200ac0091af600546f64087801235ec00ac16d002901e67c089491c9900f67288e4f001235ec65d803f076e))) (q (q (ReplayFast.packedGroup 6 0x7342e386990c9e19ac2b789e506d6151c3e2874525ee267c4fb86990c9e19ac2b784e7172e13bc16a8a008093012401442939ea20602024c47f0d32193c335856f13f607342e38048849f093c2a4825d8d32193c887424f8052474c12e8f1f0732093c2b7898f01be2672127cf1f0e56093c4e1425d9e3e09741cc80290d321f6c2b787370e960a2406f89c1086e26ea144c28913c50a2e0028d810fca35fa12ed1d30ade0e64014825d01be09f44f1874b051310dc4fa427d8d3218ec018425d84ba3c7c4e1425d8a4a13143de87df039a171c78f85df0d9a1d2c3fa86031382142c28782031941037e0f182910c9614940e684c50f761f143a387b30e3a0ad415c85530aaa08440c9825d0bc209ec06f42718066007c786882484df193c222823b02a109b67d0914e84af35bc1d68d7284ab290c538424b85d61bac6ca424384f22732015c02b18d608241018d64847b09d413c8a98846708cc4bd423b888a16c211ccb93146107b66e181ed21dd08ce4538a94844311dc014421782763aac1d891f119f10856148873b2355083629c800884170d9409d41e58c82265c8ab41418246073415381e508c21d0a092c125005101ae2e5806a827700244ec81398a7200a2092c1cd001103464648009930a00244be85cd01a20db44c540d1930a049400480d11afa2be44c4897f12fa17340148eef00ae0bc45488b97042d04964c280090c9e082c10b40d181a21244004897d005226140a0895d041a04e44c3864d042a15bc105866b0d3204ec0928978842b2614004897d041a04e44c382150cf2088210ac9850012050410a8057038608cc57c891b131108ce9ac820c828303442488985001225f42e6802909d605044c5857f15e62cec4234141930a00244be8139130e08cc2818140842b2614004897d0b9a103c01440d1841a2614004897d0c9e0344105823281a300244be80d1023e085487b8233886e260a0adc7b910261d643548749061a4adc193827d02b508862588140842b2614004897d0b9a25fc6be861281a308840688985001225f42e680290c6a40cc4c58b430c9e129433c90ef0cd60d7c2b790fc83c32d0c33c8f2881a300244be81e11316085411080d1028310d44bd40d1930a00244be8139130e209c258858f0d3205040684221930a00244be85cd005225fc6be82f0842b07844c58985026600244be8139130e00a410a82179756260a09dc98312ba1a64453813a842b19342e686350a06082c4bd836721f90026004820d842a262a0f0c9f11309002631d80091306139434b86930012260c34b863b0052261431a897300ae173c551840f0d5225dc2b78f0f0ca2189469c8a91054d00260f0897900522614004895d041a04960928972841b07842848009114e257409dc979130a18d42e39243232e0832004c9850b8e07844bc8029130a18d43548f0f0606002409d8809041b25dc1858d54801300a44c2863500ae002495382a083c308544c58029130a18d40f089730b9e19cc3a2815524f625da0f0c21513161a644c28635060a147c4c081e11312170429386a9041a05544bb420d80521f3c2208b3d12fd078610a898b060a08344ae89851d4225fc0aa89770b8e078210acc7313090836106898508fe31cc4c5420d930a0ba44c289891a96175c276899724b2262a105c56f0b022c9c4bd41e190e600a209cc5710b9a12942228d03086e0d7c09c8982838f2d448d541c187360f0a03ec30900f906ce18486d6835b13ac1c041ab8c7a15320d3c65319e5068e29881c08337113c24541998b96431a0cac52d0b5d061e02f888e82ff172c4b741798c4a27620b7c699105905b631c865b039243020b3c9971f45057e7d0816282b70a448b58db115463c2c212818b0d49054e15b85f082831954172413d8bb6331a09dc6390cbd049e31c85cb100d049609285cf039e09dc11986390e7e0a9c0b6936e824b173c3d3411d86c61a0c42a40ab93223662052c31b05e9028617782dc813f31cc8ff4029814200a404f89b10d2e2e9204fc09f086e26aa04fc02920aa10e44d44029814a26cc63989b9135a027c4d5836b0b9225d42c1811d0a0626d432385df0222205412789a50d22263401480ab134d047604f89ab086e26c2052c09f135610d44d4409f9986028432781270922049408e89b312ea160c27a89b1014a269c04f89af09e21b344da858f103e3b7c29685690bb60b941608d0d1aaa263208ec9751366160c08e4125936602840938b0915da15bc0924127935a26cc0938d0f1351049e4d980a1095625d42c1811d09ea26c405289a704f2027c4d784f10d9a26d42c7852d246a1b541e540a58b0612ac34c8f1f15d226944da81e30d9a14942d184f1014a26ba08ec9b70bba049c08e898c824f1b7c4ba412598e626e42e38125092212cc25789a90a7e26b2092c4e518e614ac4dc411d936e3bb40e18af906be18d42df87b90fbe2fcc3da852702f2169c30183cd135609ac85690128233139434941118d1a447c93c410f9e6e0902085c12305e1041e5128a1d079e285a082cdd9145e380a07bcaaf1c6503c65398a3b1452073c52540eb9346302202bccc100ad03a6340862105f5039e16881ea81c7194c62d84a31671035e2f288ca81a3129440140c7928e2c5a05ecac5030102e69028180816f0bfc2e840b580aa043c0b9812e8157) (ReplayFast.packedGroup 6 0x47bc50140d399aa3812067c9e1140502f601c8177025d015632b80bd0baa0c04222863d01fe325c0eb8055045102f6702814919aa3394252863d088a381423380a1029214d42ea8657060202f41708f6103e902f619682da8107175418084450c7a458477e85b702ba0584139801b03ae017c48d401382920a6c0198301088a3e8400980a9094623fc18e85ab234e047c34181f5049238147a885230106229c24a85630051020e12d80088027052432b8013094a2ce2009c01f005a00d405e808311fe3e840a484450c7a195c05082ef10862b3c0098559019e27844b88dfb14ce380c6f1853b13b1033e180869d167902de03a8d97033a02742838075016d031e0078cf112f502f618080331742175c522409da256033c56b80a90cae027431d84a516fd027600f80a9010205241778dc5132e0272054cad7094601d432b84510292123c25584a70776124405e912b09de0a6c17790f1013a0c2c4cb80a9128e357205ec3bd167102de0b08d9680eb052432b8075167102860a4829b0066195c050899280eb2b7c03a40a9901e25c204ecce11b66380c09f8e9080eb052401a86570bde2ce201ec03d05fe01d472c80a905a600ac7a89013013a02dc1a78db706261ccc375824b018e074c68e40b781523d4472c8db70d0a104204ecd7706f62b7201ec0750152396405e803d03e6452c0698343016d00f603a91011cb20b4c7a8823f01be02a40108037037e07bc76e80830196033c04e83e5067636dc34285b9007a11ba05ece5905a63d4411f802b0152278417f80751b6e02f439980c78dd6031c6c48d931ad608945a6410f97de1a2206fc1f703f200845c840b788ea014c22540759cb202a419d8075060e044203ace5901520cec342810f1cb202a416983450d36077c6db833b061602dc06f8c7300ea0a94502407585a604c482a8445158a34144cb8074826348148eb8a8481bf02a472c833b01be044664f914a81bf077c0548e5906760c2c1a2869b023e00ac088802901be2cc2088ce590152077c19d830b016e067c08f802b02222b442e58131165618442778726826313c43084111823e077c0158649042a361c0988f170f7e204c30587b8816f047c01580b7151a2a0406fc649042902de639899c815300ac175409d8d3612b2043c879210901fe2bd858313f501b66a7824080930a4c099402b801200a401586990c9a19ac2c780491e3e02a44ec806d010e131c56e808523e2020c12980cd0042095c0f9807f03fa36341d68d8a810f021c04e864d249d027603681330d32193433580870b1e276478f89e7138625ac8d587430f2a469c21f863f14ee117a043c6990c9a19ac043809d11ea3c7c34c864d0cd601b4043858f0266276405b906d19c635e205bc13313b227d458385111b3d02762c789d90706060a043c06d0d321934335858f1e3e2d1c11d8e1909ba138c2748687088a3c7c6d2869921de35b40f68e63174201648368341013a021c50f84f1143501b634c864d0cd6163c78f811f00da47fa054c02b0c9a1a64335856f13d901b62228dc321de2e84330402b84ba012478f864f00da02a411d802a808f07340e48aa08057415422286990fb6193c1cc92491e3e18ec19090ef077e0dfc4a781110cc23e8401583311f1a027454d8005016e011c49f821d01be06241b040df9ab207fc63340b798d2355c6a88ca9176900ae0198fa103ee00aa054c04900da097406f813302d63c7c92480a90d321f6c327863b168e044405b815306620c648d98179160200ac1388f51069e3cfc33081ad196e121a0a9c2ff0c9e3c7c31d8152835b10245e889e482d71a643ed856f005227ec468899e81bf3c7c17f8049026601b4327863b01be05ac0a9cccd02a62d1c13886610c5a113417b9163168905ae024825d0d321f6c03692490266037c0148f1f0152193c1988319062e05ac0bccfa11e7e1984243862d0996284a0b5c21d00562c047a8834f0bd20a2c6b881e3039a270a06fcf1f249202a432781d501be0cc40158f51022200140ea81791aca05ac4b14179927e29cc0f18cce81bf3c7c17f864f01be0bdc088cda50dce121a06fc62d053e1982054cd450e6a2e72036c69904ba1f6c2b7864f0732012478f811f015205e487782d9137a47fc0f185c701be14942bc895f060236a403687f515f61b340888311038a1f243e58f410fc2180c20c826b04f62c047d78939161a348c2eb88b5070905e634c825d0fb615bc0248f1f06be05e416c89bd23fe171c6d4811082f33c7c327825d0d321f6c1df80490152047c1cc8457194a111482a8b43109a122c1fe8da502f200a40e6828882f3492478f8179195e37244088de682f319640bc8cab195a0ab448c4179893a1e7435d80f3148102a60e18fa10152111433040a985b226f48ff81e30fe901fe6c183ad1afd0126024824f00fe18ec92483070c9e1a6457484ed1916281c59c8f1f168e19842228389030605e203fc6990c9e093c23f827d1e3e0c1c98d8b4709da18ec03f8feb04de06b401081bd25fa04d418980a9120506f63278b4715d218ec1c484450dd106b63278b471fa618ec276826f029a2ba40d68039269a0e240578a5b056633ac22681bc856712243a7840884df00cc00f8451244633ac41d817b1b4a3352127c69915d21d2c4e94049849e00a402489fb1e3e271478f826f13d2)) (q (ReplayFast.packedGroup 6 0xb4011800b190600dc02cc02514ce23a201bcc8301262e84731805921521d4c01c85a906ae04ec66c8a6112da25c408d8c950e4900b601b802c80b70edc09d4037888a016c095803700160c04330862705f5016e2348301004613ac01b844514b2016c028800b11d20bac088405b810203ec0be405189d6002c22284a50c9e16c45a14037801611146d28037094a193c2454037806e0254016812d025620fc0058889012a04b4095883f0ca636940ae81570e2a2d1c250846906b900de016802323e2008c09d8023006e166402883ae806f00b4096802308d200dc2c8813b1db20ed201bc02d00a200dc0b9800b00460c042f485910562016c19d89c719dd016e185823f048a070c34289c713f1014600582ea806f00dc00584a1005a34840958095025a03642ea85b9198a1b945b98e3a806f00b40958095025a036431e830109d603242ea817300163694222869d1fc216e41148cc50502282400b86531dd2069a016c02321ee00b447e89d2805b44a42228473004606cc1c3402592e231cc24a402380464154005802516de146c5d384a3088a33ac8808efb2152316c07181470a0e2d8c33c8ae9006604541bf863d005a339c6d2835f05d6302c4f08a210946440482a82eb09aa302c2b78a25020e4432012c03718e600dc012802306be095201bc02520aa002c4ff89e3153a172453784ce804b128c00584450056193c9a7867916c1008e18e80230e161ff2011c5ab0d06415418e870b00462c0c1144023860216ac3418240802700dc2ea853501bd003e38a8efc8017002c31e8055052e003c0098657088a2142009c31d0e16016c70281910946111450691a6801f002c05e801300be01442cd800e8027111431e8657206a002a007c0250275002e0059055001e1c2c1bb8013004644ac05e829706020bec9608173047e164c5b892068047002c007870b06ee11143bd801302560a5c011803903e2068a011d12b1a25003e005801309461114007846d1bca01d2007c00b00264154180800e8027128c82a829700aa195c18084450c7a2724050831d1c0a0544341837f0152325c441816a801f1a0c290400b817a003c87b800b18c6033a005c00f21ee02f40678023013607c40bb800b06020a5c00790f7088a18f427485d7043223f464b80390292027400980b3016e33da04ec5d709d20a5c180863d21e22cf41978bc08137008c00580bd06020a5c00790f70cae111431e80cf09d2175c10c8c9701362b3c368409b8602175c64b8657065a2bd43684013866e0922005c00f21ee002c2eb89d2801705dc05e800f21ee1114005847318c627844b889ff05de37ec701853b1bc5002e1808c9700460a5c32b84450c7a002c1248059227a1b441c381430025002e1808c970452008c14c805901fa48140bb8297001e43dc05e8657088a18f4702913d0da20e1c0a480b30136027405a800b1fe6159a05ac2972526381204dc5610169008e05e8597001e43dc05e829700aa0c04222863d004613a42eb821911fa034c7028b3d0a6e06fc1208379016a0cdc19a809a816b0bbc49182328047003c87b80bd019d003e05e829700aa195c222863d016a38140638f2701de164429b80231f82175c8f88a3f137e00948978a57001e25ea077c297016a175c05e84450c7a44f44ed80ce818f02d42eb80bd052e0154222863d018e44f496789db02ee159c89d8aeb004a25ec26c82631f3627841008130818f015405a8657017a175c2c8868323e2031c2f482b10b2206841ac89e1059e085a063c9f301fd02d605a8301017a0a5c02a8657088a18f40638e0501de04bc79385370ab2122c2338a3d02a643c4232824082a70b04636813a825f02d432b829705c2381445e8301088a18f4245846706661a22077c2971c0a02d418086570c7a00dc297819b08ce1a2407788bd0cae0a5c180815281df0c0414b8e050a5e00dc0fa40c78cae1114234848a816b0a5c32b863d016a01747e0838706f201d205ac0b502920c042908179025d02d60bb88ff02920c0464b80bd052e0154222863d09d64864096847d1b4e060c64c8e7d04520c04069889d016a031c1588e9118da37647468ce11d2e3a7470185c313b2010c0778d0109760af42c28ae0818f034c15880250bd21a7452b8337018d060e14b80550cae18f411480b307d505e62748c6482ef02f42cd415383ea0ccc17040bd852e111432b84a502ee2d0c05e848b1f8a2c9205ec2970cae18f40a98fc11c0a2d0c25284451bca0c0403a812b00563ca405e8ad90cee06ec0df8723048208a445e8261016a052c832407580ea04ba0bbc153094a0a5c02a86570602111431e86830cf213a4275846b1c0a3f040b58ae91b8235b20b5c537051a008459b4153894a0a5c180844525ce4bf42f990ef0d063814311852082632e2421a8b6c8223166c1d740ff8562164462e40df8b6a2a942dc40d3a40a34640404055852e0152050c3770639020e653813a80ab195c18084451c0a14d4299805521ee02848b08efd1aaa275406980390106422a069c01f00be4aec23981628143034c252912b19ca175432b8301088a18f464b80df0142075a06fc0d3094a128c895805521ee17541808445043234542398db913c204ec4b88c7c81a7015487b8e050a6614d467285d506021114877903f21d619e406981492286325c4f0803906fe) (ReplayFast.packedGroup 6 0x3c048808f01620f54873405190ba137c00783010bae45c42688093015e0144058c8691282069485e86f50dfa3ae43ae832b0d1d02be26f830110ba175c8b8808f0c0a183403085dd161501860078869128242f437f80608127137c007830110ba175c8b8809101261a2c35988691282069478e90bc8127137c268805110ad018633985c7129901461ed8091011e16fc87390430f6a0c2c417805119862002028c0b10bae137c96e40399a62214a007c85d00c6213c01c8061001e014445088d900520c341488c85110901460078061012600e4028889f11ae22ec0578291190a2202028c0b5011a024444a8051115d02d6186808d0122437c7cf8ae4815f0c3446b4039801e0754181829705ea003c04980b505820bec0ac8651003218ec044860f015e036401c920d045a16e2057c303052e003c04980b505f6022c04780af00ae34ba057c175015e18ec11686890cce199490d89d2816b0a5c1818091011e399c4068e6b011e310442440938a0a003c00c828500c2022405a809300ee228446c8637153e09dc95b4093812610dc44c40b582ba0f8c181844714b216ea049c0930b9610dc1c688b68127022c047809280c3003c00c88ef00c223b414280c680c323bc0078897116202340488051824e1ea486f40138b5a181c339400f8026003c045808f00a234f4007808b011e34a4287884880a30234045808f1412347a009c00f011602440478d3a801f0c2405a800f014e02b4059808d0122023c05b89131262172400980511281004e0598913014e02b418481650176000c044808d011e3bf42ea8dbb002618ac14b829f00c224ec66282f91b9e2f5c46c802906d609a48398dbf22ba386c6d140b78112023404780b71dfa175414f8cc505f21abc6df850f1ba502de0488437122238bc48e400f816a02dc05680b309c2022422a84d3001e114c95a80bd018f10dc47540bd8122023c21b891d11aa19241869042816f138405a80ad0166024404788ef016e11546d384d3128213242ee90e7256a1f3446c881722d502de04484d708a6003a05ac15d017a02d433b80ad02b202dc0ca811a816f0234048808f016e25044988051a1ce1f5c3d490b300a201da05bc0b3016d02f605980bd018e02d45048677015a02cc06785c503ba0f840ca81b90c31033e50480b3002602b4044815702b242dc01c40c7816a19dc04480c7014e02b4059845502ae056458080d70026065456540c7816602f605b863b0122023c477894121ce1f3440b934111b20574328829707d502de21b8091123a38bc0ae8910816b05d4184863b045a1a22054c08b011e06642e58ec481271cb40cc406380c6024c050c4a90055024e4a8822d0126256403190ff0fae028445680a9035624b2050d0ff0fb21cc42e0888d0116023c1184093919a08b417f80a1115a02d4049886b00c61a6c046809101161a2463884e3126e24b485987a1218902d6045808f0c7a2334496895101521cbc3f640a1812621ac031869b0116023c1828d210baa24b40508a7f01d22f7c466816118be048c5f540a190d60234048808b126e42cc3d586ff014102a6049886b011a022c37e80a1a18a2332049c0630112024c05080a912b2101c30e8bd70baa33ea054c09306160244047831511ce192482140a1911a22b44a8808f04562332049c8cd00c6023c049888d12a2160c0e6809d119e256204ec40701371884592409380c623c4135808b011e22b444681c9028a0a3c5ce406380c6212404988cd126e023404890df09e21e943d48f0f1032026c4ac912b11ce1924572868f0616176c49788ad25ee223204dc0911bf1024e0158845012612944204095895600aa049c0290122023401584910f1e436c34c863b0246208c388809280c7018c34c863b012a08b468d8822812b0bfc34c822d24b238e426f8029108200ac248808d0116048c86286f90f26118c049c4ab041620f2031c8cd0c72024c45680950ce61cc403140958b9622b2049c639128a02440478437124209cc7d9895880c7022c04787ed12a1017e2ae89be80b31964012404b8cb2013a022c5cf1b7900de01285eb0bae23fc2508023006e1d4c02283d70a310116250802d0bd643dc28c850105860aea01bc02d004a17ac87b8037008a140416184a10602208403180930b7501162508518806f00942eb84e30819009600582e7008a00b4011800b088a00dc02c846917424b3c9688357004a017c8438301023602540258b1516822da45bb830d1579025665885190a02058c17d8b811591017e08d89c6804b00b40124059806e00b447f802480a7004c0ec4037808a00dc011800b17fa014c4ec804b18e6173464e4053804634ac016821d1bfa0e843f28e0113a237ea025c9d918e62d92022c037005a002c10e90f705da00946ae8d2b008a37f40298dff083a0d3402c84b701da0fcc02580a280b3002c01690f705da00946ae80371a5637f40298dff069a1074022821d08ae016407683f301461b143608f810ec20b5c1cb83d3074616744e38ae71a062e3202cc1c11a55014e005802d21ee009417680371bfa34ac011845700a62e8402c40538016008c01690f7004a0bb401b8dfd1a56115c0298059838237ea029ce630fa2014c53088e8806f00b46418023006e017c04a88ff00b102562348081996204ea02fc00b05d900de00582ed21ee)))) (q (q (q (ReplayFast.packedGroup 6 0xde417580c4809b007c026861d0c423cd485c85db019218742b792348193375c1858b9c813718ec007401f8136032406b867d0d023f1c31d82e7009a187430d861f04c2402405f90b901a636bc247801f0299026e064809b01af3f1c31d82e703aa302447180f1228a0c3461c40c98c36188431d80c904c2097c54740c9809a18ec027900916e2087406485490c7618f41cc82ef12ae2f8c5ff8c3d082e1f9409f839518762fdc3b681490d86231c57e8ab281a718ec064c59b147a0bbc621404d8c76164c02640c58cfe1a0433a863d0cfa47fc099810e809b18ec537804d018a033c140861d0cfa332406440cf8c7622e2026c63b14de0314026861d16f22c6c064c63b0bd20b3c62a40c58c3a031433e8a871991031e2ee8bb6818b18f44cb85e918aa2e8c2ef85dd136e2edc5a586411f462b0c3f88d250a7a2e3c51183791186371a05ec9a317cd02ee7b4813a803318ec0ea82eb00ae302200ac015003102b607b8e36814f029c0568d55052e0c6c77e8bd702b2036205bd291011d02d631c84f300050036278800c8163494c0918b2d14d242845d74097812e41a2057c29d05f502a6038931c813b29744bd4013955a004c5358d408127125c87b91d68123322464d408fa2d636c4212830d05221d7c3a286b1064a0c9c9378f0b01ea062c028408d86061fa200dc1cf0035022e5a48a4d0a722b52044ceeb0c2e1542036c511212d018e31e8ee9097a3c5423840038006056a030c003158101660018dac80a3000c35240458006031201ac0031f09007e0228115022e044c086803508fa128c00f40358732152454585571bb23a441e58e9909f6105c1ca8f5101ca1dc40828e030e0e14440c281a8803f045408b8113021a430c00f835b08f61a0433f8bef02f61baa00fc11721da01141cc8149022600d400f80511bb23a4474b8e9d02d212ec6a48b5d1ea20fbc4ad405180060e6408b81150206007c01983c10756155c0008c3d179630fc0ec8c0901e61a7a022c56f167e265c00740399a5a01b200dc5cf081d005618188a880272ab419e82231c3d00464cb8946801f27fc014853913150036592830b06520fb2001c00303ca0044014800d001e000c190804a801b003c3fd875f0e7a004c044800d19a234fc009830104e6070c15382a1023e0a3c77e89d52252057a006c00d001e000c1908058801b00540068928802b005400d800313c2024404687a3216600e40068932807309cc009401b8e52003c045801b0072226c8f0887e8073006c394800f0116023c01c87ed23c221c201cc8991126024404687a32166227c37b801301164314142886080371ca4007808b011e0664451401587de27840014013802a00e4028891d00221fc43bf801b002624aa00dc0150072014448e85cd0122022c3bf91190f46011400d803900a224746ea843512110116028808d012210fc22384c31269006e00a803900a22474001800f0642271c4cb8045128222ac06d801a80a3014400a4039802a00e4028c091011e3cca01cc003001e0c8432c808d0122022c04781670fe21bdc39487a3033222ac2eb803912821a7486f90bd126a21a40ae80b317b63b3a01cc0150b8e000c0078321138e059c3f88d4d12561ef414b89971a0d006e005892a801f000c00781668027024404585cd21f1003e007801b0fe200e4028800318e61fbc75c808911ba2534322806100260c2c141809d016624ec21b89168027004c348406190ce1fc43d186f700060234048808b118243144948d2113c224ec13990df126501462df9321000500e60018c731146172c0018c730fe21ca4045808f045e09d4443401ba256003a00ac94d000602440478f5b02cd004e81080388023059c001400f91e60036639800380c620dc00680031055003601486390151000e0068849001e000c00889330602000c2ea885d0d2e18ec064807909c6244400d89248023003c42e8697002218ec04680910026005418080c909c61514494401580360c0406484e31081004e00a87ab0dfe0c042ea885d011a022c03c8013218a22da00ac08d012242cc18080138baa217434b863b019201e4271890e801f217434b8003011a0244047800f0fae1ea400980150b7e182200ac0030122023c7998932801f217434b80030122023c00790e70027023404889352166130449584ef11f1003e048808f1e22439c5f9894c801b003c411808d0122003485e86f51e22437c37f8003002624ca006c063106d000e0018273002a018c063800c8037024404585cd06d6440c8884015801a004485e86ff000610dc0098273122d004e31a81088023003c411400d8006175442e800f060209cc0068913127617344328635011a024404587e70ce61e0437f83fb02e20d7c1b5811f003601da006c4db22e1000e42e800f0602014403080130006250426d822d22e1000e0078091011e16fc87385dd0fb21f5c3e68f410dfe1e0c3ef883d0006219c569885e800716fc008800d00060234048808b011e0fec888838d1e6605c421a8373002a04a2009c0930b7e10dc0098862812710dc48e40138122023c85e86fb0dfe1f34009406180a2018c475806310ba10dc5b588ee80a3018c048808f00a223dc2df90e70f9a0e344584051889a0c04028860d0c0a217426f85d722e20244047912100c1014602884ef10ba137c18085d722e2) (ReplayFast.packedGroup 6 0x245200fcc730032009c00e801f257a13bc4a1830d0bf6268401ac4910a31007e18686450eae46dc00f40278c8a12e492080690bb6007e3ad87f31d6a13bc248856f0cb21a9c537401d98e624f200cc30d0c8a18cc32e8dd70fe21fec3af83250bee1ee2008c011004e124430d861f0915004600e861d002200d430d863b003219f42c9856d05a6007c01384910cfe1a047a884110492013c01e89e1058a013200fc03b0022007400c863b077e4a6c537801e8077004409d80270c763acc94d82b10742312201ac011006a004406f40278022009c62880190bfa30ca013c0110c76009c94d8a6f002200d600c801e804f026c00e401f98aa17f461a4011803a19f4340801117760752008c0350022007400c867f0d0218ec33e8027077a0f047a882490822033c4d18bdd003d009e01384590022007400c86810c7619f460789a31ea20922013c01d0cfe1a0431e80490cfa006434080270492004431d80bc806b004400e80190cfe1a0431d863d0cfa094c90280b90492251c01d80bc8023004427785db132e14a2008c0110c7a007433f86810525009e7a8801c802300ec01a8027003a006433f86810cea19f478183c100222fb43008bb8802318ec31e8011180600fe03b8fbd005100ee31e8132806b009c30d861f090a18ec31e84b4804f19fc33a851c80430eb409d401d804e006431d80350a92010400e8bc9184a305c0798f711ebe1ad401083990b1a166c61a4021803218f4840807b180e00ec01f8fa1026a2fb200ec041006a009c00e8043003203cc33e868103aa29140d78021043a3e842a4863d00c20144190806500f600fc09a8be908922fc2032c6b50d7a3d7c39c81e704fe093460a405180c218ec33e80190d02075452281af00423e842a480510d6a3d7c0f382ef0001018631d83990b3631fa028c63d00f600fc09a8ab2808719f400c8681003a075452281af048a18ec02080350a92009c5e2860103ce2f4c38b859b0eea0e640304041806a009c00c86810c7619f402181d5048a01040288bc517962f1c0648bd30b360e642a4863b05d60aa466587170eea0182028c67d00321a040ea8a45004209146a18fa10c7603cc10782031846166c1cc854900a2307476086b50ed60aac60f40518c7a31648358c1f184202cc7ef81370eea01445f440418cfa00643408027008607545228021048a350c7d080350a9218ec31e8bc9184a305c61480f3019230d42cd8399008230b46178c5920d630c40598fdf026e1dd45f680518d7e2902020c549003218ec61782ab0ee63d1417582a91995007631d8027008600d42a480190d0219f40288041178a18047718bd30e2e166c00e877507320924030cbcf17520aac5e64041806a18ec013804300a2152400c86810cfa03cc02086011846166c00e83990492307c84086b50ed63f7c1558c2118b23072020c0350c76009c0218051008215247718f5f0d6a0e9c2c6806680a3152401380508087010c0308bc304063012030c20900dd010e00c8bc9180e07fc60b401d806a152431d859b073215bc01380191a22010c5e48c07182e03cc00e90811346191435a86c71ebe487a021c56f0a9217f40218051978630142248c0c808703e431d89a31bae14a41288419032e01445e2804100c100d6013863b0b2629bc5e98c2301760e6431d8a6f0b26006461a820301e619fc34086750c7a19f46138035036a010c03282a91e7600fc1368bb880cb006461a895506421c82021c03500321a0431d867d182209040e88c731345009e00c86810c7619f40ef80270b2629bc5e98c35006a031460882410412268c51a8a330bfa15ca01ac21d03aa006461a8c11043e309a013c03501c6010c071802700ca00d2033c63b0732166c7b4406583aa1524032855d189230441048a4e80cb07542a485fd182608240208e5d1895009e01a80e3004e010e5e9855d0bfa2f52013c03501c6009c624855d0bfa312a013c03501c6152400c86810cfa010c2ae8f6902760f1c01382491822316402080d700ca3132021c21d006a152430e861b0c7615942cd839900ce021c623804305561db43ba86c30d7e421406b8be51ec6304a043c5fd0069019e00c86810cfa009c1248c590bfa304c627804101ae01967ff8fde806b038c00c86810cfa30d46178087048200642a480e3179230d4617855d186e02645f08087180e398431d89a313c230a41f780a3006a30b462c8c311fbe1db46128f7d00cd00d603280f3003218ec1558f8105d60b0416285e318562fd40c98034814700645e48041185e0e9409d80f30a92028c1dd8c2d06920aac3b687750eca1afc1b881cb00f5028e00c8bc9185e0e9409d8549078a31646188fdf069a1db40698779163e0f4a04cc019186a03cc0438c0700820e94340863b0cfa026412489a313c20fbc0518227165d028e0518df30d89021e00c863b004e3d8c0ea8c2d17c2087404340e3803218045e483b9027615bc2a48c2f078e0ee400c8027180e1d4420b8a7a81bf187430d863b0aca29ba06dc9e1001d035e10488d281a701041cc85490032035c35a876b1ebe0e440698423182e157461b40d7873200642058bfa81a706c490b40c98032081c1028bc8818b0064340867d036e29140ea401f8c76297a00cc01f2256006204dc63b0782166a026c63b03aa03aa00cc019013631cc02689e10c76)) (q (ReplayFast.packedGroup 6 0x2e0058445001a19e42748007094a3ca4462856f005a33d402b865719fe148c0128044805b00342718007094a00ac275800b088a195c0318495050e294402b8de0804b18ac01b400d814a001c97384a5005600b456380a7014a001c973802d02560174252802b0016111401280b10e9a22cc06c828714a217a400680571c51009601480a7000e1294015800b004a0a1c528805703aa389a012c0b70cae11140058025014a001c973802d0152029c252802b050e294402b8e1f0cca00dc026874d015d02de222800b014a001c973802d094a047c33d8f29006e1d342ca905519ea015c2ba40af8b2a41542ec40a7888a001c97384a5014a029c29180b1005a02bc01440b18ade00dc40140af814e1854052811f000e1294222852305461d043e080af006e3ca2057c0a70a4e001c973835f014a002c2b580a9207228dc2a340a7814e00a2054c12b00ba129442580d919a21c641bb85b90cee1c3a053c0a5023e158c00440a59686001a051c297013f09dc3af8120812f14b469340938cc6277a047cc6f00ea3642046c515011a0284375408d82de001a03ec3a1027501d61cf813a80cb0ea409d4055876604ea029c4390275013e1ce813a8097124c09d401f82ba007a020c44d003d00b602e8074804f0a5c013401180221cd2013d1610149008e327866c80230994008401d89de013a00cd20512a5003e65f813a800f001c007400d8bbe031a003c023001a007432c8019004e164c0168041050e3fac24681d5001a0c0c05b800913c2183c03784ed20aa16cc19c8335000e06044914041803a003400c802d0cb2164c013800903aa0bac6cd402d83ee1cd471d4027816e17540068165003a002432c8a6f0b26471c0498fa30fee1c6c013890b005a478c03e8052805b070c10e859d04d60a0411a82110426328c19888751cd9009e32c801d14de31cc7d187ef1d721fec2c980b70baa0064006830300720024173808f1cf6177c5878e9f16f2156a00cc0b70032174c4f04019816e007400680190606076c14b912b08aa01040538efd25822ec40ac802680470034181801d016e00b489581db0046175422a8041014e4b047d08bb1004f33245bc80e1032a359c6854023805a0066895804a801b00a4013801d016e00246398055153a01940068019161e2ccc011857d0fe21fec943873d0ebe345a011c01d001231cc55a8b32801b009c6398055001a008c0328029003a1964537829515e6285459085c90162010c58c406598e6009c02a800d0046027a02ac9e1016e009c02a8997003a19642c98065092202a2032cc7323fe04cc01386591b423654152804305dd00161fc8004809f13c40574027803a0024639802714fa4cbc58240278096015c004858b003a31cc57f8027265e44ac5444027a2562cca00ec9e10172196402780b7012e007469a80b6803b02dc00e802718e600342e9806520aa0a946398027001a02dc1ba86530172002486b87ef1d72162c0468b2d005201ac55c408d803e41dc715830b0bb607ec046401d98e6009c0069055016e174c03282ff017214b40048633003a07cc0519235217215bc09e406589ca019205cc9e1016e14b408d8301031a31cc013800d07ba02e41be80430e2a0c7a05cc0b7031a196405c80310166478c34e8335050502e605b8273003e14b463980271196176c180801d017248d42b7852909e227d205cc52d03e6179c58d4027852e009a04bc52d012e033406e82ae804f02dc2968889004d026e220801f09c2161c04d40b7992a31cc4fe40af885a007a047cb33160a023c5ad40a394aa2842028c0a100a2036a04dc30701261ffa04cc3271f962ac43ab409382ba138422a8c61023a035427e40878c721682008c01101cd01ee00881ea80e300443ee406f8022150a034c0110e21019e008869280cb0044060406180222e12018c011006101660088af6809b00443444045802218ba01bc0110cae0afc317403589be007a016cc73001b011409d8035001a2c3c56d8019006e2d5424c802d11c6324201bc045001a2b6c01a813b161e1624649402580224ae480c400d801a0114025400d808a00d402680190c82237c50a89c70baa19640128445006e13a4419827319a24ae4596801f0e2a0032026c02d006b011409d8497009a2b34022813b092e013456d813b092e435c1868034809b435c3fd87ef1d72270c05b89cc808b04ec026804518e6125c3208cfd25b501160148c730cb204ec02280931386047c51e8294808b01140148b2918e6270a022cc73009a04ec8eb804502fe2a22022c13b18e600a40268061003e475c032804502fe2ae2022c2910c8a435c3f7874716be1fe43db8eb90fe21e8c3f986330d5213c45728e2b0a2610cc188830f083610ec02c80450efa1bcc80b90df097e167c22183d280cb435c5df801f18e62cb498984f105fe185c1478b1c80c331cc014890123ae01845df89c280c3278408f8c732326013408089c3132e1502026cc73009a04ec21c89f480a3004434d8030809b2784021c69b006501060538236807b10d409d401f8052007c004403b86d204ea01ac6330fe21fbc3fd87b91d721d7c3508b228067004408c402780e236f200fc53913dd007629a8033053a02bc061920e803331cc4e6830d0552271c639865900320074013801f0d56203c5378a511286175475480351b5e) (ReplayFast.packedGroup 6 0x330c004853900f2031c00180bb1ac217fc97a4011801200440144019801600ba00bd307013d00060478000802b019c00040118a7225aa002c0390001000e00e813300060004060806900720024014801104b2042c29c8301004e278c07e80048007007400180090052004412c8d4d05fa042c3ef81250126029c89289fa8023023401940038266075402b8d688003028400580090052000429c801080030004001806913a6004e00587d2802304cc05d8c8c8007000c8f189d2801f00a4003c0090a7201e2001c1d500ae02ac70f4001812a026c33b867b0002006c0038003005a030447d80be80070004050800b00d2004400b80030096006400a8013001e01f47394015a40a005200cc2d3030e013a001c00100d2000c5548f191409000e05e8001000e0eac74d80691cea026c33b80030086177c2ee803f1d520322001c069000239d405e800707563a6c00b86370bee09e42ef8a27000628a200bc00b014201dc0298011800e00040448055003607dc39a8058800f006c000809b0cf619dc05e808915ae004400c802100aa005c03d91730c5218b40c780070045008601085950179008600c8001017a1574010402380e2015c056402180d2315c03e8e930bfa39ca00cc0110002026c33d8677017a0084035808101720b4c00c4021a2e6008a008c09b0cf64b02003c01105923cc4020802305f6001c5d9401b803600840448a2d14a5006e06580dd000202f4005801b03f1008606580dd000202f4044800b0296018400dc1f300d6222c0428082800302f40108001077e00ac04d867b0cf2002c0248f510302006c73a8e8b1d1e351c02e821d0fc9006e050801b017604e405b401b9bf635746fe8d2b08b60702000c0010012008402a80bd0ade006c4fd80790052177c043401b8012000405e856f0441000601580091192000404d867b003619e4050800b04b200dc0598ab6806f171c05d80908037002c0108cc300aa00ac05e856f014202240ea88c91a221ee43ef88130036177c88e860309de031427880410909006e5238a6d003628d2010c045006e00ac04d8677240a0114010825312a500860ea80a1013600f490281e9005202745538047004238b2022cadd0056002c79780d08057028402d809b00a200dc005838306be01a405e856f0fa6014c0048045005201dc03a814123d600aa02dc05b0016330c13580bd0ade177c3f180550162002402d85df1d36171c03c85c70002078c050808916fa0c2c02f85171659017e02f911d09de13c402080a480bf206c3af806c80b7002409c89fb00ab01ac04c4051a036481406140178756017c133808b037e005c33b8050806f00dc027c04f19ba0154744404f809e019466d401580b601f466e400f801e2a4a003c015000d0326007823c818f003c12140c5801e08e2055c00f0155030e00782468183003c07040bd9006001a05dc00f092902e60078b70816f003c45340b1801e2de2057cb97000d02a65938006814f140c00340a5a186001a04dd183000d026676f8006812b12ac003408f8cca001a046c697000d022e32880068113193c0034079801e273203ac00f139501ae2c7800680d3003c14340678cd2001a028c66f000d010e0078a2a807f003c54b4039801e0b9201ac01d143100be00e8966803f0a5c364814f2312007a011c00f10b600e200ec00d004600d4590801d06160a5c5928af1155647fc0b6401d801e001c6618af1011609e47ce87590eae1d7c75c8043173e086c01788590b7a2aac5bd830100f201dc0d2801d007d010e6478605223500fe04c85f50d29007600e8b7b1986216201ac00f011609e443e8a49173e00fc01a8076807f003c003808b061a3e743af869715e2330c0358859155600cc5bd4035803a10dc5bd402b826647f46ae4023801a2992007c00f001600344f3400f801e00d4014802300160234091803f086e2592007c035004609640468289000e002c01a800f012a198a007c0070052008c005808d001207342c1800f006a00ac24885470f861e5404d845c801f00d4014802300120234007806b133610dc4ca400f800e003c00482e3005214e44e140358046001c004800b011a00a434c80690a7247fa011c007001e0b8c01185cb0b8e010c54480070b7a00ac0148491038e33d401a808e8087001c2e385c90b7e16f40158029092246c402181c7006a278a021c007001e0b8c014802b0922010c01a91990f2e1d1415182a7051e070c59a89071649010e003800f05c62c62011c007005612440448028801f001c00786990045003e0078008804b014c03b400f801e00a401281cd00a200a401281cd001601d44f38007005207340aa86f1001e002c03380f1165a010c1c18b190266082c6c74067800e00a40e686f10056124434c8291038e465410580a110de019c5c340a1917e001a03ac0070de2014a033c03500cd009600380750de2003c00581331ad63cbc129802480eb003c014853900a3002c8ff400f801e014403a80a113a5003e0038699060e0cfc1a282611e5601d4050800b001d0286003869900d20284003408fa4b2001a03ac095000d018e4c781cf13850176003802b015501360998d5e808b00a45058539143d00de66f8e8b00ea3a3a016ca45036e2f02012c08f1b1d003610680288017001c006864f094a002c11d400d894a00ac00582e503c1))) (q (q (ReplayFast.packedGroup 3 0x142b780290012073400d800b0049006e01d8ef08033003403c800d003625ac0148549003200242ef800100fe021c01882588037002c004827902ca04cc00e8029024600342a480030176356c05885df1ac5006600785df000a15bc00680290c7234344ce40018002001200bc595000900460358004800f177403940058052001c00b800b000a1f4c008401780160044661802919fa0c0c00c80b50d5219cc78780a300c6005a00cc20d1339001612c8029001200145ab8078800b002c0048089000a09640088cc30052002c13c821b100214e41858f1113c6279c01e801f015227d2008c00b003200a400881230266) (ReplayFast.packedGroup 2 0x4c5c580af00a62e1a000c6391542001c55f800100dd000e0068003007a278a001c003003625aa001c00b001e006c0048279006a0054025800b006a00a40918002802b002c014800f003600d4004812304f200540d28003800627d200ac00b005200d40918005002a013200dc0010036001400a88f48037)) (q (ReplayFast.packedGroup 1 0x9e4014856f0c72001c4f18005001215bc0148639133a025c4fe400b823e44a44f14001801a0014004856f000600a40078279007a05b40008639000e) (ReplayFast.packedGroup 0 0x40088019001204e44fd40018002003400b8003007a002c00780050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27567 : (runProg 6 (evenMask 217) (s27567,get4 s27567 0) p27567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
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
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h63 h64 h76 h80 h84 h85 h90 h93 h99 h107 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,(R (R Z4894 u12 12) u76 76),Z974,Z974⟩,⟨Z1960,(R (R Z6322 u80 80) u99 99),Z1960,Z1960⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z7449 u28 28) u80 80),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4159 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1210,(R Z5206 u90 90),Z1210,Z1210⟩,⟨(R u107 Z2228 107),Z6751,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3206 126),Z7732,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4491 u114 114),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5399 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u107 Z2434 107),Z6887,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3469⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1756,(R Z5726 u114 114),Z1756,Z1756⟩,⟨(R u56 Z2678 56),(R Z7100 u99 99),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3974 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5045 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z7513,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,Z4227,Z269,Z269⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5262 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R Z6789 u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3318,(R Z7769 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z450,Z4547,Z450,Z450⟩,⟨Z1606,(R Z5467 u114 114),Z1606,Z1606⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6922 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R (R Z4780 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1823 40),(R Z5777 u114 114),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z7168,Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4011 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u85 85),(R (R Z5080 u84 84) u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u57 Z2089 57),(R Z6554 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7568 u28 28) u85 85),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4291 u90 90) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,(R Z5301 u114 114),Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),Z6812,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4659,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1656 u80 80),Z5596,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2582,(R Z6982 u28 28),Z2582,Z2582⟩,Z3568⟩,⟨⟨(R Z859 u85 85),(R (R Z4806 u12 12) u76 76),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1864,Z5958,Z1864,Z1864⟩,⟨(R u62 Z2777 62),(R (R Z7297 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,⟨(R u71 Z1163 71),(R Z5149 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),(R Z6724 u99 99),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7633 u28 28) u85 85),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4350,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R Z5355 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2384 126),(R Z6846 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3420⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1713,(R Z5657 u114 114),Z1713,Z1713⟩,⟨Z2652,(R Z7080 u80 80),Z2652,Z2652⟩,Z3620⟩,⟨⟨Z919,(R (R Z4852 u12 12) u76 76),Z919,Z919⟩,⟨Z1911,Z6058,Z1911,Z1911⟩,⟨(R u56 Z2831 56),(R Z7400 u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,(R (R Z4905 u84 84) u90 90),Z982,Z982⟩,⟨(R Z1972 u104 104),(R Z6362 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2936 57),(R (R Z7470 u80 80) u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z194,(R (R Z4168 u84 84) u114 114),Z194,Z194⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5216 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7741 u28 28) u99 99),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4499,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1546 126),(R (R Z5406 u90 90) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1762 u114 114),Z5736,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2683 56),(R Z7118 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3982 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),(R Z5058 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6494 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7521,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,Z4237,Z288,Z288⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨(R u107 Z2274 107),(R Z6796 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3323,Z7804,Z3323,Z3323⟩⟩,⟨⟨(R Z464 u12 12),(R Z4567 u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5484,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R (R Z6934 u80 80) u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3528⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1827,Z5821,Z1827,Z1827⟩,⟨(R Z2741 u61 61),Z7204,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4023 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R Z5084 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R Z6646 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4299 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1378,(R Z5319 u90 90),Z1378,Z1378⟩,⟨Z2332,Z6817,Z2332,Z2332⟩,Z3378⟩,⟨⟨(R u107 Z535 107),(R Z4674 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1663 1),(R Z5611 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6999 u28 28),Z2613,Z2613⟩,Z3575⟩,⟨⟨Z875,(R (R Z4830 u12 12) u76 76),Z875,Z875⟩,⟨(R Z1868 u99 99),Z5986,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7316,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6734,Z2177,Z2177⟩,⟨Z3117,(R (R Z7648 u28 28) u85 85),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5367 u90 90) u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2391 126),Z6860,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨Z654,(R (R Z4744 u12 12) u76 76),Z654,Z654⟩,⟨Z1726,Z5685,Z1726,Z1726⟩,⟨(R Z2663 u99 99),Z7084,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3641⟩,⟨⟨Z941,(R (R Z4863 u12 12) u76 76),Z941,Z941⟩,⟨Z1921,Z6118,Z1921,Z1921⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7409 u80 80),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z992 u28 28),(R Z4931 u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1976 u104 104),Z6394,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7494 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4189 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z5239,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z6764 u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7752 u28 28) u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4523,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1572 63),Z5441,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u40 Z2472 40),Z6895,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R (R Z4771 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z7130 u28 28) u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z5066 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6510,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z2965,(R Z7527 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z292,(R Z4263 u90 90),Z292,Z292⟩,⟨Z1359,Z5285,Z1359,Z1359⟩,⟨Z2282,Z6803,Z2282,Z2282⟩,Z3339⟩,⟨⟨(R Z488 u76 76),Z4623,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1637,Z5492,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6948,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1831 40),(R Z5839 u114 114),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2757,(R (R Z7250 u28 28) u99 99),Z2757,Z2757⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4030 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5121 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6698,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R Z7593 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1385,(R Z5325 u90 90),Z1385,Z1385⟩,⟨(R Z2342 u125 125),(R Z6832 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3385⟩,⟨⟨(R Z620 u29 29),(R Z4687 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1675 1),Z5628,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z7054,Z2632,Z2632⟩,Z3610⟩,⟨⟨Z887,(R (R Z4836 u12 12) u76 76),Z887,Z887⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R (R Z7336 u85 85) u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1191 56),(R Z5185 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2186,Z6739,Z2186,Z2186⟩,⟨Z3121,(R Z7688 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z340 7),(R Z4446 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1479 93),(R (R Z5376 u90 90) u114 114),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u63 Z2404 63),(R Z6867 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3443⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4749 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,(R Z5696 u114 114),Z1735,Z1735⟩,⟨(R u56 Z2667 56),(R Z7088 u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3647⟩,⟨⟨Z958,(R (R Z4879 u12 12) u76 76),Z958,Z958⟩,⟨(R u40 Z1925 40),(R Z6142 u99 99),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7421 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u29 29),(R Z5015 u114 114),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6409 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7502 u28 28) u85 85),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨(R u121 Z1276 121),Z5243,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z6782 u80 80),Z2259,Z2259⟩,⟨(R u126 Z3303 126),(R Z7764 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4534,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1582 93),(R Z5458 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6900,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3509⟩,⟨⟨(R u71 Z742 71),(R (R Z4776 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z5766,Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),Z7146,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z5071 u84 84),Z1118,Z1118⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6534 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7553,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z296,(R Z4275 u90 90),Z296,Z296⟩,⟨(R Z1365 u28 28),(R Z5292 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,Z6807,Z2306,Z2306⟩,Z3353⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4650 u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1650,Z5504,Z1650,Z1650⟩,⟨Z2566,(R (R Z6972 u28 28) u85 85),Z2566,Z2566⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1837 40),(R Z5855 u114 114),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2770 u85 85) u125 125),(R Z7276 u99 99),(R (R Z2770 u85 85) u125 125),(R (R Z2770 u85 85) u125 125)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4036 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5136 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z6714,Z2140,Z2140⟩,⟨Z3071,(R Z7605 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),Z4343,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R Z5345 u90 90),Z1389,Z1389⟩,⟨(R Z2347 u125 125),(R Z6839 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3412⟩,⟨⟨(R u93 Z631 93),Z4715,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,(R Z7069 u80 80),Z2643,Z2643⟩,Z3615⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4843 u12 12) u76 76) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z7360 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3809⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4142 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u56 Z1200 56),(R Z5200 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2219 107),Z6745,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3202 126),(R Z7696 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4462,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R u93 (R Z1497 u85 85) 93) u125 125),(R (R Z5391 u90 90) u114 114),(R (R u93 (R Z1497 u85 85) 93) u125 125),(R (R u93 (R Z1497 u85 85) 93) u125 125)⟩,⟨(R u107 Z2428 107),Z6883,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3454⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1743,Z5710,Z1743,Z1743⟩,⟨(R u56 Z2672 56),Z7096,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3663⟩,⟨⟨(R Z968 u84 84),(R (R Z4887 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1937 40),(R Z6266 u99 99),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R (R Z7437 u80 80) u99 99),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R (R Z4896 u12 12) u76 76),Z976,Z976⟩,⟨Z1968,(R Z6342 u80 80),Z1968,Z1968⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z7451 u28 28) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4162 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1222,Z5212,Z1222,Z1222⟩,⟨(R u107 Z2234 107),(R Z6754 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3207 126),(R (R Z7734 u28 28) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5401 u90 90),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u107 Z2438 107),Z6888,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3470⟩,⟨⟨Z705,(R (R (R Z4761 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨(R Z1759 u114 114),Z5728,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2679 56),Z7103,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3975 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5047,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6442,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7515 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4231 u114 114),Z270,Z270⟩,⟨(R (R Z1311 u28 28) u30 30),Z5264,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),(R Z6791 u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3319,(R Z7799 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨Z1614,Z5469,Z1614,Z1614⟩,⟨Z2507,(R Z6925 u99 99),Z2507,Z2507⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R (R Z4782 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1824 40),Z5779,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2735,(R Z7176 u85 85),Z2735,Z2735⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4018 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u85 85),(R (R Z5081 u84 84) u90 90),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u57 Z2100 57),(R Z6562 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4292 u90 90) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,Z5303,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),Z6814,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1657 u80 80),Z5600,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2584,Z6990,Z2584,Z2584⟩,Z3569⟩,⟨⟨Z864,(R (R (R Z4807 u12 12) u76 76) u114 114),Z864,Z864⟩,⟨(R (R Z1865 u99 99) u104 104),Z5974,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u62 Z2780 62),(R (R Z7300 u80 80) u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3782⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z5150 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u46 46),Z6731,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3106,(R (R Z7636 u85 85) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z333 71),Z4352,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1427,(R (R Z5357 u90 90) u114 114),Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6852,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩,⟨⟨Z647,(R (R Z4736 u12 12) u76 76),Z647,Z647⟩,⟨Z1720,Z5659,Z1720,Z1720⟩,⟨Z2657,(R Z7081 u80 80),Z2657,Z2657⟩,Z3632⟩,⟨⟨Z926,(R (R (R Z4853 u12 12) u76 76) u114 114),Z926,Z926⟩,⟨Z1914,(R Z6062 u28 28),Z1914,Z1914⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7401 u28 28) u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z983,(R Z4914 u84 84),Z983,Z983⟩,⟨(R Z1973 u104 104),Z6370,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2937 57),(R (R Z7472 u80 80) u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5218,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6760,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u63 Z3230 63),(R Z7744 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5410 u90 90),Z1553,Z1553⟩,⟨(R u40 Z2459 40),Z6892,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3495⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1763 u114 114),(R Z5739 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2684 56),Z7120,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3983 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R Z5060 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z6498,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7522 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,Z4239,Z289,Z289⟩,⟨Z1352,(R Z5271 u114 114),Z1352,Z1352⟩,⟨(R u107 Z2276 107),(R Z6799 u99 99),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,Z7817,Z3326,Z3326⟩⟩,⟨⟨Z473,Z4575,Z473,Z473⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3530⟩,⟨⟨Z782,(R (R (R Z4788 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨Z1828,(R Z5826 u114 114),Z1828,Z1828⟩,⟨(R Z2743 u61 61),(R Z7217 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z5096 u84 84) u114 114),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6650 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4306 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1379,(R Z5320 u90 90),Z1379,Z1379⟩,⟨Z2334,(R (R Z6819 u28 28) u85 85),Z2334,Z2334⟩,Z3380⟩,⟨⟨(R u107 Z538 107),(R Z4676 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1666 1),Z5613,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7012,Z2619,Z2619⟩,Z3579⟩,⟨⟨Z877,(R (R Z4831 u12 12) u76 76),Z877,Z877⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5990 u28 28),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7322 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z5174 u84 84),Z1182,Z1182⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨Z3118,(R (R Z7649 u28 28) u85 85),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5371 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6861,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨Z657,(R (R (R Z4745 u12 12) u76 76) u114 114),Z657,Z657⟩,⟨Z1729,(R Z5687 u114 114),Z1729,Z1729⟩,⟨(R Z2664 u99 99),(R Z7085 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3642⟩,⟨⟨Z943,(R (R Z4864 u12 12) u76 76),Z943,Z943⟩,⟨Z1922,(R Z6122 u85 85),Z1922,Z1922⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7412 u80 80),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z996 u28 28),(R (R Z4946 u90 90) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,Z6398,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7498,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1250 57),Z5240,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2253,Z6766,Z2253,Z2253⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7753 u28 28) u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4527,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u29 29),Z5447,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6897,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R (R Z4772 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u43 43),Z5761,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7133 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3990 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R (R Z5067 u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 Z2041 40),Z6518,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7528 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z293,(R Z4267 u90 90),Z293,Z293⟩,⟨Z1361,(R Z5286 u114 114),Z1361,Z1361⟩,⟨Z2285,Z6804,Z2285,Z2285⟩,Z3341⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4627 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1639,(R Z5494 u114 114),Z1639,Z1639⟩,⟨(R u121 Z2550 121),(R Z6949 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5841 u114 114),Z1833,Z1833⟩,⟨(R Z2766 u125 125),(R Z7255 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4031 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6702,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4326,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1386,(R Z5340 u90 90),Z1386,Z1386⟩,⟨(R Z2344 u125 125),Z6835,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3386⟩,⟨⟨Z621,(R Z4688 u114 114),Z621,Z621⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7055,Z2635,Z2635⟩,Z3611⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4838 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,Z6022,Z1894,Z1894⟩,⟨(R u126 Z2806 126),(R Z7340 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3805⟩⟩,⟨⟨⟨Z141,(R (R Z4128 u84 84) u90 90),Z141,Z141⟩,⟨Z1193,(R Z5193 u90 90),Z1193,Z1193⟩,⟨Z2187,Z6740,Z2187,Z2187⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7690 u28 28) u99 99),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4447 u114 114),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u93 Z1485 93),(R Z5378 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 Z2409 63),(R Z6868 u99 99),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3446⟩,⟨⟨Z683,(R (R (R Z4751 u12 12) u76 76) u84 84),Z683,Z683⟩,⟨Z1736,Z5698,Z1736,Z1736⟩,⟨Z2668,Z7091,Z2668,Z2668⟩,Z3649⟩,⟨⟨(R Z964 u84 84),(R (R Z4881 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1928 40),Z6162,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2877 u127 127),(R (R (R Z7424 u28 28) u80 80) u85 85),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),(R Z5030 u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6410 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2949 121),(R Z7508 u85 85),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z263,Z4215,Z263,Z263⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z6783 u28 28) u80 80),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3306 126),(R Z7765 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4536,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1590 93),Z5462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2503 u80 80),Z6918,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3512⟩,⟨⟨(R u71 Z745 71),(R (R Z4777 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1819 40),(R Z5768 u114 114),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7154 u99 99),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3727⟩⟩,⟨⟨⟨Z35,(R (R Z4006 u12 12) u76 76),Z35,Z35⟩,⟨Z1119,(R (R Z5073 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u40 Z2048 40),(R Z6538 u28 28),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7563,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4283 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1368,Z5294,Z1368,Z1368⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,Z3355⟩,⟨⟨Z493,(R Z4651 u114 114),Z493,Z493⟩,⟨(R Z1653 u80 80),Z5590,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2576,(R Z6976 u85 85),Z2576,Z2576⟩,Z3563⟩,⟨⟨(R u65 Z847 65),(R (R Z4802 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1858,(R Z5858 u114 114),Z1858,Z1858⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7293 u80 80),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4042 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5140 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6715,Z2151,Z2151⟩,⟨(R Z3092 u64 64),(R Z7614 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4346 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R (R Z5346 u90 90) u114 114),Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R Z6840 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3413⟩,⟨⟨Z632,Z4716,Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z5638 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7071 u80 80),Z2644,Z2644⟩,Z3616⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4845 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1902,Z6038,Z1902,Z1902⟩,⟨Z2825,(R Z7370 u99 99),Z2825,Z2825⟩,Z3823⟩⟩,⟨⟨⟨Z164,(R Z4146 u84 84),Z164,Z164⟩,⟨(R u56 Z1201 56),(R Z5201 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 Z2221 107),Z6746,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),(R Z7705 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4470,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u93 (R Z1498 u85 85) 93) u125 125),(R Z5393 u90 90),(R (R u93 (R Z1498 u85 85) 93) u125 125),(R (R u93 (R Z1498 u85 85) 93) u125 125)⟩,⟨Z2429,Z6884,Z2429,Z2429⟩,Z3455⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1749,(R Z5711 u114 114),Z1749,Z1749⟩,⟨(R u56 Z2673 56),(R Z7097 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3665⟩,⟨⟨Z969,(R (R (R Z4889 u12 12) u76 76) u114 114),Z969,Z969⟩,⟨(R Z1949 u46 46),(R Z6306 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2885 56),(R (R Z7445 u28 28) u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R (R Z4899 u12 12) u76 76),Z977,Z977⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u57 Z2933 57),(R (R Z7454 u80 80) u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4163 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z5214,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6756,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3208 126),(R Z7739 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4496,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R (R Z5403 u90 90) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),(R Z6889 u85 85),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3471⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,Z5730,Z1760,Z1760⟩,⟨Z2681,Z7104,Z2681,Z2681⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z5052,Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z6450 u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7516,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R Z4232 u114 114),Z271,Z271⟩,⟨(R Z1312 u28 28),Z5266,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2271 107),Z6793,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3321,(R Z7800 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z461 u12 12),Z4559,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6932 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩,⟨⟨Z774,(R (R (R Z4784 u12 12) u76 76) u90 90),Z774,Z774⟩,⟨(R u40 Z1825 40),Z5784,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2738,(R Z7181 u99 99),Z2738,Z2738⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4019 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u85 85),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6602 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),(R Z7581 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4296 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z6815,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3375⟩,⟨⟨Z531,Z4667,Z531,Z531⟩,⟨(R Z1658 u80 80),(R Z5602 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2585,(R (R Z6994 u28 28) u99 99),Z2585,Z2585⟩,Z3570⟩,⟨⟨Z868,(R (R Z4808 u12 12) u76 76),Z868,Z868⟩,⟨(R (R Z1866 u99 99) u104 104),Z5978,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2781 62),Z7309,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5151 u84 84) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6732,Z2164,Z2164⟩,⟨Z3115,(R Z7641 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z334,Z4362,Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5361 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z6856 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨Z652,(R (R Z4740 u12 12) u76 76),Z652,Z652⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨(R Z2660 u99 99),Z7082,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3633⟩,⟨⟨Z938,(R (R Z4854 u12 12) u76 76),Z938,Z938⟩,⟨Z1919,Z6098,Z1919,Z1919⟩,⟨Z2863,(R (R Z7404 u80 80) u99 99),Z2863,Z2863⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,(R (R Z4915 u84 84) u114 114),Z986,Z986⟩,⟨(R Z1974 u104 104),(R Z6374 u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2939 57),Z7490,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4183 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5220,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6761,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u63 Z3231 63),(R Z7746 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1560 63),(R Z5413 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2461,Z6893,Z2461,Z2461⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u114 114),(R Z5741 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2685 56),Z7124,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3984 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,(R Z5063 u84 84),Z1099,Z1099⟩,⟨(R (R Z2024 u99 99) u104 104),Z6502,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2963 121),(R Z7523 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4247,Z290,Z290⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨Z2279,Z6800,Z2279,Z2279⟩,⟨Z3328,(R Z7828 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4583,Z484,Z484⟩,⟨Z1633,(R Z5488 u114 114),Z1633,Z1633⟩,⟨(R u121 Z2544 121),(R (R Z6939 u80 80) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3531⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 Z1829 40),Z5833,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2744 u61 61),(R Z7220 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6666,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R (R Z7590 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4307 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1381,(R (R Z5321 u90 90) u114 114),Z1381,Z1381⟩,⟨Z2336,(R (R Z6822 u85 85) u99 99),Z2336,Z2336⟩,Z3382⟩,⟨⟨(R Z540 u76 76),(R Z4679 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z7018 u99 99),Z2620,Z2620⟩,Z3606⟩,⟨⟨Z879,(R (R (R Z4832 u12 12) u76 76) u114 114),Z879,Z879⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u62 Z2789 62),(R Z7325 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1184,(R (R Z5178 u84 84) u114 114),Z1184,Z1184⟩,⟨Z2183,Z6737,Z2183,Z2183⟩,⟨Z3119,(R (R Z7650 u28 28) u85 85),Z3119,Z3119⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4439,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5374 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2394 126),(R Z6863 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨Z663,(R (R Z4746 u12 12) u76 76),Z663,Z663⟩,⟨Z1732,Z5691,Z1732,Z1732⟩,⟨(R Z2665 u99 99),Z7086,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3644⟩,⟨⟨Z954,(R (R Z4866 u12 12) u76 76),Z954,Z954⟩,⟨Z1923,Z6126,Z1923,Z1923⟩,⟨(R Z2874 u120 120),(R (R Z7413 u28 28) u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),(R Z4960 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6402 u85 85),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2946 57),Z7499,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1251 57),(R Z5241 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2254,(R Z6779 u80 80),Z2254,Z2254⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7755 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4530 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1580 93),Z5452,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2486,Z6898,Z2486,Z2486⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R (R Z4773 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),(R Z5762 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7135 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3997 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5068 u84 84),Z1114,Z1114⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6526,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z294,(R Z4269 u90 90),Z294,Z294⟩,⟨(R Z1363 u28 28),Z5288,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),Z6805,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3351⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4635,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1641,(R Z5495 u114 114),Z1641,Z1641⟩,⟨(R u121 Z2551 121),Z6957,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3546⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1835 40),Z5848,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2767 u85 85) u125 125),(R Z7265 u99 99),(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4034 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6710,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7595 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4327,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1387,(R Z5342 u90 90),Z1387,Z1387⟩,⟨(R Z2345 u125 125),Z6837,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3388⟩,⟨⟨(R Z625 u29 29),Z4696,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),(R Z5632 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2637,(R Z7058 u28 28),Z2637,Z2637⟩,Z3613⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4839 u12 12) u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R Z7346 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3806⟩⟩,⟨⟨⟨Z160,(R Z4130 u84 84),Z160,Z160⟩,⟨(R u56 Z1195 56),(R Z5195 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2188,(R Z6741 u99 99),Z2188,Z2188⟩,⟨(R u126 Z3200 126),(R Z7693 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4450,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u93 (R Z1495 u85 85) 93) u125 125),(R Z5380 u90 90),(R (R u93 (R Z1495 u85 85) 93) u125 125),(R (R u93 (R Z1495 u85 85) 93) u125 125)⟩,⟨(R u63 Z2411 63),Z6879,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3451⟩,⟨⟨Z687,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z687,Z687⟩,⟨Z1739,Z5700,Z1739,Z1739⟩,⟨Z2670,Z7092,Z2670,Z2670⟩,Z3651⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z6190,Z1931,Z1931⟩,⟨(R u56 (R u40 Z2881 40) 56),(R (R (R Z7427 u80 80) u85 85) u99 99),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3895 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z7510 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,Z4221,Z267,Z267⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5256,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6785 u80 80),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7766 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z436,Z4539,Z436,Z436⟩,⟨(R u93 Z1591 93),Z5465,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6919,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3515⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,Z5772,Z1820,Z1820⟩,⟨Z2719,(R Z7156 u99 99),Z2719,Z2719⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4007 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R (R Z5075 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u40 Z2052 40),(R (R Z6542 u28 28) u99 99),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7564,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4286 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z6809,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R Z514 u12 12),(R Z4652 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1654,Z5593,Z1654,Z1654⟩,⟨Z2579,(R Z6979 u85 85),Z2579,Z2579⟩,Z3564⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,Z5864,Z1859,Z1859⟩,⟨Z2772,(R Z7294 u80 80),Z2772,Z2772⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4043 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5141 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),(R Z6716 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7616 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4347 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R Z5348 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R (R Z6841 u28 28) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3415⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1706 u99 99),(R Z5639 u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2646,(R (R Z7072 u28 28) u80 80),Z2646,Z2646⟩,Z3618⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4847 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1903,Z6046,Z1903,Z1903⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7377 u99 99),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3826⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4147 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u56 Z1202 56),(R (R Z5202 u90 90) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2222 107),Z6747,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3204 126),(R Z7717 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4475,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 (R Z1499 u85 85) 93) u125 125),(R Z5395 u90 90),(R (R u93 (R Z1499 u85 85) 93) u125 125),(R (R u93 (R Z1499 u85 85) 93) u125 125)⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,Z3456⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1751,Z5715,Z1751,Z1751⟩,⟨Z2675,Z7098,Z2675,Z2675⟩,Z3670⟩,⟨⟨Z971,(R (R (R Z4890 u12 12) u76 76) u114 114),Z971,Z971⟩,⟨Z1955,(R (R Z6309 u28 28) u80 80),Z1955,Z1955⟩,⟨(R u56 (R u40 Z2888 40) 56),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z4904 u84 84),Z980,Z980⟩,⟨(R Z1971 u104 104),Z6358,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2935 57),(R (R Z7461 u80 80) u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4167 u84 84) u114 114),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5215,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6757 u99 99),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3209 126),(R Z7740 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4498,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),(R (R Z5404 u90 90) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u127 127),Z6890,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3472⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1761 u114 114),(R Z5732 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2682,(R Z7107 u85 85),Z2682,Z2682⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z5057 u84 84) u90 90),Z1095,Z1095⟩,⟨(R u71 Z2018 71),(R Z6486 u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7520,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,Z4236,Z287,Z287⟩,⟨(R (R Z1314 u28 28) u30 30),Z5269,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),Z6795,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z7801 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z462 u12 12),Z4563,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5482 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6933 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3527⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1826,(R Z5817 u114 114),Z1826,Z1826⟩,⟨(R Z2740 u61 61),(R (R Z7195 u80 80) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4022 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u85 85),(R (R Z5083 u84 84) u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u121 Z2115 121),Z6626,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7586,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4297 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R Z5317 u90 90),Z1376,Z1376⟩,⟨Z2323,Z6816,Z2323,Z2323⟩,Z3376⟩,⟨⟨(R u107 Z532 107),Z4668,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1659,Z5609,Z1659,Z1659⟩,⟨Z2586,(R Z6997 u28 28),Z2586,Z2586⟩,Z3572⟩,⟨⟨Z873,(R (R Z4809 u12 12) u76 76),Z873,Z873⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5982 u85 85),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7313 u99 99),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4099 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5155 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R Z6733 u80 80),Z2175,Z2175⟩,⟨Z3116,(R (R Z7646 u28 28) u85 85),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z335 7),Z4363,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5366 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6859,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨Z653,(R (R Z4741 u12 12) u76 76),Z653,Z653⟩,⟨Z1724,Z5670,Z1724,Z1724⟩,⟨(R Z2662 u99 99),(R Z7083 u85 85),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3635⟩,⟨⟨Z940,(R (R (R Z4862 u12 12) u76 76) u114 114),Z940,Z940⟩,⟨Z1920,Z6114,Z1920,Z1920⟩,⟨Z2864,(R Z7407 u80 80),Z2864,Z2864⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z4921 u90 90),Z989,Z989⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5237,Z1235,Z1235⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6762,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7750 u28 28) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4515,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1571 63),(R Z5437 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u40 Z2463 40),(R Z6894 u99 99),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R (R Z4769 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),Z5743,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2700,(R Z7129 u28 28),Z2700,Z2700⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),(R Z5065 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6506 u99 99),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7524 u28 28) u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z291,(R Z4255 u90 90),Z291,Z291⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨Z2280,Z6802,Z2280,Z2280⟩,⟨Z3335,(R Z7832 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4584,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1634,Z5490,Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z6947 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3533⟩,⟨⟨Z811,(R (R (R Z4791 u12 12) u76 76) u90 90),Z811,Z811⟩,⟨(R u40 Z1830 40),(R Z5838 u114 114),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2746,(R Z7241 u99 99),Z2746,Z2746⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z5120 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6670,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4318,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,(R Z5323 u90 90),Z1384,Z1384⟩,⟨Z2339,(R Z6829 u28 28),Z2339,Z2339⟩,Z3384⟩,⟨⟨Z599,(R Z4686 u114 114),Z599,Z599⟩,⟨(R u1 Z1674 1),(R Z5626 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z7020 u99 99),Z2623,Z2623⟩,Z3609⟩,⟨⟨Z882,(R (R Z4834 u12 12) u76 76),Z882,Z882⟩,⟨Z1879,(R Z6002 u99 99),Z1879,Z1879⟩,⟨(R u62 Z2790 62),(R Z7335 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1189 56),(R (R Z5181 u84 84) u114 114),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2185,(R Z6738 u28 28),Z2185,Z2185⟩,⟨Z3120,(R (R Z7667 u85 85) u99 99),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z339 7),Z4443,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5375 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z6865 u99 99),Z2401,Z2401⟩,Z3441⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4747 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1734,(R Z5694 u114 114),Z1734,Z1734⟩,⟨Z2666,Z7087,Z2666,Z2666⟩,Z3645⟩,⟨⟨Z956,(R (R (R Z4877 u12 12) u76 76) u114 114),Z956,Z956⟩,⟨Z1924,(R Z6130 u28 28),Z1924,Z1924⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7416 u80 80) u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,Z5010,Z1046,Z1046⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6406,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2947 57),(R Z7501 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5242,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2256,(R Z6780 u80 80),Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R Z7757 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4531 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),Z5457,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2501 u104 104),Z6899,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R (R Z4774 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z5764,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7145 u99 99),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5069 u84 84),Z1115,Z1115⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6530,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z295,(R Z4271 u90 90),Z295,Z295⟩,⟨(R Z1364 u28 28),Z5290,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z6806 u85 85),Z2295,Z2295⟩,Z3352⟩,⟨⟨(R Z491 u90 90),Z4643,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,(R Z5497 u114 114),Z1643,Z1643⟩,⟨(R Z2556 u114 114),(R Z6961 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3547⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1836 40),(R Z5853 u114 114),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2769 u85 85) u125 125),(R Z7274 u99 99),(R (R Z2769 u85 85) u125 125),(R (R Z2769 u85 85) u125 125)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4035 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5133 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4339,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R Z5344 u90 90),Z1388,Z1388⟩,⟨(R Z2346 u125 125),Z6838,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3390⟩,⟨⟨(R u93 Z628 93),Z4704,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1695 65),Z5634,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R Z7068 u80 80),Z2640,Z2640⟩,Z3614⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4842 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1898,Z6029,Z1898,Z1898⟩,⟨(R u126 Z2818 126),(R (R Z7355 u28 28) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3808⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4138 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u56 Z1197 56),(R Z5198 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2216 107),Z6744,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3201 126),(R Z7695 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4455,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5390 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2423 u43 43),Z6881,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3452⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1740,Z5703,Z1740,Z1740⟩,⟨(R u56 Z2671 56),Z7094,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3661⟩,⟨⟨(R Z967 u84 84),(R (R Z4884 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1936 40),(R Z6194 u28 28),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u56 Z2882 56),(R (R Z7434 u28 28) u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5036 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z6422 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7512 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,Z4223,Z268,Z268⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5261,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z6786 u80 80) u99 99),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3317,(R Z7768 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z440,Z4546,Z440,Z440⟩,⟨(R Z1604 u127 127),Z5466,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6920 u85 85),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3517⟩,⟨⟨(R u71 Z748 71),(R (R Z4779 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R Z5775 u114 114),Z1822,Z1822⟩,⟨Z2722,Z7167,Z2722,Z2722⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1123 u85 85),(R (R Z5078 u84 84) u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2083,(R Z6546 u28 28),Z2083,Z2083⟩,⟨Z3018,Z7566,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),(R Z4287 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1370,(R Z5299 u114 114),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6811 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4654,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1655 u80 80),Z5594,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2581,(R Z6980 u85 85),Z2581,Z2581⟩,Z3566⟩,⟨⟨(R u65 Z853 65),(R (R Z4805 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,Z5957,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z7295 u80 80) u85 85),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5146 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z6718,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7630,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4348 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,(R Z5350 u90 90),Z1392,Z1392⟩,⟨(R u126 Z2382 126),(R Z6844 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3417⟩,⟨⟨(R u93 Z641 93),(R (R Z4734 u12 12) u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨Z2648,(R Z7078 u80 80),Z2648,Z2648⟩,Z3619⟩,⟨⟨Z917,(R (R Z4849 u12 12) u76 76),Z917,Z917⟩,⟨Z1905,(R Z6054 u85 85),Z1905,Z1905⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7398 u80 80),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4151 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1203,(R Z5204 u90 90),Z1203,Z1203⟩,⟨(R u107 Z2225 107),Z6748,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3205 126),Z7728,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4490 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5397 u90 90) u114 114),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u107 Z2432 107),(R Z6886 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3458⟩,⟨⟨Z703,(R (R (R Z4758 u12 12) u76 76) u84 84),Z703,Z703⟩,⟨Z1753,Z5725,Z1753,Z1753⟩,⟨(R u56 Z2677 56),Z7099,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3672⟩,⟨⟨Z973,(R (R (R Z4892 u12 12) u76 76) u114 114),Z973,Z973⟩,⟨Z1957,(R (R Z6310 u28 28) u80 80),Z1957,Z1957⟩,⟨(R u56 (R u40 Z2890 40) 56),(R (R Z7447 u28 28) u80 80),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27567 ok27567)
