import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21988 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043699256020504772672) (lf 155653) (lf 155653)) (node (lf 105565532897432) (lf 134706147213400) (lf 105565532897432) (lf 105565532897432)) (lf 15101321435) (lf 3457357)) (node (node (lf 3288473609) (lf 134700106678280) (lf 3288473609) (lf 3288473609)) (node (lf 117111478853765) (lf 855785093665898508) (lf 117111478853765) (lf 117111478853765)) (lf 16711999717) (lf 139648178307096)) (node (node (lf 4228128799) (lf 16845832214) (lf 4228128799) (lf 4228128799)) (node (lf 990904631520952460) (lf 999890383050309670) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523800679) (lf 125358016593996)) (node (node (lf 26941055131661) (lf 134701315194918) (lf 26941055131661) (lf 26941055131661)) (lf 12544200349672429731908) (lf 3383707) (lf 7822338321638029361206))) (node (node (node (lf 1409359877) (lf 9150539933640156676168) (lf 1409359877) (lf 1409359877)) (node (lf 106115691372703) (lf 936838887815544840) (lf 106115691372703) (lf 106115691372703)) (lf 53332690018385) (lf 3408225)) (node (node (lf 10182981044251920580612) (lf 134703328296968) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1468229558850871362) (lf 104465953177622) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 893005) (lf 9371810764144247308312)) (node (node (lf 87046201075363972919787536) (lf 1130496975293464602) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 16040730831) (lf 936856480001851440) (lf 16040730831) (lf 16040730831)) (lf 25233924184) (lf 7822239236948668891180)) (node (node (lf 3154468903) (lf 16845832240) (lf 3154468903) (lf 3154468903)) (lf 135254830104774) (lf 3293455) (lf 8486529194683838267446))) (node (node (node (lf 1188989885655154697) (lf 8265123241897275113548) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 140750441922748) (lf 130854232637448) (lf 140750441922748) (lf 140750441922748)) (lf 843875) (lf 3244399)) (node (node (lf 18143619768329) (lf 137998104789004) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933166948361) (lf 122058139484192) (lf 48933166948361) (lf 48933166948361)) (lf 2105583) (lf 112161729380396)) (node (node (lf 6778298403) (lf 16845832224) (lf 6778298403) (lf 6778298403)) (node (lf 123709085573321) (lf 108863999901766) (lf 123709085573321) (lf 123709085573321)) (lf 2089087) (lf 8486367059599694495788)) (node (node (lf 1369129474381430800) (lf 1130512370872401982) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 52232909905947) (lf 3309863) (lf 139651399532616))) (node (node (node (lf 385055) (lf 9150593983432754987092) (lf 385055) (lf 385055)) (node (lf 8338874188302428700867) (lf 6051198665889813790732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892455) (lf 3375485)) (node (node (lf 14698111123) (lf 137998641790996) (lf 14698111123) (lf 14698111123)) (node (lf 119860593524939) (lf 855774095059959844) (lf 119860593524939) (lf 119860593524939)) (lf 2023635) (lf 1835104)) (node (node (lf 127005875298467) (lf 1103492970386636836) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745107) (lf 936856480538820676) (lf 1745107) (lf 1745107)) (lf 17249018081) (lf 9371981911925203976236)) (node (node (lf 11437512784544503578646) (lf 1103512763743715396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321741) (lf 3244351) (lf 136354072559706)))) (node (node (node (node (lf 548883) (lf 8265096213702441074752) (lf 548883) (lf 548883)) (node (lf 136352328261784) (lf 101165002031112) (lf 136352328261784) (lf 136352328261784)) (lf 140202833862863) (lf 3342673)) (node (node (lf 5436219409) (lf 137999044263944) (lf 5436219409) (lf 5436219409)) (node (lf 125908377182341) (lf 101165002129428) (lf 125908377182341) (lf 125908377182341)) (lf 2040037) (lf 7822239225953552613400)) (node (node (lf 6375596059) (lf 134703730999318) (lf 6375596059) (lf 6375596059)) (node (lf 5436465223) (lf 101166478983210) (lf 5436465223) (lf 5436465223)) (lf 2040055) (lf 126458065109076)) (node (node (lf 59926672416805) (lf 138000118186026) (lf 59926672416805) (lf 59926672416805)) (lf 117112149942421) (lf 3260681) (lf 9371864823832450269238))) (node (node (node (lf 4630618117) (lf 8412724213885960978504) (lf 4630618117) (lf 4630618117)) (node (lf 140200551833775) (lf 936839987327189000) (lf 140200551833775) (lf 140200551833775)) (lf 53332287299617) (lf 3375461)) (node (node (lf 14295441557) (lf 134703730999304) (lf 14295441557) (lf 14295441557)) (node (lf 15503777987) (lf 130854232637462) (lf 15503777987) (lf 15503777987)) (lf 7315497005) (lf 8043735262827291246616)) (node (node (lf 2886000675) (lf 1130511268944838682) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 122052099637296) (lf 14966972615) (lf 14966972615)) (lf 893021) (lf 109962706092076)) (node (node (lf 7449468967) (lf 134703730999344) (lf 7449468967) (lf 7449468967)) (lf 66526426865737) (lf 3227927) (lf 112163071557696))) (node (node (node (lf 9887797121270329483268) (lf 8412724216084984234060) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 5033730115) (lf 107758045659144) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 3359091)) (node (node (lf 48930482233365) (lf 1130512367516958732) (lf 48930482233365) (lf 48930482233365)) (node (lf 13490512069) (lf 891820483057057824) (lf 13490512069) (lf 13490512069)) (lf 974947) (lf 136350985551916)) (node (node (lf 125905692565637) (lf 138001997414432) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027432137) (lf 114361558040656) (lf 14027432137) (lf 14027432137)) (lf 1720444884563509310) (lf 8265042159511796252716)) (node (node (lf 12282388643) (lf 134702925807678) (lf 12282388643) (lf 12282388643)) (lf 12765570287955625000986) (lf 3178801) (lf 125358016593996))) (node (node (node (lf 1302673) (lf 9371981933915436531796) (lf 1302673) (lf 1302673)) (node (lf 55530505183301) (lf 828743704692031500) (lf 55530505183301) (lf 55530505183301)) (lf 65427854647335) (lf 3473789)) (node (node (lf 12684845197) (lf 1130514567077117972) (lf 12684845197) (lf 12684845197)) (node (lf 44535388921925) (lf 891802892078989348) (lf 44535388921925) (lf 44535388921925)) (lf 2056371) (lf 2080894)) (node (node (lf 126456052433063) (lf 1130525563267301412) (lf 126456052433063) (lf 126456052433063)) (node (lf 1794259) (lf 7674755370644922777670) (lf 1794259) (lf 1794259)) (lf 17248821441) (lf 116560447045686)) (node (node (lf 135802505339063) (lf 1130517868967493702) (lf 135802505339063) (lf 135802505339063)) (lf 14832853197) (lf 3408193) (lf 136354475212896)))) (node (node (node (node (lf 1335429) (lf 9150566950839874437184) (lf 1335429) (lf 1335429)) (node (lf 1564735) (lf 114354578178056) (lf 1564735) (lf 1564735)) (lf 140202699612367) (lf 3473749)) (node (node (lf 1543675923) (lf 137999715434504) (lf 1543675923) (lf 1543675923)) (node (lf 8412670170696942895236) (lf 7674755343157132083220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976907) (lf 9371765728147973521432)) (node (node (lf 12819095707) (lf 16442392598) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 882798991359115306) (lf 6375989323) (lf 6375989323)) (lf 17114783927) (lf 125359358771296)) (node (node (lf 103365704237196) (lf 1130512369530224682) (lf 103365704237196) (lf 103365704237196)) (lf 9003002017000365523092) (lf 3195149) (lf 8486457137089800208438))) (node (node (node (lf 11074117765) (lf 9150620998433449492552) (lf 11074117765) (lf 11074117765)) (node (lf 1144019871287656606) (lf 93464394285064) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1153045214564942032) (lf 3506533)) (node (node (lf 1252017190694215698) (lf 16442392584) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 44535120453701) (lf 936857579513495574) (lf 44535120453701) (lf 44535120453701)) (lf 8523735119) (lf 8412697165899917639704)) (node (node (lf 15235063971) (lf 1130517866014703642) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 909831590682116158) (lf 53331750395977) (lf 53331750395977)) (lf 2056381) (lf 123156845821996)) (node (node (lf 16040452267) (lf 16442392624) (lf 16040452267) (lf 16040452267)) (lf 53332287234073) (lf 3195163) (lf 125357211287616))) (node (node (node (lf 112711552868493) (lf 9371972922318135263308) (lf 112711552868493) (lf 112711552868493)) (node (lf 13624713411) (lf 999907975236206600) (lf 13624713411) (lf 13624713411)) (lf 1603340847750594596) (lf 3408249)) (node (node (lf 1253524) (lf 134700106694676) (lf 1253524) (lf 1253524)) (node (lf 6107537483) (lf 936857579513495584) (lf 6107537483) (lf 6107537483)) (lf 811059) (lf 116560447045686)) (node (node (lf 125355399856260) (lf 16845045792) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206729) (lf 130854232637528) (lf 15101206729) (lf 15101206729)) (lf 9445881521099734106302) (lf 8265060173910305767468)) (node (node (lf 20669939748) (lf 1103490773510832196) (lf 20669939748) (lf 20669939748)) (lf 9224371956933029675210) (lf 3309873) (lf 119860995244116))) (node (node (node (lf 1695903) (lf 9371972930014716657754) (lf 1695903) (lf 1695903)) (node (lf 117111478853827) (lf 7453151215494289850380) (lf 117111478853827) (lf 117111478853827)) (lf 15504007335) (lf 3383707)) (node (node (lf 103364428988556) (lf 137999044263958) (lf 103364428988556) (lf 103364428988556)) (node (lf 100344827939107644646129676) (lf 909828290939273254) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9224480056518695862450) (lf 136352327729216)) (node (node (lf 96218878664867) (lf 1130507971215212582) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698569875) (lf 999907975236354118) (lf 14698569875) (lf 14698569875)) (lf 3219847) (lf 126456051843126)) (node (node (lf 1107989974287311026) (lf 1130517869235929162) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 1843421) (lf 3162439) (lf 136354877866086)))) (node (node (node (node (lf 1597603) (lf 9150620994035402981440) (lf 1597603) (lf 1597603)) (node (lf 11732696719620923834398) (lf 114354578259976) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 9371954918371161129118) (lf 3391835)) (node (node (lf 14161240211) (lf 16844718088) (lf 14161240211) (lf 14161240211)) (node (lf 1468216364308684866) (lf 12348293142) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1630363545496207434) (lf 139648178307096)) (node (node (lf 53330676293657) (lf 137999044313114) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449862223) (lf 122058139484208) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 139653278580836)) (node (node (lf 3288719403) (lf 134701583630378) (lf 3288719403) (lf 3288719403)) (lf 14899888326) (lf 3162383) (lf 8412724203990356328502))) (node (node (node (lf 13221798021) (lf 8265096220299510841420) (lf 13221798021) (lf 13221798021)) (node (lf 35738356162593) (lf 5905973256) (lf 35738356162593) (lf 35738356162593)) (lf 140752589668560) (lf 3359083)) (node (node (lf 1253401) (lf 138004682096648) (lf 1253401) (lf 1253401)) (node (lf 44535120453641) (lf 1071957876719599642) (lf 44535120453641) (lf 44535120453641)) (lf 16040911055) (lf 9371972893730832941080)) (node (node (lf 12013887651) (lf 137999715434528) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502259728) (lf 1071961177267748926) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007261) (lf 139649520484396)) (node (node (lf 1071961176664260774) (lf 134704134553680) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 52233044189259) (lf 3277089) (lf 116561655005256))) (node (node (node (lf 918828891648401540) (lf 8486484175180238897236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 14161600707) (lf 130849266401288) (lf 14161600707) (lf 14161600707)) (lf 15369789637) (lf 3506553)) (node (node (lf 155033153003538) (lf 1103473178103300116) (lf 155033153003538) (lf 155033153003538)) (node (lf 120410282221763) (lf 90165859450916) (lf 120410282221763) (lf 120410282221763)) (lf 2007251) (lf 1638472)) (node (node (lf 1324087980348203042) (lf 137999715532836) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8265082710607389065360) (lf 999903577189843006) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2105599) (lf 8265096202707324796972)) (node (node (lf 1499191) (lf 1130517868833275972) (lf 1499191) (lf 1499191)) (lf 6510321755) (lf 3473717) (lf 136353669906516))) (node (node (node (lf 1140957193) (lf 9150621011627589025888) (lf 1140957193) (lf 1140957193)) (node (lf 125908377182403) (lf 8781316788803793485836) (lf 125908377182403) (lf 125908377182403)) (lf 15503777959) (lf 94568200896536)) (node (node (lf 120958896734348) (lf 137999849668630) (lf 120958896734348) (lf 120958896734348)) (node (lf 112713566560397) (lf 7305793449980110340134) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 136352864600136)) (node (node (lf 11544125602) (lf 1103492970520854566) (lf 11544125602) (lf 11544125602)) (node (lf 51132995624981) (lf 1071971067906162768) (lf 51132995624981) (lf 51132995624981)) (lf 3285391) (lf 8265042165009354391606)) (node (node (lf 106115288719513) (lf 1130534361910591562) (lf 106115288719513) (lf 106115288719513)) (lf 1826911) (lf 3293511) (lf 8265042170506912530496))))) (node (node (node (node (node (lf 286725) (lf 8412634137495366893632) (lf 286725) (lf 286725)) (node (lf 136352328261814) (lf 138004682096728) (lf 136352328261814) (lf 136352328261814)) (lf 15101321423) (lf 3490125)) (node (node (lf 5435957257) (lf 137998641561608) (lf 5435957257) (lf 5435957257)) (node (lf 125908377247941) (lf 7453340366678639755276) (lf 125908377247941) (lf 125908377247941)) (lf 15504023753) (lf 6715389545532692463640)) (node (node (lf 6375612447) (lf 138001460477974) (lf 6375612447) (lf 6375612447)) (node (lf 990906280989720716) (lf 1071947978161979430) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523800631) (lf 136353133035596)) (node (node (lf 59926672416811) (lf 137999850078246) (lf 59926672416811) (lf 59926672416811)) (lf 12544200349672429731860) (lf 3178761) (lf 8043699250522946633782))) (node (node (node (lf 2483101701) (lf 9371900862525073948744) (lf 2483101701) (lf 2483101701)) (node (lf 140200686117047) (lf 90165859352584) (lf 140200686117047) (lf 140200686117047)) (lf 53332690018337) (lf 3440993)) (node (node (lf 10268876947) (lf 138001863180296) (lf 10268876947) (lf 10268876947)) (node (lf 13490512067) (lf 111063023042582) (lf 13490512067) (lf 13490512067)) (lf 892973) (lf 8412616101106624823320)) (node (node (lf 1335331) (lf 137999044444186) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 107758045659184) (lf 13893198023) (lf 13893198023)) (lf 1153058410315284664) (lf 8264961094718503436332)) (node (node (lf 4228243499) (lf 138001460478000) (lf 4228243499) (lf 4228243499)) (lf 53332287332425) (lf 3326223) (lf 9371972910223507357750))) (node (node (node (lf 1155085) (lf 8412697194487219961932) (lf 1155085) (lf 1155085)) (node (lf 140750441906360) (lf 104459510726664) (lf 140750441906360) (lf 140750441906360)) (lf 15504023779) (lf 3285391)) (node (node (lf 48930482233367) (lf 1130494775330652172) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933703852041) (lf 936853181466918944) (lf 48933703852041) (lf 48933703852041)) (lf 1958097) (lf 116559775957036)) (node (node (lf 6778363941) (lf 138001460477984) (lf 6778363941) (lf 6778363941)) (node (lf 14027448521) (lf 999907981276201030) (lf 14027448521) (lf 14027448521)) (lf 69826438225983) (lf 9150449846254446313516)) (node (node (lf 1466419) (lf 1103492972131467326) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 3195179) (lf 116561923440716))) (node (node (node (lf 647199) (lf 9371954912317672259668) (lf 647199) (lf 647199)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (lf 61029808365607) (lf 3391869)) (node (node (lf 119857371898002) (lf 1130507970007253012) (lf 119857371898002) (lf 119857371898002)) (node (lf 119860459299010) (lf 7305793448880598712356) (lf 119860459299010) (lf 119860459299010)) (lf 2023603) (lf 1867876)) (node (node (lf 100067236438178) (lf 1130514568150859812) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698586323) (lf 8191291225207982391364) (lf 14698586323) (lf 14698586323)) (lf 17249018049) (lf 105565330604086)) (node (node (lf 105015777091763) (lf 1130534361507938372) (lf 105015777091763) (lf 105015777091763)) (lf 6241820749) (lf 3277119) (lf 139652607492186)))) (node (node (node (node (lf 548899) (lf 8412670166292385923136) (lf 548899) (lf 548899)) (node (lf 12953559213) (lf 12348211208) (lf 12953559213) (lf 12953559213)) (lf 14967070927) (lf 3277139)) (node (node (lf 14026940557) (lf 16441933832) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172896167502018) (lf 936830091722489876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876169) (lf 8043600154838469885976)) (node (node (lf 4228112407) (lf 138002265882646) (lf 4228112407) (lf 4228112407)) (node (lf 6376005711) (lf 1071957877793341482) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 136353669906516)) (node (node (lf 95119232770189) (lf 138001058709546) (lf 95119232770189) (lf 95119232770189)) (lf 1098999269653364932) (lf 3293449) (lf 8043735279319965663286))) (node (node (node (lf 4630683653) (lf 9150593976835685220424) (lf 4630683653) (lf 4630683653)) (node (lf 140200551833759) (lf 93461709930504) (lf 140200551833759) (lf 140200551833759)) (lf 12986944728738600517712) (lf 3391845)) (node (node (lf 14295408773) (lf 138002265882632) (lf 14295408773) (lf 14295408773)) (node (lf 15503843527) (lf 999903577189629974) (lf 15503843527) (lf 15503843527)) (lf 1957999) (lf 8412670144302153367576)) (node (node (lf 11208532131) (lf 1130512368456482842) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 130849266401328) (lf 16040714439) (lf 16040714439)) (lf 25502253148) (lf 112161729380396)) (node (node (lf 7449600047) (lf 138002265882672) (lf 7449600047) (lf 7449600047)) (lf 48933972287513) (lf 3277079) (lf 116561118134336))) (node (node (node (lf 9731940485) (lf 9150593979034708475980) (lf 9731940485) (lf 9731940485)) (node (lf 5570601027) (lf 999906875724562440) (lf 5570601027) (lf 5570601027)) (lf 15504007331) (lf 3506547)) (node (node (lf 48929945329673) (lf 134699570364428) (lf 48929945329673) (lf 48929945329673)) (node (lf 14027399367) (lf 936856480001851424) (lf 14027399367) (lf 14027399367)) (lf 974931) (lf 139649520484396)) (node (node (lf 94569074278532) (lf 138002265882656) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206733) (lf 999913478834339920) (lf 15101206733) (lf 15101206733)) (lf 140204310388927) (lf 9150485875051465343020)) (node (node (lf 12282388627) (lf 138001460691006) (lf 12282388627) (lf 12282388627)) (lf 122610245066955) (lf 3211569) (lf 126457528238156))) (node (node (node (lf 1433745) (lf 9372062998708729348180) (lf 1433745) (lf 1433745)) (node (lf 55531042054213) (lf 7010429357724455305228) (lf 55531042054213) (lf 55531042054213)) (lf 13208400242012121219142) (lf 3506557)) (node (node (lf 14832328845) (lf 1103496267847827476) (lf 14832328845) (lf 14832328845)) (node (lf 42336231399437) (lf 936838888352776228) (lf 42336231399437) (lf 42336231399437)) (lf 1859795) (lf 116561118134336)) (node (node (lf 1035927981531652258) (lf 1130534359360454692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 8191264204709729747014) (lf 1728707) (lf 1728707)) (lf 3162371) (lf 119858981978166)) (node (node (lf 135802102669479) (lf 134703462678598) (lf 135802102669479) (lf 135802102669479)) (lf 1810651) (lf 3440961) (lf 139653010145376)))) (node (node (node (node (lf 1597573) (lf 8412724209487914467392) (lf 1597573) (lf 1597573)) (node (lf 69823350956087) (lf 12348293128) (lf 69823350956087) (lf 69823350956087)) (lf 140202699612319) (lf 3490133)) (node (node (lf 5570207763) (lf 137999849668616) (lf 5570207763) (lf 5570207763)) (node (lf 8412670172896167501956) (lf 8191291198819703324692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7315480619) (lf 109961363914776)) (node (node (lf 14966579355) (lf 16845045782) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 891806190613872682) (lf 7449731147) (lf 7449731147)) (lf 2023655) (lf 136354475212896)) (node (node (lf 846771849111306380) (lf 1103492970789290026) (lf 846771849111306380) (lf 846771849111306380)) (lf 14967005383) (lf 3244301) (lf 9150539923744552026166))) (node (node (node (lf 13221601413) (lf 9371981927318366765128) (lf 13221601413) (lf 13221601413)) (node (lf 1144019871287591070) (lf 107756703318024) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 123709958095056) (lf 3539301)) (node (node (lf 1252030384833749010) (lf 16845045768) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 48933166964805) (lf 855785094605422618) (lf 48933166964805) (lf 48933166964805)) (lf 69826438291535) (lf 8412724187497681911832)) (node (node (lf 11476983971) (lf 137999044771866) (lf 11476983971) (lf 11476983971)) (node (lf 101553310987325458780586000) (lf 936853188446388286) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105589) (lf 125355869110316)) (node (node (lf 12819226791) (lf 16845045808) (lf 12819226791) (lf 12819226791)) (lf 66526963769369) (lf 3244315) (lf 126456722931776))) (node (node (node (lf 11610988677) (lf 9371981929517390020684) (lf 11610988677) (lf 11610988677)) (node (lf 14161584323) (lf 114355115524104) (lf 14161584323) (lf 14161584323)) (lf 1603336999258325028) (lf 3424633)) (node (node (lf 12349284500) (lf 137998641578004) (lf 12349284500) (lf 12349284500)) (node (lf 6107553867) (lf 108857557303328) (lf 6107553867) (lf 6107553867)) (lf 679987) (lf 123157516910646)) (node (node (lf 1026915284114751620) (lf 138003608223776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085524113) (lf 1071978769453793374) (lf 123709085524113) (lf 123709085524113)) (lf 9445881521099733975230) (lf 8412634126500250615852)) (node (node (lf 20669939732) (lf 1130512371275055172) (lf 20669939732) (lf 20669939732)) (lf 9224371956933029675162) (lf 3326257) (lf 123159530176596))) (node (node (node (lf 1695919) (lf 9372063002007264231514) (lf 1695919) (lf 1695919)) (node (lf 125907571876035) (lf 7674512144379207122956) (lf 125907571876035) (lf 125907571876035)) (lf 16040911047) (lf 3408255)) (node (node (lf 120956615032972) (lf 16844587030) (lf 120956615032972) (lf 120956615032972)) (node (lf 100344827939109294114897932) (lf 101166210547750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2040053) (lf 112163608428616)) (node (node (lf 95669055742114) (lf 1103489671985922086) (lf 95669055742114) (lf 95669055742114)) (node (lf 1744981) (lf 8191291228506517274698) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 136351656640566)) (node (node (lf 1107986675685277862) (lf 134703731114058) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14832804045) (lf 3211591) (lf 139653412798566)))) (node (node (node (node (lf 106663500726404) (lf 9150503904843137646664) (lf 106663500726404) (lf 106663500726404)) (node (lf 96114251527134608588390430) (lf 5905842184) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1843297) (lf 3440987)) (node (node (lf 945853788618653843) (lf 16443179016) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12027736546106405347394) (lf 90165859352598) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1630362445313294378) (lf 8043645190834743672856)) (node (node (lf 10625612834976808763408) (lf 1103472078994309146) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14027448523) (lf 130854232637488) (lf 14027448523) (lf 14027448523)) (lf 206716307161176) (lf 139654620758136)) (node (node (lf 3288719399) (lf 138000118513706) (lf 3288719399) (lf 3288719399)) (lf 16510599378) (lf 3211535) (lf 8486511180285328752694))) (node (node (node (lf 1188963496839159812) (lf 8412670172889455689804) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 175926223028272) (lf 104465953177608) (lf 175926223028272) (lf 175926223028272)) (lf 140752589652176) (lf 3391851)) (node (node (lf 18143619768341) (lf 1103463281961631756) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933166964745) (lf 8191210137324945391642) (lf 48933166964745) (lf 48933166964745)) (lf 17114718415) (lf 1409068)) (node (node (lf 15235113123) (lf 137999849668640) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632368042000) (lf 891820490707484740) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007229) (lf 7822284272944942678060)) (node (node (lf 11215908654132681342992) (lf 16443179096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 52233044189211) (lf 3162407) (lf 123158724870216))) (node (node (node (lf 253969) (lf 9150566961834990714964) (lf 253969) (lf 253969)) (node (lf 15235342531) (lf 666609712141336588) (lf 15235342531) (lf 15235342531)) (lf 15369789605) (lf 3539321)) (node (node (lf 1270064574955216914) (lf 1130494775867523092) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 120410416439491) (lf 855785095276511268) (lf 120410416439491) (lf 120410416439491)) (lf 2007219) (lf 1671244)) (node (node (lf 1324114368627269666) (lf 1130507971080994852) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1728595) (lf 7674737355146901635140) (lf 1728595) (lf 1728595)) (lf 17249067233) (lf 9150539918246993887276)) (node (node (lf 34638307680295) (lf 134703328460868) (lf 34638307680295) (lf 34638307680295)) (lf 6241869909) (lf 3506485) (lf 139652204838996))) (node (node (node (lf 3288473613) (lf 9372063005305799114848) (lf 3288473613) (lf 3288473613)) (node (lf 117111747322053) (lf 738667310608580620) (lf 117111747322053) (lf 117111747322053)) (lf 131407143297191) (lf 1245208)) (node (node (lf 1302559) (lf 138000118136854) (lf 1302559) (lf 1302559)) (node (lf 114912724033677) (lf 7674728331454972461094) (lf 114912724033677) (lf 114912724033677)) (lf 8523817079) (lf 139651399532616)) (node (node (lf 11678343330) (lf 1130514568285077542) (lf 11678343330) (lf 11678343330)) (node (lf 51133264076869) (lf 1071978764487606360) (lf 51133264076869) (lf 51133264076869)) (lf 3293443) (lf 8412616117599299239990)) (node (node (lf 136902151184567) (lf 134704133767248) (lf 136902151184567) (lf 136902151184567)) (lf 69825498701915) (lf 3342663) (lf 8486403099391829803072))))) (node (node (node (node (node (lf 548869) (lf 9150503900445091135552) (lf 548869) (lf 548869)) (node (lf 136351858475160) (lf 1130534363252768862) (lf 136351858475160) (lf 136351858475160)) (lf 17114603743) (lf 3178833)) (node (node (lf 3288604689) (lf 16441851912) (lf 3288604689) (lf 3288604689)) (node (lf 117111747289221) (lf 1071933684510818316) (lf 117111747289221) (lf 117111747289221)) (lf 2040039) (lf 7379517368183718068248)) (node (node (lf 2080595991) (lf 134703328296982) (lf 2080595991) (lf 2080595991)) (node (lf 1695823) (lf 93464394334250) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 139651667968076)) (node (node (lf 24741897609229) (lf 1130525563401519142) (lf 24741897609229) (lf 24741897609229)) (lf 12544182333624451366932) (lf 3211529) (lf 8265060179407863906358))) (node (node (node (lf 4630585349) (lf 9150566955237920948296) (lf 4630585349) (lf 4630585349)) (node (lf 140200686117039) (lf 882796790993436680) (lf 140200686117039) (lf 140200686117039)) (lf 53332689952801) (lf 3490145)) (node (node (lf 14295408787) (lf 134703462531080) (lf 14295408787) (lf 14295408787)) (node (lf 15503794375) (lf 12348751894) (lf 15503794375) (lf 15503794375)) (lf 7315693645) (lf 9150485864056349065240)) (node (node (lf 2617548835) (lf 138001058578458) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 936857579513495600) (lf 14966972619) (lf 14966972619)) (lf 2089211) (lf 8412535047308448284716)) (node (node (lf 7449468971) (lf 134703328297008) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3178773) (lf 9371981917422762115126))) (node (node (node (lf 1206988890464952324) (lf 9150566957436944203852) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1597507) (lf 891820483057057800) (lf 1597507) (lf 1597507)) (lf 15369789635) (lf 3309935)) (node (node (lf 48929945346057) (lf 1130496974353940492) (lf 48929945346057) (lf 48929945346057)) (node (lf 12101460473106039095364) (lf 104459510726688) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2105553) (lf 123156845821996)) (node (node (lf 6778298373) (lf 134703328296992) (lf 6778298373) (lf 6778298373)) (node (lf 15101206735) (lf 1071965575314260038) (lf 15101206735) (lf 15101206735)) (lf 1720444884563640414) (lf 7527172396562072010796)) (node (node (lf 450611) (lf 1130514569895690302) (lf 450611) (lf 450611)) (lf 50033349713947) (lf 3244331) (lf 119860458373196))) (node (node (node (lf 647215) (lf 9150611997831264501844) (lf 647215) (lf 647215)) (node (lf 55531042021443) (lf 6272559594774731063308) (lf 55531042021443) (lf 55531042021443)) (lf 65428391780391) (lf 3416479)) (node (node (lf 10403094669) (lf 1103489670777962516) (lf 10403094669) (lf 10403094669)) (node (lf 119860593516738) (lf 882795692824231972) (lf 119860593516738) (lf 119860593516738)) (lf 2056419) (lf 1884262)) (node (node (lf 126455515504802) (lf 1103496268921569316) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295916739) (lf 999906875724726340) (lf 14295916739) (lf 14295916739)) (lf 2105569) (lf 109963377180726)) (node (node (lf 101717107957927) (lf 1130514570432561222) (lf 101717107957927) (lf 101717107957927)) (lf 15101305051) (lf 3309887) (lf 125359358771296)))) (node (node (node (node (lf 1161964990027153412) (lf 9150539929242110165056) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1581245) (lf 107756703105032) (lf 1581245) (lf 1581245)) (lf 17114587355) (lf 3375445)) (node (node (lf 13959831692) (lf 16844587016) (lf 13959831692) (lf 13959831692)) (node (lf 7822338331541218279556) (lf 999880487445200916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2040009) (lf 8264961083723387158552)) (node (node (lf 6375596055) (lf 134704133701654) (lf 6375596055) (lf 6375596055)) (node (lf 7449747535) (lf 855777393594843178) (lf 7449747535) (lf 7449747535)) (lf 17114783975) (lf 139652204838996)) (node (node (lf 103365704237220) (lf 1130507971483648042) (lf 103365704237220) (lf 103365704237220)) (lf 1098999269653364884) (lf 3326217) (lf 8265096208204882935862))) (node (node (node (lf 4630814725) (lf 9371954905720602493000) (lf 4630814725) (lf 4630814725)) (node (lf 864796144030826654) (lf 882798990016725000) (lf 864796144030826654) (lf 864796144030826654)) (lf 12986944728738600517664) (lf 3424613)) (node (node (lf 954846693886673028) (lf 134704133701640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1035941177416278210) (lf 891820483057057814) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 8523735143) (lf 9150539907251877609496)) (node (node (lf 11476967587) (lf 1103492969715548186) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 882809992917844030) (lf 16040845519) (lf 16040845519)) (lf 2105595) (lf 116559775957036)) (node (node (lf 11745452199) (lf 134704133701680) (lf 11745452199) (lf 11745452199)) (lf 66526426865689) (lf 3293463) (lf 119859653066816))) (node (node (node (lf 11611021453) (lf 9371954907919625748556) (lf 11611021453) (lf 11611021453)) (node (lf 5033746499) (lf 936857579513495560) (lf 5033746499) (lf 5033746499)) (lf 1876069) (lf 3252619)) (node (node (lf 48930482233353) (lf 1130525561656688652) (lf 48930482233353) (lf 48930482233353)) (node (lf 14027399365) (lf 107758045659168) (lf 14027399365) (lf 14027399365)) (lf 974899) (lf 1490998)) (node (node (lf 125355869642914) (lf 138002668584992) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085556881) (lf 1071971072872398928) (lf 123709085556881) (lf 123709085556881)) (lf 140203773386943) (lf 7822338316140471222316)) (node (node (lf 100067571941522) (lf 1130525565012131902) (lf 100067571941522) (lf 100067571941522)) (lf 122610245066907) (lf 3244337) (lf 136353133035596))) (node (node (node (lf 1695889) (lf 9150593986731289870426) (lf 1695889) (lf 1695889)) (node (lf 55531042086981) (lf 7231790286609372577804) (lf 55531042086981) (lf 55531042086981)) (lf 13208400242012121219110) (lf 3539325)) (node (node (lf 12684796045) (lf 134700107235348) (lf 12684796045) (lf 12684796045)) (node (lf 44535388872717) (lf 1071946878650351652) (lf 44535388872717) (lf 44535388872717)) (lf 1859763) (lf 119859653066816)) (node (node (lf 1400875) (lf 1130496976098770982) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 936857580050448454) (lf 1728659) (lf 1728659)) (lf 3187075) (lf 123157516910646)) (node (node (lf 855785096552530086) (lf 1130525565549002822) (lf 855785096552530086) (lf 855785096552530086)) (lf 15101305045) (lf 3522881) (lf 136354743648356)))) (node (node (node (node (lf 1335443) (lf 8486511185782886891584) (lf 1335443) (lf 1335443)) (node (lf 69823350956079) (lf 107756703186952) (lf 69823350956079) (lf 69823350956079)) (lf 17114587343) (lf 3539285)) (node (node (lf 1812127763) (lf 138000118136840) (lf 1812127763) (lf 1812127763)) (node (lf 1630279) (lf 855768595756695574) (lf 1630279) (lf 1630279)) (lf 7449698347) (lf 116558433779736)) (node (node (lf 14966841503) (lf 138003608223766) (lf 14966841503) (lf 14966841503)) (node (lf 6375989319) (lf 104465953177648) (lf 6375989319) (lf 6375989319)) (lf 16577781943) (lf 139653010145376)) (node (node (lf 103365704188044) (lf 1130514568553513002) (lf 103365704188044) (lf 103365704188044)) (lf 16577716423) (lf 3260685) (lf 9371900852629469298742))) (node (node (node (lf 11074183301) (lf 9372062992111659581512) (lf 11074183301) (lf 11074183301)) (node (lf 1144019320927797406) (lf 108856349163528) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140752589668572) (lf 3408231)) (node (node (lf 1252030385236410391) (lf 138003608223752) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 40136939708425) (lf 101165405241370) (lf 40136939708425) (lf 40136939708425)) (lf 13503584176538181550126) (lf 8486511163792654336024)) (node (node (lf 12013854883) (lf 1130525562596212762) (lf 12013854883) (lf 12013854883)) (node (lf 12396576851988690042896) (lf 104465953390654) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105565) (lf 126455380754476)) (node (node (lf 16040452263) (lf 138003608223792) (lf 16040452263) (lf 16040452263)) (lf 66526426767385) (lf 3178785) (lf 136352327729216))) (node (node (node (lf 13758472325) (lf 9372062994310682837068) (lf 13758472325) (lf 13758472325)) (node (lf 15235326147) (lf 999913472794427400) (lf 15235326147) (lf 15235326147)) (lf 13134568224772871192612) (lf 3449251)) (node (node (lf 1269787) (lf 137998641659924) (lf 1269787) (lf 1269787)) (node (lf 6107521091) (lf 114355115524128) (lf 6107521091) (lf 6107521091)) (lf 1666396739890462770) (lf 136351656640566)) (node (node (lf 125355869642884) (lf 138004682096672) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399313) (lf 936853182003937342) (lf 14027399313) (lf 14027399313)) (lf 9445881521099197104318) (lf 9150503889449974857772)) (node (node (lf 169328146415636) (lf 1103492972534120516) (lf 169328146415636) (lf 169328146415636)) (lf 9224362949183415074970) (lf 3391797) (lf 125358553464916))) (node (node (node (lf 113261375897744) (lf 9150612004428334268512) (lf 113261375897744) (lf 113261375897744)) (node (lf 117111747289283) (lf 666609716570521612) (lf 117111747289283) (lf 117111747289283)) (lf 16040911015) (lf 3441023)) (node (node (lf 120958896783508) (lf 134701180551190) (lf 120958896783508) (lf 120958896783508)) (node (lf 114912724082885) (lf 999900283486847014) (lf 114912724082885) (lf 114912724082885)) (lf 2007269) (lf 116561655005256)) (node (node (lf 95669055742114) (lf 1130511269750145062) (lf 95669055742114) (lf 95669055742114)) (node (lf 48933972369429) (lf 999910174259609674) (lf 48933972369429) (lf 48933972369429)) (lf 3252619) (lf 139650191573046)) (node (node (lf 1107989974287311014) (lf 138002265997386) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1810645) (lf 3227975) (lf 139654620758136)))) (node (node (node (node (lf 1089541) (lf 9371864833728054919240) (lf 1089541) (lf 1089541)) (node (lf 11732696719070564040734) (lf 882795691481792520) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332690051161) (lf 3318163)) (node (node (lf 1220629) (lf 16845832200) (lf 1220629) (lf 1220629)) (node (lf 1468229558448218178) (lf 93464394285078) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1630363544824922154) (lf 8265006119719660945432)) (node (node (lf 10625756950164884619280) (lf 1130493676758532122) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027448519) (lf 104459510726704) (lf 14027448519) (lf 14027448519)) (lf 25233924214) (lf 100067101294636)) (node (node (lf 4228259887) (lf 1130525563669954602) (lf 4228259887) (lf 4228259887)) (lf 16510501062) (lf 3244303) (lf 9150593966940080570422))) (node (node (node (lf 9740205143287027277828) (lf 9150539935839179931724) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 175926223028256) (lf 12348751880) (lf 175926223028256) (lf 175926223028256)) (lf 6913040483) (lf 3441003)) (node (node (lf 13745439023113) (lf 1130484879725854732) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933703852101) (lf 104465953177632) (lf 48933703852101) (lf 48933703852101)) (lf 17114718383) (lf 105564659515436)) (node (node (lf 8338730055520019054755) (lf 138000118136864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085573325) (lf 999906881764573252) (lf 123709085573325) (lf 123709085573325)) (lf 1810621) (lf 8043645201829859950636)) (node (node (lf 1369121227842879504) (lf 138003608961118) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 51133398278219) (lf 3227943) (lf 125357748158536))) (node (node (node (lf 385041) (lf 9371927890719907987540) (lf 385041) (lf 385041)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (lf 15369543845) (lf 3187075)) (node (node (lf 1270064574955216914) (lf 1130496974890811412) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 981897982156300482) (lf 101166076330020) (lf 981897982156300482) (lf 981897982156300482)) (lf 2056439) (lf 1736788)) (node (node (lf 1324114369164197927) (lf 1103489671851704356) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6107603027) (lf 891820484265033796) (lf 6107603027) (lf 6107603027)) (lf 17249067201) (lf 9150593961442522431532)) (node (node (lf 34638307581975) (lf 138001863344196) (lf 34638307581975) (lf 34638307581975)) (lf 6241869901) (lf 3522869) (lf 123159932829786))) (node (node (node (lf 5435957261) (lf 9371981942711529554020) (lf 5435957261) (lf 5435957261)) (node (lf 125907840344261) (lf 765688908372852748) (lf 125907840344261) (lf 125907840344261)) (lf 9076870067985174806694) (lf 125354526933016)) (node (node (lf 2214846491) (lf 16442064918) (lf 2214846491) (lf 2214846491)) (node (lf 990906280989769924) (lf 882796792335859750) (lf 990906280989769924) (lf 990906280989769924)) (lf 8121147495) (lf 116561923440716)) (node (node (lf 1417261) (lf 1103496269055787046) (lf 1417261) (lf 1417261)) (lf 51133264076821) (lf 3318163) (lf 9150485880549023481910)) (node (node (lf 136901614297241) (lf 1130525566220091472) (lf 136901614297241) (lf 136901614297241)) (lf 12913153249393756454942) (lf 3457353) (lf 9150485886046581620800))))) (node (node (node (node (node (lf 286739) (lf 8043735284817523802176) (lf 286739) (lf 286739)) (node (lf 1116998273120780440) (lf 666609712007053320) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15101321375) (lf 3244369)) (node (node (lf 5436088337) (lf 16844505096) (lf 5436088337) (lf 5436088337)) (node (lf 125907840311429) (lf 101165002047508) (lf 125907840311429) (lf 125907840311429)) (lf 1892553) (lf 7527091320773662916632)) (node (node (lf 4228112411) (lf 138001997414422) (lf 4228112411) (lf 4228112411)) (node (lf 5436465227) (lf 855785095679164458) (lf 5436465227) (lf 5436465227)) (lf 17114800375) (lf 125358553464916)) (node (node (lf 26941055082509) (lf 1130534359494672422) (lf 26941055082509) (lf 26941055082509)) (lf 12544200349672429617172) (lf 3227913) (lf 8412634131997808754742))) (node (node (node (lf 2483134469) (lf 9371927884122838220872) (lf 2483134469) (lf 2483134469)) (node (lf 140200686117023) (lf 891803990382395400) (lf 140200686117023) (lf 140200686117023)) (lf 53332555800609) (lf 3514795)) (node (node (lf 10268876933) (lf 138001997414408) (lf 10268876933) (lf 10268876933)) (node (lf 13893165251) (lf 122058139484182) (lf 13893165251) (lf 13893165251)) (lf 7315693613) (lf 9371846792941266337816)) (node (node (lf 2885984291) (lf 1130507970409906202) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 108857557303344) (lf 16040714443) (lf 16040714443)) (lf 2056411) (lf 105564659515436)) (node (node (lf 4228243495) (lf 138001997414448) (lf 4228243495) (lf 4228243495)) (lf 53332287332377) (lf 3162391) (lf 109964048269376))) (node (node (node (lf 1207006482650996740) (lf 9371927886321861476428) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 4765294659) (lf 936856480001851400) (lf 4765294659) (lf 4765294659)) (lf 15369789603) (lf 3482023)) (node (node (lf 18143619751945) (lf 1130507969470382092) (lf 18143619751945) (lf 18143619751945)) (node (lf 114912455614661) (lf 999903577189629984) (lf 114912455614661) (lf 114912455614661)) (lf 17181819088) (lf 125355869110316)) (node (node (lf 125905692565667) (lf 138001863180320) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085556937) (lf 111063023157322) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884563640382) (lf 7822320301741961707564)) (node (node (lf 417811) (lf 1130517868430622782) (lf 417811) (lf 417811)) (lf 12765570287955625001034) (lf 3309867) (lf 123158993305676))) (node (node (node (lf 1216014783430770704) (lf 9371972926716181774420) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 46734412161093) (lf 666609713886167052) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231) (lf 3441021)) (node (node (lf 12684845205) (lf 1130512368053829652) (lf 12684845205) (lf 12684845205)) (node (lf 1679437) (lf 7674737337554715590692) (lf 1679437) (lf 1679437)) (lf 2056403) (lf 2031736)) (node (node (lf 126456052375714) (lf 134701180977188) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916691) (lf 1071964470836396100) (lf 14295916691) (lf 14295916691)) (lf 2105537) (lf 112162400469046)) (node (node (lf 105015777091751) (lf 1103496271203270726) (lf 105015777091751) (lf 105015777091751)) (lf 14832853205) (lf 3350935) (lf 126458870415456)))) (node (node (node (node (lf 1204357) (lf 8265123235300205346880) (lf 1204357) (lf 1204357)) (node (lf 1548461) (lf 108856348950536) (lf 1548461) (lf 1548461)) (lf 14967070879) (lf 3391829)) (node (node (lf 1204243) (lf 134701180551176) (lf 1204243) (lf 1204243)) (node (lf 8412634141899923931268) (lf 101165002588180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136354878750920) (lf 8412535036313332006936)) (node (node (lf 6375858207) (lf 138002668584982) (lf 6375858207) (lf 6375858207)) (node (lf 5302214727) (lf 7305793452179133595690) (lf 5302214727) (lf 5302214727)) (lf 2089207) (lf 125358956118106)) (node (node (lf 95119165653132) (lf 1130511270018580522) (lf 95119165653132) (lf 95119165653132)) (lf 1098995421161226388) (lf 3178765) (lf 8412670160794827784246))) (node (node (node (lf 10000375941) (lf 9150611991234194735176) (lf 10000375941) (lf 10000375941)) (node (lf 1144019871287656622) (lf 891806189405683720) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 12986944727638820388896) (lf 3457381)) (node (node (lf 10256632915856673923090) (lf 138002668584968) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1646665) (lf 936856480001851414) (lf 1646665) (lf 1646665)) (lf 7449927759) (lf 8265123213309972791320)) (node (node (lf 12013838499) (lf 1130514567479771162) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 891817192172601406) (lf 1712209) (lf 1712209)) (lf 2056413) (lf 119858310889516)) (node (node (lf 12819226795) (lf 138002668585008) (lf 12819226795) (lf 12819226795)) (lf 66526963769417) (lf 3326231) (lf 123158187999296))) (node (node (node (lf 13758505101) (lf 9150611993433217990732) (lf 13758505101) (lf 13758505101)) (node (lf 13356277955) (lf 108857557303304) (lf 13356277955) (lf 13356277955)) (lf 1603340847750594628) (lf 3375481)) (node (node (lf 12349284500) (lf 1130534357749841932) (lf 12349284500) (lf 12349284500)) (node (lf 1663051) (lf 999906875724562464) (lf 1663051) (lf 1663051)) (lf 811091) (lf 112162400469046)) (node (node (lf 1026915284114751620) (lf 16442392608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027432081) (lf 122058139484248) (lf 14027432081) (lf 14027432081)) (lf 9445881521099734106334) (lf 8043699245025388494892)) (node (node (lf 3422855189) (lf 1130534361105285182) (lf 3422855189) (lf 3422855189)) (lf 122610245001371) (lf 3260721) (lf 139651667968076))) (node (node (node (lf 1433759) (lf 9371954915616207143002) (lf 1433759) (lf 1433759)) (node (lf 55531042021381) (lf 7305577262904345001996) (lf 55531042021381) (lf 55531042021381)) (lf 15504007367) (lf 3359103)) (node (node (lf 14832279693) (lf 1130534358286712852) (lf 14832279693) (lf 14832279693)) (node (lf 100344827939109294114947140) (lf 855785095410728998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1728691) (lf 125357211287616)) (node (node (lf 1342097980676988962) (lf 137999849750566) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14698569923) (lf 8191291226307494019142) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 125356540198966)) (node (node (lf 9076653869361651925158) (lf 1130534361642156102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3547567) (lf 139653278580836)))) (node (node (node (node (lf 1597587) (lf 9150593972437638709312) (lf 1597587) (lf 1597587)) (node (lf 11732417495893667069982) (lf 108856349032456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 17114587295) (lf 3359067)) (node (node (lf 10403094675) (lf 16442064904) (lf 10403094675) (lf 10403094675)) (node (lf 56629748359235) (lf 999883785980035094) (lf 56629748359235) (lf 56629748359235)) (lf 6644391979) (lf 136349643374616)) (node (node (lf 122058542669978) (lf 138004682096662) (lf 122058542669978) (lf 122058542669978)) (node (lf 7449731143) (lf 12348751920) (lf 7449731143) (lf 7449731143)) (lf 2023607) (lf 136354743648356)) (node (node (lf 1433647) (lf 1130517867088445482) (lf 1433647) (lf 1433647)) (lf 135254830104774) (lf 3293453) (lf 9371927874227233570870))) (node (node (node (lf 13221666949) (lf 8043735291414593568844) (lf 13221666949) (lf 13221666949)) (node (lf 1581121) (lf 114354578391048) (lf 1581121) (lf 1581121)) (lf 1153045214564942032) (lf 3457383)) (node (node (lf 1252030385236402194) (lf 134706147213320) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 48933703852103) (lf 999900282681540634) (lf 48933703852103) (lf 48933703852103)) (lf 17114718439) (lf 9150593950447406153752)) (node (node (lf 15235080355) (lf 1130534358689366042) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502292496) (lf 999903583229689918) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105533) (lf 136350985551916)) (node (node (lf 16040583343) (lf 138004682096688) (lf 16040583343) (lf 16040583343)) (lf 1794139) (lf 3244321) (lf 139650862661696))) (node (node (node (lf 13758734477) (lf 8265123246295321624660) (lf 13758734477) (lf 13758734477)) (node (lf 13624729795) (lf 122052099637256) (lf 13624729795) (lf 13624729795)) (lf 1603340847750348836) (lf 3473785)) (node (node (lf 50029859659795) (lf 1103472078591655956) (lf 50029859659795) (lf 50029859659795)) (node (lf 120410416455883) (lf 765702102512386084) (lf 120410416455883) (lf 120410416455883)) (lf 2023669) (lf 1572928)) (node (node (lf 56628540203047) (lf 134701180649508) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206673) (lf 8191291221909447508030) (lf 15101206673) (lf 15101206673)) (lf 17249067257) (lf 9371864818334892130348)) (node (node (lf 20669825044) (lf 1103496271069052996) (lf 20669825044) (lf 20669825044)) (lf 1810525) (lf 3424565) (lf 126458065109076))) (node (node (node (lf 1187857) (lf 9371972933313251541088) (lf 1187857) (lf 1187857)) (node (lf 125907840311491) (lf 8191020978444014092300) (lf 125907840311491) (lf 125907840311491)) (lf 16577781959) (lf 3539327)) (node (node (lf 120958896783500) (lf 137999715434518) (lf 120958896783500) (lf 120958896783500)) (node (lf 114912724082829) (lf 1071957877524906022) (lf 114912724082829) (lf 114912724082829)) (lf 2007253) (lf 125357748158536)) (node (node (lf 11678351531) (lf 1130512369261789222) (lf 11678351531) (lf 11678351531)) (node (lf 51132995625029) (lf 999913472794493008) (lf 51132995625029) (lf 51132995625029)) (lf 3260675) (lf 7822320307239519846454)) (node (node (lf 1107989974220161190) (lf 1130525565817438282) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1810637) (lf 3260743) (lf 7822320312737077985344)))) (node (node (node (node (lf 872488965) (lf 8412670170690432434248) (lf 872488965) (lf 872488965)) (node (lf 106115691372719) (lf 891802890870751240) (lf 106115691372719) (lf 106115691372719)) (lf 53332690051105) (lf 3342687)) (node (node (lf 5704458261) (lf 138001460477960) (lf 5704458261) (lf 5704458261)) (node (lf 1468229558850879559) (lf 5905973270) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 893029) (lf 8412580072309605793816)) (node (node (lf 10625756967207516225552) (lf 1130494776270176282) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14966989007) (lf 891820483057057840) (lf 14966989007) (lf 14966989007)) (lf 206716307161176) (lf 7527091331768779194412)) (node (node (lf 7449485359) (lf 1130534359763107882) (lf 7449485359) (lf 7449485359)) (lf 16510599366) (lf 3260687) (lf 9371954895824997842998))) (node (node (node (lf 1188989885118226436) (lf 9371900864724097204300) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1153027620231151800) (lf 122058139484168) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 827491) (lf 3162479)) (node (node (lf 48929945346069) (lf 137998104707084) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120437257) (lf 12348751904) (lf 44535120437257) (lf 44535120437257)) (lf 1144045712428351662) (lf 109962706092076)) (node (node (lf 1351717) (lf 16844718112) (lf 1351717) (lf 1351717)) (node (lf 14027448525) (lf 1071964475802632260) (lf 14027448525) (lf 14027448525)) (lf 1153058959936684220) (lf 8412580083304722071596)) (node (node (lf 11215908654132681342992) (lf 1130511271360757822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51133398212635) (lf 3260711) (lf 136352864600136))) (node (node (node (lf 647185) (lf 8412724220483030745172) (lf 647185) (lf 647185)) (node (lf 15235375299) (lf 666609712812425228) (lf 15235375299) (lf 15235375299)) (lf 1099004218327990436) (lf 3219847)) (node (node (lf 14698143899) (lf 134700106907668) (lf 14698143899) (lf 14698143899)) (node (lf 113263389532354) (lf 999900283352629284) (lf 113263389532354) (lf 113263389532354)) (lf 2023651) (lf 1785946)) (node (node (lf 10847144912193109418018) (lf 1130512369127571492) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12470404363979179180050) (lf 8191246189211708604484) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2105593) (lf 9150611975841031946284)) (node (node (lf 65425170161703) (lf 1130525565414785092) (lf 65425170161703) (lf 65425170161703)) (lf 6510321749) (lf 3359031) (lf 126458467762266))) (node (node (node (lf 2214731785) (lf 137998104625160) (lf 2214731785) (lf 2214731785)) (node (lf 125908377215173) (lf 76971719917580) (lf 125908377215173) (lf 125908377215173)) (lf 1892581) (lf 136349643374616)) (node (node (lf 2214846487) (lf 16844718102) (lf 2214846487) (lf 2214846487)) (node (lf 990906280989769868) (lf 7674737338654227218470) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147447) (lf 123158993305676)) (node (node (lf 26941055131685) (lf 1130517866820010022) (lf 26941055131685) (lf 26941055131685)) (lf 48933972254741) (lf 3350935) (lf 9371846809433940754486)) (node (node (lf 136902151184537) (lf 1130534362313244752) (lf 136902151184537) (lf 136902151184537)) (lf 12913288357932668928030) (lf 3391821) (lf 7822338327135587500096))))))
set_option maxRecDepth 524288 in
private def p21988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x316e20c839698b3048c0bd4c578252056a62ac5271815309e298852d0a4a13a426e81f3184d314e12682a098a306bc0bd49bd927e03fc47f49a18a4e0c4c18b890193562ecc4d340db8af2036c4de81b30a6214b429289a1048608bc11981d901f604540888900988300ec00080ae9873164432f85ca9343036c4de89a097c70c6c03a49bd836614c4297852503ce30e411a40db8366036c0958c410af214c4296852517c603ec08a8111048608bc0ec89bc989f25040334c4b9896019a626c64d0b5126f648089a0928316a4492c64d0b392406480889d033e02044a08925137a030404a8c4b8b3e11dc0574be3836614c4296852517c53116033859d0aea16a405b45d18afa174249acc37126a04344784c37820a042448a4c25800a0a6a4c5c089010222ba4b5c12b0062052a06dc1b30a6214b429280db186d256632e85a681b7036c0d9896b0af203ec08a811113160694622895911ee247449c8969010a0c6461280c1112131162bc81b312d6036c4c581a5022a03ec622893f11fe26d418c88991893008c03f80c1188f00ec5f9c06717e6160a622c579036625ac06d898b022a03ec038817f188231142938085011212544a68c0b129531160d28c450b9215b42cc89bd937a0c640334c45834a06f2621c1b31883079c0b1498b8366058c0f3898a987f14c40d9852d0a4a30de119823503ce090a06dc57901b605842e7c5250dd212b437240db802a305c00c81b312d6149c292822f046a08dc03880fb022a0b9406d88ff11f623cc48a88f7033e173a06dc0db092a06944d58963129627dc2e7c17f010a0c645fb40db927a2624490899d132a02140cf809506320f0c06d45798a62173c2bc8155036606344b5c13302f505560aa896a980b076411b8c3c97e32ebc0dd496b936e15e44b58987024a173c0be8531031a2fc46028c1c97e306bc5f8830517de01d408a8a04983b066c292806717ee167411b8575045e16f40ec8158981f303c2dd4c1b820a02ba2bcc955117230dc2e7818b133e30740d98987136e06642928c1b0af208ba60dcc370b9e26dc0c5899f025206640ec8c1b122d30f60dd8baf02b130ee32e85ba983b30dc2e789b7031630744cf4c39822203da61bcc330b9d30d605c811a986714c40c88195035e2fea5f8c5cf0a6201ac5f88191032a2fee096817a97e3173c034852500d608cc4db823717d605f4298852d011627fc4aa824317f6079c4c3819b17e12e7e17385270a4a2ecc17c82f713de278c4ff8309048e0ac46178a05064a106420d8b9e986319742f84c2f86120424616c0670b3a15d42fa82988ae316c432f859a81b7036c2d885710b36019a615c56d185316d408e4c0998121682613c243045d173e4db8bfd133e173c4aa8c1d917202145fd8199183a04540888a05122e24dc5f780c1184b0254611c0671843167460fc5750b5202c260ec1990a4a08cc2bcc2370af1305e0888bd88b9f14940cb89b7182e08bc11b8955117215e62bc80c1122d15e60428bfb023616e42bc85cf0381305e5fe899f0d7626dc0bf896b0302233c0d989870252065c03781d9182e245a60dc1590b7615b42c1808117f630540608c19800200ea60bc031029600545ec8937020a02544aa88b9182b030405781590b56190c2df4c13815e00ec608c5a7181f19742c14c0d8ce21922605c2f705c130260ac8c078afa1702602c08512a9300e3398c018cca18ea5ffc5c100ce15f42d04bfd835e05da0aacbfb12a905360a6801102a92fee07f891697f304a40ac4bf783762fd603385c917e719742cc4bf18a4e02240dd85c90ada1664033830706122fb25f7c527062a0c445f6c9ef176627e25ccc4e717312fae292806900d608d25f4c12b02c52f9e0d98be5825605925f1c24304652f8627d8bd10a8d2f7e1278bd697bb004c00c814a97b714042a385818cde1604330c6610a552f6629380e2970313ec5c04bd789ce13745eac2ad06520e6a118c4e709ba0e72117c23100de08ba13dc525036e12fc0388232826f13dc13d83f3071504d609a813709e12ee610683f717712f46337858117a12f4e02783028a9313ec2a445d58cca17525e8c64f0a352f3e19784c6979b142c279856303f6148a5e5c13100352f262818548978f046411e45df8ce2177a5e2c42b0c1e19943104bc389ee0d841fa80a907192f061fa853e977f0aa41304bbd869e131a5ddc5250a0e15422ebc6550bad2ee602780f6976f083429f4173835e05ca0bac1ad02e9188e21586530caa188a5dac00f002e0a325cdc25717352ece191825705c92ec60de8baf8b7619742e444778c8616aa237c323055a11bc23b84f0975b14ac31686550ccd04c6097813109e10e66289839906460ab25d5c8b517530c941724ba7865a01d25d2c3ef05fd2e8e26f84eb07350cde183833697430fbc1814b9f85320ccc5cec5f10cba18125cdc32305b92e6626e839a873f0e7c2708398972f22ac1e188b4972709445c942c7863a0b1c5cac24f05592e4e17a831b05b92e461fb820f0a7d2e3e27384d9041a2e361fb853e8c2f0f7416884a1078e14ac30b8b8b8ce219825c4c1b102ed2e1e28e8451170b1944315c6650c550d4e1ec83c886830d041a98074970713ec23e84ab170314742a3864f16ff19c43374b7d875e148228fc4ff0a3d0d9e1b28367003505ae09981ad02d5) (ReplayFast.packedGroup 6 0x25ba2cac0c119f2335408d8ca10b72334c32188db0b2a039402288c2918331ec5f78cbd0226044407d88c1131a24f403f8c9b11aa019a64dccbd00e201bc26e852509ce06ac64d899e91ab323465e893d01822352460cc8d022203ec2cb8ccf198603044a188c10346007c03385990cba163c022817d030a332449c4ccf8b2e044465780fb11aa019a657c1a30332268a46acc77191a03ec657859c9183230407288d4999304ac664814a995f19342d480b498f732f46468113022203ec4e68953133a01fc0d18caf00ce166432e85b518f608e44da4caf997a044c4ce8c8d12a603040388527195e27dc5d982e513da094418489df13fa009415a8c55119a333c0c089b4995f01c40378525061e0c4c4f68a0508f612fa63bcc77022607642c88985197a2674038806f0a4e058c00c8c5905ca281424a89f698ef164408880fb195e33544b8893b18ee314c4b68ca302fa25bc11c819d17ed314e2c88c77022225c466a80fb00e201bc29281a300ce167432685f519ee25ec24a8987097e1184629847312ed33e600f80211186039446d4cf78b2231dc038852717660b944bb824504a20a6415a897498ef149c63b4bef863231645f74cf58356267a679c239038132be0ec811300de13742738caf02d1339e0378be8991b044c48a8c8d0222240c2c888f9197a23ec0d188f300fe03ec03385a10c3a1914038806f0a4e316448b849512160b9400c8ce708c20592673c5430969064e02b819298b301c40378525192d231e0378bf902b2316447d45918222164448181a711e601fc67388fe8b2316442cbc07f18e224fa2c8c591022603ec03888c7034e304c060895319e2165c2e04cf180de2fe40ac8c4198b224f2609cc410c3a17040ac80070006304a620c58b0b5a3102677c31917dd2496492815c918f164408880fb118e250c03f80c1198200ea676c5270ed533ae4a58bb3129133a606080b498f703ec63d45918b220444479890300fe069c6718ce791e6044448182390226245464680fb19cb019c2cc865d0b920702646c52706220c544858bb3120d164608881dd118e250c03f80c10076160c2c2865d0cbe16642c88c8d0336268a646c111128601fc08989cd01f601c4033831106160c5464689c499c7268c0ee88fe99c3025408281dd19bf03646668c4d989a16ca2e3c61d0b8d33760a6815119b704b40c84cd98bce17ea632cc6500cd335e018818b025a052a2b8c0670ae2036266ac07f1275334e04888f8998702f46614c839906046a621c12b188533460608ca0999f01e4022803d0b2732042c94ccd812a02ba665cbd9012e03e2664c5310a5e331e01a803101f1331604e80d08b2f18742d0859700ce0c2c1888315191a252a64dcc9b097d328603f80ff023602bc62685b691a72f6404b8ca111a6330e06388f2922725444894cc18b0619742d380b4997f194c2f54cbd826606b40bd4cbb856a24a265cc61d0af532de28e8cb58a56194433286629967046c658cc1f0b6d32be23c83a092a3254447980cd110d254606280c31119244e4898951018222ca656c4fb0a3931d663a896e8c33199430c46538caa194a655c5a100cd32a61a8843a8c1f19943074ca7938a0c4c4e74ca5822208d2651c17902ee00540378bd8918f007c01088c701ca238a650c0c1017a2352337c6710cde152264fc921092a24ba5cbcb97111132760cc819b12d931de18a831118ed326e23d83a09933025c60b4c9788ea12fa648c5251921325601880f6992308d40fc823298ff0c6c2634c6f929603fc4854bcf98de23c407e88f28d0324f407f88fa8aeb14b45e7456d992215e463a856d0aea0c4c18b8c7c8aeb15e463a8c910ada021460e8c8f112915b6042856d035e05dc0bd8c33003230742938305061a0c4c18c82e513e227dc045811500e915b604285250aea0c141868313062e324c63f856d0b06325448580c109621a0264ac52717662324483801f018200ea649c527132a2ecc4c84575810a067c29280670b3216742b685750b0616f464788fb018200ec3408003095a056a647c19f00ce16742ba85bd0b3215b42e48c8e992331d42bc80db0a4e139426e8c711922252c5d985cf88fa173a648c19f0626019c2cc859d0ada15d42e485bd192224f460ec1af02ee05ec0be8123183932460cf8c8f8a4a2fe40ec822f046e0702646c52705c22324173801f008d322e033892517f1322632685bc990f23ec46e8895190b02f40574c838b6e3206326858698ff067c2cc85bb00ce12bc62b4c7d8a4e22ac5d988a698eb036c63e88f918ea03fc49d4c7d810a24ea63ac0db11f215e463c819f00ce16742ba85a9127631d4060889298eb31d40584c7b8182046a63cc52706260c5c63bc97b176625da63ac08f012a31d24c5c08100f6262c62a887e98eb305c48f4c7380e208d2464c52717660b8446482f713d131c60428081111931be07f8105123131b6010803a98d725ec23389e4987330e40244c698cbe16425facbf50379319e0ec8bf8981b149c48f892f08ce2ecc4954b8b89aa14ac5c586488c5313546068628924b24942de4c658b3219742c74c5586363152612c313062e27922bfc5fb00ce15fc2d1457d8b7617042b6857d0b0617e46124c638b3a019a630c0670b3216742b685750b0617d4612cc25007d317e12380670536167462ec64d0be9)) (q (ReplayFast.packedGroup 6 0x1d41ddc04d0329035e02889f713fa0cac4f6824d05720eec4e680d7133a30dc1e045cd975e2fe21e0c2b900a227dc04183c1033226d21e0c307078115c60ec85f70c8616ac4a98c251991035e10e8525046a07644fe8083197a05ec4c28123025a25a4011803f0b0619742b5800d01ae322a1ddc051065627b415c83070106041c1dd899d03460f0603385990cba18141688334877732f40bd8985025a069c66a896880a3130c02881b7032e01cc1e185270776327c4e289c705ca091461743bb80a206d40cb807307760f041e181090a4e15c42e68bb305c20b94173824504a225244d789e913b2020418a8025056a257e669806692930424041830b185e019c4e98599057e231632e8605066917364f889ab12f6020c185812900ce16542cc859d0cba19342e485bd037a0564251844103bd15c602881b1078604244624051898615c410e852f0a4e149429685cd129212fc4af8bb305c20b9400c801304a201d41818051086e11fc243814f19ea305415c82b513b1305629287c107f61eea4afc525129212fc2b885cd078604244e28cc9012a256e10e8525046a07644d58475033225ec0948c151295252626e84e706560e822e6c3c30212149c2928949097e173467582e5132e324c1228c2f131211d464e45cd938a27c44ca8083061617324a4c305064e27144f889950106173665e897b183a26aa2b8c4c30422087429785270a4a339c0b681a30ae22ecc19382e105ca12fc00c8013048a094403a830300ee014423f814f12b6257c4838949134e03042e6457199ce068c1e18109199227c404a8083061615c2676c52719da0b824adc109062a30bc4a6895b135d33de15c829e99cf0f0c0848ce719d623164628c9299cf27c44ca830b197a05ec4b1812319cd33d64af89a719e305fc35d4c8b93fa0c1c678899d0342322a678c9fd060e30744da4c099812019a676c34f00e933ae0d8817b0032149c19382e499cf14944f289f112f60cac041830b034e12fc66fc4610b2923162618315078614bc2938963064e0b841728019048a0944181804319be30bc4628ce5836205ea617c083057230ba66fc197033a05ec4c44963929626544f8807f197a06c40bd82b912f604b40d3896319ab019c0118cd38b3a333e640803e999b233462a89fc919f233c62a89fe918b26744628997078631544ca421d8b2e08722d1c5a300cd332648a83c31215330e48b8313121532ee6498313133d2fb62938bec993f149c4e089cd17660f0c4e24c5985ce0b825f7c0bd016124e606080b0917f327c49b4591834633d2257c4dd09ce0e8216ac00905aa037210ec591043a248c07d893f11fe03045f7421d895e316445f8955095e22fc06d8cbd1962250c07d893d092a3104033859d0c9a17d449c821c928f09141288cbb053124e662080710a4e12b44a58bb305ca2524122825105360ad44a3421d917e12bc07d80670b3e190c2f1821d03b232f4298852519ce24e40c6817f0e7122fe2c884af197a03ec03785310a5a330c06d84c7048232c445f817d031a06440958c5502ca058c23c81d9123a019c5fb859d0472193449389030b5230960608ccc923b30944f7830f13f122fe2578cbd123a030448188fb199e33240bf88be99930604667491d895e32f42e6891c931b010c07b45cd804600ec2c3864d0b9a06f4679817f131924762c880fb199223dc5f7891c999312bc0378cc892d7166403348bf895e030445f896b11ed333e11c8726999304ac0b2847f0299330e62c84ae996332bc0ce898c92b7019c5fa85990cba1724679898d02fe256a650c92117ff04a42ca497188e6269a463c8c7035206ac4b848c7930e069c4e745bb82fa06f20efc1df03b62e2a257c4af173116565ff815a895f165408a890311e612bc11c88fe895f165447c88c7022a240c0d385bb02b623fc46388f300fe03ec6588917095e3322463c06f024604a40bd88fa8b77165408a890311f223cc03f88c7034e16ec32e85c90382338a463c1a701f6231c2de864d0bc2085a620c52706260c5c67545958b2a32846618c4082bb2ebc0ae4c418b2a31044a14cc9835202046724cb1833601c40378525097e11840ad8baf975e0702620c5951992254c6588ca1199e03ec038806f0a4a24fc0408cd312aa12fc23081c10b9a19342de815b18ae3102669c93f06323074647893c996316542c88cb11231332608a8942996316546648237128632842ca8525045e07646588ccf833624fa664cca10b2a330e2c8891903ba069c658c09501f602dc2d586430b7e33c2650c5951275326e293852519da084c3f14c7b8a4e1eb22cac595018201fc63d85b70c9a161c2d4803b018203ec646c001016131ee060807f01f6046a60fc023007526fe64085cc8b2b08dc2ca89bf183d31de5f98040937f164429281d9045e07744938095018201fc07d89bf18a732c408e49bf8a6214bc2c880f70a4a076411781dd124e025406080fb0162169c32e858318a6272c157841b00e201a421489c705820d6417d89be98a7030403f8040983f03042c880fb123e2fbe04a85b381b2307c2d948d5818201fc0cd8c129183118425f45959182030407d8595018201fc2c880fb1826230e0cd89229183164406080fb123e165604a8cde8b2303ec08881130b22323463b88c112e2261449d8c5312da328c0be85950472) (q (ReplayFast.packedGroup 6 0x36448589f5012a03142d940d985a6076c0d1810700ce167432685a901b212544858095016203144fa40d981b2076c0d1810700ce167432685a900a2077c1e1846511ee0cdc06b890a88cb14941e243c3922e025405880c514050cde29380510a4a08740ef84190836076c0d1810700ce167432685a90b32197430288f705a2035c48b83370986243a06bc10701ad077e194832d13dd03660ed81a3020e019c2ce864d0bea166c32f81df092a0b5406c829885ab0aec4fa40d98b62002406c41df80a214940ef82d513f20cb41e242d583b6068c08380670b3a19342fa859b0cbe16c416a83c3036a0a6415d8a0283bf076c0d1810700ce167432685bd0b36197c2e1805107f214940ef897b025205bc62b84a308821264234863b0cca19cc2a286e883bf076c0d1810700ce167432685f50b36197c2d885990cba17240b6821100a20b5423281df0372130c4d78cf312990f0e0ed81a3020e019c2ce864d0bea166c32f85b100a20b5423281df8a4a077c14c82a10576118425f8a0283bf0c7c19689fe83b7041c028852703b60b3c5d9832505c20b94173801904a2077c2f18ceb02f205f41e18bed134e274c1868025119230e44b443c38a4e2ecc18b830913c6233c1e180250b2601222f1c2cf01aa14c42978c930612265c231cc5501ed077e293832505ca09441228bb30422077c65e8ceb118e019c2cc859d0cba19342c185f50786118c4c2897688c70a6415082b508ce25d20efc5270a4a0874192841908360b94128824505c20b9c1678c93131e178c15a85f10bea197432686050b3a0ccc0338997032e077c2c841db820e01440ed896308c60c5c1898cbb197a330c63c81dd129623544d5446392c606ac08380670b3a19342d48463197a23ec04a80b1018a266a2f1c2990576266a232c2b90531118e4b1846508c6041c0d580670b3a19342d485e311ef23e404a80b1018a260a2f1c1ab00ce167432685a90b3219742e48211130a26542f185bb02f1178e2ce864d0b7a166432e85830032048c096815b02b211840ee8bd711ee0abc2f1499599c626cc47f8991818a02d24c2c59d0c9a16f42cc865d0b9206ac4d3896902fa05e4091815903ba241a4b4c1ab0379118e0d5810700ce167432685bd0bea0a54231897b18d6056c00582a088c7019c2ce864d0bea093423182990576260a231c24d00ce167432685f508c511960d5810708c9258e02881db13f20b4c4cf8cbd130e0844463810701ae245a0edc525065a076c1e2c1b5192d076e1968107077e076c2d083c512da266c47d8949818a23360ee8c128b4316844f28307098627a22d0c30f0612130c4f843bf833a069c4b741db865a041c29280670b3a19342fa85bd03b616844c883bf036223022d0c32d020e0f14232c96d01ae23ea1e2c525036211cc25f43bf92ee26440d8817b0246056a0edc525065a076c12682a10532118415d84bf0362266a0edc4c312c5035e04a81dd18890146293805101ae076c5d989ed077e16841e289cd182a281423281a5062e04a42338594878b168408383c48b4301e40418ccc878b28140d28527176627b418b80670b3219742c789b50aea27f462a831b129223321dfc05101ae281429381db176627b418b899d197a26140d48467077e0f144e681070b410efe06b83be8b4316842938bb318c227b22d0c527176627b415a82b913be2e4c4fe41db81ae076c1dfc0811369076e02880d7140a27dc18981db139a0f141df446581b626121e2c21d0a4a32f40d7898502f608d40d4812303b205642e0861d0b42305403341db80a2035c50281db197a0efa0edc05101ae28140ed83bf892a26720edc0d7130a01445028313020e0efc1e281db1369118e23382a083b706ac033859d0c9a16f45fa817d02f2048c096859502b225a4232846303b606245c549498302316410c45e3804600fa06bc52701ae2ecc25745718af2273a1e1c9ef13c6009415a803e8433007c02440d787860144677810913f2035c2f18995043227140d989490ae108661e180d7032e01444fc8cef021208622f1c0d7032e01441e189f919de04240d789c5043326ac2a1808100ce167c32185e3173a08620c1c0670b42187432284b481af01441e189f901ae26540d28cef0212060c4a48066830701441e180d7132a042410e85250b3a19342d481830b3e190c2f189f9034a04242a1821913562e7611c894a81af0f0c06b8949810226aa2b8c97b191e26aa24bc52d098d060e4e2823503b23324612894a81af01441e189f919de042410e8525197a05ec4bd81230352019c2ce864d0b7a05640ec8235199207744e24051843a149c02880d717660c9c1708ceb05ca27b4173899d048a09444ef8025056a060c4fe8c55119a01e40ef8197036a26d44c28181025205bc01f8c810b89077e1938cec8307020c1848183032e06dc4e6810712bd060e18480830a4a12fc2308335173a2eba06bc4c300a227dc1df83c513fa020c18380d7032e06d40db81b1136a26144e6899d020e019c2ce864d0b7a2fd45fc8183092e077a06bc05113fa035c4a4899d0ae2305607e89528ae3149425f846100a227dc10e8c2f139a08d42b88c15186f0c1c1268bae985f149425f8461060e020c0d180670b36167432f864d0b6217d416a8baf182b11cc4f64baf85720a6a4a4c21d0a6205dc0bd812d0783) (ReplayFast.packedGroup 6 0xc24261893081430cdc0508cbd12020cdc0508cbd117e149c10e80e3012e023c2cb88db0b22250429885250a5a15c45f6890b11d202f4610806709620904620823901a21a822b8c337014232f445f8527043a038c04b808f0b2e236c2c885310a5a23dc2b8806706260b4c47780bd0482255406882390d3515c665e88f70b3a19342d48571092a23722b8c59d0c9a16a447c40a192960cdc46385ab0a4e087407180970b2e254419b88c7128216ac2cb8527043a038c00a808f012e170c050859b0bc60c4c16985708b37328c293821d01c6025c047859700ce167432685a90b3623fc47088cf12dd0286293821d01c6025c0478017127a02822d5c051126e22fc491892f123e0c4c2d5808100a2019c2ce864d0b7a23c40ee85b102b123e65f788ee91bb2fbc46e48f791ee245a46dc9ab131212544db45c380e605ec48745ab8202246219bc33708ca252c499821d0b2e149c0718097011e0efc47d88f911b625ec05e80b10b56190c2cf85c300cd23ee19b85270a4a08745cc8419128224cc2cb80e3012e005c1df852f0a5a23ec4738ca9055923ee19b8527043a2504499859701c6025c48381b1011e0efc23088fb18ae04a42e08cdf0c3a16b42e1890b03ba02da2e1c4e909ba07dc298852d05a6170a483c3bf0a4a12fc23989771296239e483894d11cd23ee46e894d11f524ce1df80511246247c04088f11266042c4a4495192f6242c474894d83ba02f4609494b8216040447945a58a4e0874071809711ba169447d4941852a08c2492ccaf196226222d2c0bd18d9028648b88ef133e261c4f7810b03ba008405e8129124a280c2d385ab0cba190c2d285bf0142057c1bf846113c624fe16482ac927b149c10e80e3012e023c189849512da237447d80bd03ba02bc2d586430b3e019c03f893c917f014445f493b91f6334449e490f860a243c033859d0c9a16a4492849512f6242c46788e8924b245c47788cf130d243e182896d11f607740338941190d24060858917121623de24a88fa919f077464248c580a224dc48f84670356020c18288c500ce167432685f519ed23266188582918b042c08789148ddb019c46285988c7715fc61b45fb993631ea2b8c5310a4e14b42b8824112aa17c611c86ec8bc726844db45d3836e08d40ec8233046e17322e1cc9b048231ea2d8c12302f2166e0be8bf480a3014429386de83bf149c4804155918e077c0aa457580e605ec0bb812302fa30f2257cc9d034225ba234c3f90741118e19683a0866f0cac19684ae853b249403340d980ce166432e8583007e000c2ca40518b2e149419b805108d206cc64b80da80a3149c0288525043a0cdc20c841b01aa118c25580d903be08c45d98bcf184e244c63a829d18822684661809511aa24e40ec85a7045e197411b85b502410a7625580670b32167432e864d0b0616d42d4829d035e15d4647803b191a23ea2bac93f11fe025449c429d843a14941198c91046e15b4090893e81b3118c255829d01b2149c4e085751766329a231c463053a0cdc06c857108d2163c4bf89af033605722c7c4c30ae111a602880d9066e149c292821d0832106c4e5894312a203f44818095127230ac2d34463866e036423184650ae20c3406d89a3033e11a2231c32f0a5a118c2634575918e11a606c89031396025408280c51845118e14e83370a4a118c0cb84bf08e625c40cd897688c7036419b829d0a4e05744e0846317660c1c4e2415d843a14940db8233046a12fc11b81d908c211cc4b8815d12ed118e06c89031396041406282c318ed0a7619b80d9053a11942b880db062e268c4e58943033e0aec07e80cd078b019c2cc859d0cba19342c185f505ab00f40028298853b0a5419b80d909ca137414e857108fa0c5c23481df0bea19342ce806701fa24ec23386e4853b0f14293821d066e03642d88575061e0a7415d82b505aa272c17281b704a233b44ec429d866e0f142d88575061e036406a85310a5e0a740db89c708c6271214ec5b1043a149425f84610986271c4d7858f04660a7411b859a8b63130c4bf819b135d15d61e28525043a0cdc06c85750576272c0db8233097e08dc23084c30b1e26bc150859b8bf607042f385d28b1f0914126856b13e115d619b85750b0f019c2cc859d0cba19342c185f50532001401f457581b203f42ba81b7128515d629284bf090e1b621e2c52700a2149410e83370832106c06c857507870ae418483c5036e0f0c14c8245049a15ac4e243c58612149425f8461078911a618b829508d20914126856b18d60b5414f456b8a4e0b92234c31705320a8415d846713050f1614f83c38be219743028338866f0144296831f065a131a0efc19f035225ba0edc4ad0f9503662cb80d903b6149c028832505ca09445d989d30a4a087420c841b05c20b9c06a85310a5e077c4c688c883bf009415f803f0b0e1934303833a83b7077c028852501b20c940ed81a3062e0c2419b83c50a4e0c941728251048a149410e841905c20d2c4bf89d90252009415a803f0b0619742b5800d012a243a19bc52700a20c9410e82e101aa14c42978b9f01ed077e29380510a4a087406c83250832106c1728251048a0b841738bb303b6068c08380670b32167432e864d0b1e18142fa81df13a600944d38337119206040244337857e0cca0efc29905760ad44ee40d9820e)))) (q (q (ReplayFast.packedGroup 6 0x22be12a828c91570c7415648a786c20e2a451c4bb0a9d227e0928c1f181e056244ec2c3007a1634304833891330f642f2489580e60d62449c55d0aa122461f9853e91130454444413786c204da446c255052122260db8ba6910f0c741ac4883858610a4020811d8b1216e408e487f8846314a3b1c627185103760588c4d01b91a6e34d822c8d43131429f469b836e153a340c50f0a9d19c60828095016119b612782c9052119ae11b82028cd308dc116466781160bec02c4665849e0a42331c52b0cbf17b411e425584aa094c278465d8ab6143c202854e8cab00ec2c18959016119362fd86250855192e30185fa8bc70d741338380808b31a402241f78182178a0fac51703ed07b60f684e303e918ee187863a8c9303fc624439987320e6a237c25708dd191e0ce8cf281af069c06b464581fe24e2321c0ff11a918fe1848bae8c7300d40a546378a4e2eaa316c6550c5917d633285f48bff19942ff45738c9a15ca313c65d12d517be32e863e8bdb17bc2f645dd8bde1772312c6270c49184e31386128c07189c301462f8c8e18da300c6470c0117f632385fc8c3f191c317457b8ce215ea30ec6710c71179e2f3861e8c13179c304460b8c3a19121afc64306bd16e632185b88adf197c2b7452b8cda14aa2fdc66b0a5517d6331852a8be319a429545e58cce14aa26ac64b09a915ee32484d486bf182c1af400d8af600322bbc577001915ce2b9800c8adf15bc006459980fe166210bc1070346085a010c0fd0102031c01085988bc7025460d45a18b4224722aac5250aa9154629285508a9f14942a745538a4a154a1c6c4f707190f4e29383d287ab149c1ea43d18a4e0f4222fc4f508bd0e3e27b838e871713dc1c5439189ee0e42291c4f30a45174e0288c7c8b9f014445c45cd80a222d22e1c0511165170602888ae8b7b014445345b180a2228a2d5c051112516a602888908b4f014444645a580a2221a2cfc05111051676028887e8b37156c29f4599990600ea2cbc20b031903ce260853e81e303cc29e80f08b1f06740428239037515e620c836907a90efe30e85e485a72bc40ee8aa280cf019c2ba411b801a32e42e0406780a2227c0338cbd0a5a14c4120811b00a222646388887111a042c11c82d31106024405d80511966221a169c051112a226429880e510fe06440c0872680cf014444f8051115613a426e81f70a5a14c412085fb05a60efc028889918e2221c446810b0472019c2cc865d0b6a30d4100457580a2227210ec12b036a077e23a81648237014444f8051115614b42988241043a32f408d81df078515c6152839c843b087405044af836212fa232c31f098d0f0e02888b9092a225219bc0511131087629884e909ba14b412081f700a2224c44c888d110e08e40ee876282bb014445541558b3e019a08dc0510a4e22644468b970be1036e02888888143014444f404998ca0122030c0511129016e028888d010e22ba028c0a1095e028410e85270a4a046c02880e3002e0b940398325046608d411b81d902a9014608d80db00b601840508051043a149c292891f1246057449081af046608d40bd823703b200642ba82e482bb0144491891f0a4e046c5d980a109ca13740ae85cf0af1057606d805b00c2028410e85250ba5046e050821d0a4e046c071801518a2046c050815d0af2036c340849518dd0576050821d01b6016c03082110a4e149425581b7046608d411b81d90d0226f40aa832d0b1e10640ae841b078617344bf41558a4e0874071808f01b60554668810d12a5055647981031229046e06d805b00c20284028821d0a4a247c491811b17fa06bc0bd817d046608d40918c048237014406d805b00c2028410e8525117e174c49040db814211942cb811b0ae2036a08dc465043a149c19b80e3002e0b940398305064e055408d433788ca149c5d980a100a2247c495892303360cdc2bc831708ce3074650446581421194257c21d187d11962cb80a1043a149c2928465032e08cc11a823703b2166c0718015011e05ec257893a8b370144461891e88cb028410e852708ca038c00a8c510b360284292859d0af212c4374459d8b360c142938465043a038c04780a10a4a06dc25f8233046a08dc0ec893b02ba0c3c4ad890a8b370284232811b035e06dc46d857900ce166432e85830b4a1254647897a8237149c10e80e3011e02842928233046a08dc0ec88d300ce16642ce865d0c9a16d42d4811b015e23ca232c0a104220144491892f123e119418983070b1e24c2232c051014208742928067183a167445f89210c9a06dc2de8c670469077e19684648143028448181df01fe250a0efc0a100a2240c4938527043a038c04b88e3017a165c63685830cba169c04780b0814302840ef8cbd124a15c44a585271766014410e84dd09ce16ac2cd892a8b57149c5d9821d09ba139c2cd8051124624dc040831700ce167432685f50b56251c2b545ab8a5a31fa2b8c32708c9077e4a583bf0a4e02845d982cf00a208742b881df125625dc04080e3012e239a2b8c0a10a4e2ecc10e84dd09ce15c42cdc0e3002e16461728325074115c61df8337059e014449b8923123e303418b80810ae215ac1288929056a03622b8c05106360c944628930866f149c5d98051043a0c9c2b5801704a22f6449489231256009415a8081007e160c32e859900ce) (ReplayFast.packedGroup 6 0x2a2e5458b6308462b2a4ddc20313752a2e1bf8a9308462a2a43fc10310fd220e041888285ab020c16a43ff86160ffa464c083119118ee041863a940b127c5024a9589ee2a522d9c0950b65191e042864698cf044c6334ba787ee2e9a4dac5671369115624f8454990b084c5e4421980f2086231bc0510c6d31ee2ae8c7a8133044c04c4aa38ab22a8a641c1ff13652eee2ab8bba98ff119c2be4c7d880210c263dc223164531e600a800f02a1224e287889298ef04ac0b34b99982200f22c7c17f0b1d15f65cc857c98eb0cb408a854d0831284e2878a0b86d210341cb46f38ab6154a063c0c714790f360638a0b018e030c509404584da09ac379401f803e011204cc099079931be09281a702b101f61f2836307a5012603e830d009131b6225801a97a313ec5e84c6b8ace131a634c47316d505d60998174808b01e4022803a917f08cc45f822c98cf0c941e7841898cb12942274aab89fa10f4555851c98c310f4609cc130a3931661fb80f898af0ac452a4c5387b60d741c04bd197a215125c9c125172517ee04e89de885f17ec21741e989b2135c1d041e383d2078c2784c4981fe3122627c14b08bd31361fb8300989302146114c418ab214fa61fc10d016115be094856e94570fd449c4a15942a28641588a168343066c0d04a11856228420d0c1a1145530f60ee86429873144c1d046578cae148261bc12502b130d627784e307413066040819b0c4e308c2c18c18985f129c0a181d713d2115a615c66f195930a61598a34984f0d844b44c25935e2792610ccf100c12b2656482b91595307626681d2823b047460f4c1b8a9a08d260ac51b182715ec3274c0f887e127c2284c0d89d6137c1ce4c09887a113a602c1a711992fe62ea81d697df0fcc49c4bed94be2f6e07f8a5a975f13d429f4bab89f615125d3c05706052e863288b9f8baa07425cec567176d2e66005800311c52cee1098b368be70ae415f8b3a808f17cc0234b97813e0e1a54cc3df0701237612388dc951327a40e84a87937e06f2504c361073902ee0638a87141202ec5054a879426031e54480c1018e2a1a544ca89017a2a6233bc5ed0ced25c610789708bef0fac29f42d58b1217dc15c82d49727066c2ca457d8afa056a5c5c3eb01f12e1612382b30531249e49380ac96e7333c3034b6b86560ab25b4c47917c9228e2ac88a296cb01b4035854d097d2c9e12882dc964714442a843cd879a038a578c3cf17352b3e1f482d711a50d061a08430959b025c0714abb864e097c16f49c58ab62712555c6510c56113a551c4b70a1a153a54bc4a905dd2a561b08a838a2e13c24fcc4a513f128161358a03887e113a4e9c4cb099a274a4ffc3f1086d27362888223139927f61b483d112b60e824fcc269089d180e301863093ef17c430082f293eb0f641fd83c693e3083c02b819089ab13544f7c6130701247e1fa820d123d27b61fb82fe923f13dc48f49e98c3e17624f2c1c503a5278e27f851c8ae3144c2b849df87da24e24eec43f08a127661ae838293a70e0c30ac1d30bba18524e7c01f007527362ae85529397157c4db49c78be2187c22749af8bba26ba4e2c405086927061fd83c8937b0da41ea49b78a12148a4dac20b0485252e4a58380936714242b18522935f196c28e49ab835a04cc0b240af982202ba4d3c03300b11bd638386fd04d21bd24d1c4a3095a2f6a4d0c5330a5a04ee09c813b09e1267e0cc8caa933b083c4a9493f849e24fa4cdc3110c4d0ffe21083fe932f0ba41768a82932b26542108429159d26565b28425159919be337864e931f2e1428e425b86d60e5412d84f088ab10fc22a498d996a147a46dc8db0531262653a80c514b5261e1008522930b0cac2a748c986120ae4464829e930700d405645fb8c4a17ea4bfc1af00e925ee0d981628b0b024404a8a5c808b01142c24977807211740a845b3820a16ca4adc32312b502d607f8c4f016925d608881af045917ae2eb85ea92e30fdc02b80f892df10f4228496d87e210d24b5c3ed0a7d25a61f6838a92c70d8c1c5495589e625524adc25705590a4e02b819485170a2c009829292ab157c29f4953811601624a8c03305f20944146494d869610ea4a5c6130bf525261f383630719133e307862b089e133c1c0494786c60e424a1c517074125061b0838e927b1594654493b87f215120f0c1c50426078249cc361071924de141845e9267159429f461b8c3624c6329851c925f1884215492b8a2e0e6a494c361124f0fd41c5492589f6146a491c1af04652486328851a923f159c29f491d81560e4248cc447088a006a48bc4bd097601d41ab8436922b12f403a490f997e08f2485c0a90719241e2068552920732d428d4901863e0d5c03a48ff887e126a47dc1af194923e6189862691ef003c0a548f3977201d2478c3e907a923be17082e504a22e82474c03502a1239e474810511cd23a64748a95021a2aea474c10b020e043c54b48e78212041c55545f398d217ca471c29b1193232401f48e187e203e246ec025056a0a6c46dc8c90079235646a8b2705822c7a46ac2b505762c8a469c40b08730da41e84433887214d421948cf8216077405748c786d20f9420083d0918b069c0838c089187230c185831516d1230e5b9830916d522fe288854e9173101421848b584b6096427848b387de0bf2169c2d31661)) (q (ReplayFast.packedGroup 6 0x35363ed83a9074a20b23b9cd110ee619cc3ec860f1a991dce65c87729a2334444924d3f8c1e1f8c62987da969734fc6a78b3b8f562494328860f18a61eb256fcb35162e08e455f48c5967628fc59b8af5156e2c6456f8081024a23125a1c2130ee5232656f8a3f16862d2c01188c89aa31f643f087cd0fd22f143df4d4f90220fec40b4d3f8c0219d469f88169a233444328860f0ed2314c3b54d4d98a61f826a5c3eb07a135261b582609a8f07143b64d458f821f3c35487da9a87337c3ba4d418a2e0e7269fc805102220345e287fc9a7b24c443d46a986621aa230dc51d0ca2175466f876d0ed61dd430d876897571ebc3d687ab0c361eda499c3f1126526561b883d28d5f245c33a8aae8d53099c1d18b60879b034c56183cd0d5e265435446758cea2eaa649cc9310b934461098be099ff083c0268190955f33fc6884aad89f6263c1bd8c8c941b2abc50682b9155934ee21f89f8893705b424d457d857215f224dc2cf093534e610481f29a6f10fc24c4d358f4a146a3c1c3db07c61e0a555c263155522e62028aa28ab7156c45c4d3384b6098248bc91707b60f7441e491790b60f8c422434d8ab60fc448b854e867b0d3419e80749a63159c1204bbf84ea2efa636c56704852d8e5b1845088931124636466f89f619ba32bc65708a12e1e27d84a702862e1a697c089066934b62ac85508caf187c32b4b238ab22c8a60ac4ff182933ce67988629a57050c3654a8987be0f6442e48278662209a213c8a7084e24e24eec143151227722f5cbc70bd6074a675c3a319d534a61cd839d06521062690c011002a3482056c0f501ee00bc05644d588821352693c3b11041349603883589a470dac48e43b9877218f2690c0ad01e92f16133833107462f14629442f866210ba68fc3f712a9323e19282de8b8b0f84646457381aa03d2093c1270ae617140b74c4f8e9e2a324e0c619138121061fc8552906f1d446464601908220da177c35d05a20e8c133833107020bbc30086108e3f1284251871e8e9b1284251874c90af004400c828c906f215c1f083d9106d215e41c83dd10ad2d6629585dd03a21334481474f8942128c3a749c186ba27023a8c4a109461d42563cac70d492d5e27f84fd0f212d561fb8055191d2b1e1d383ab10551e763ce83a30ef921b61ef83db10d91fde3fb8808901f21b41ae88608fef0ebc3fb46b78f1a0ea43bc46ad87b6203a352c6b70d4a0e8c3564ac3954a2bcc51e8b17157e30f459a47a589f613fc27e87a4884700640098445189d10862108b5708522b1a210c42308422b0a562cac516aa10945ac411d958a2d645218103023932d665a83009a3b13d46204d1b85062a5e12882de8c97192c54b47578942128c3ab4d1986622a5a353c3b3075e2f0c353442f876210ba68bc4a109461d521dcccad191a193c5bf83b919f133b6098814a973f09441714b87995a2dbe5c3865109a22e7a5b1c4cd151129565b18b6f056a29524fac9f50a41325e04e893890870f841ec88429923050c362484b99220f741ec884a992321b41f088449793145422584f093ff159c4ff4853866210aa33bc037051d185648185e5099a324222ac4fb09fa214a213c263013a33b422a441f893e185220ec213083e109c20e823d0cee2f2220fc2130a3e325c327841f16fe2f2268ac87707c22142689c039006a0e42688c85d07ba20fa687c4a1093e20ea686c2e106360c9c6354c038946300a4c7c49f131e280a601ccd3180633e2685c4a70be933ae1358cea93df27bc3184d0982861af2683c34f17a70fdc5e94d05975a280a681c09f070534061d1826b070133fe1ed83e3108d33f601c82908c7b18f46694cfb89fa240a67cc4ad0a02151267bc35d129530560e28c1499eb09b42674ceb99d618441c0484187b60f8c1ef884099e70f6c1ef886e99e3027c4e9473f874a1e6230ac4a30e7d0e1e30a838699df0714282857a99db27a40eb442f823210ba048c091189132fe65f851e99cf097c6734ceb8c3e280a673cccd05bd338e0a18cdf838a074266ac49f0ea5097e00c801304bd334e22084ad093118b62f2862d18c91d4e25184a10ea5334604e89d284bf097c1288c4e999f117c245828c9527128424f880293a7274c5494ccd86360c9c2634cc984ae0c8c16f4ba1974232b23cbc7970a3e21ca609c35d1825330e5d68450997f07145d04cbb87e60bd418d838b06ca0d8c172491d8a4a247265ac2e5067e0c0a48ec50f09e10a161f982851239325e1098c96983b01bc0388c1c974f015c1078c87196909f613e8ba691ff127c47f4cb98a06084c2a34cb589ea015c10783f7194932ce2ae854e9827110427e8c1299270ea44134c1d82f600641724675992619d2549c51b0ca217543078a9292632e84290463d89f624c431e45d78bea179432885d7183a14724facbf90ca1186e1ae89f509f6186a658c36d09e132be28388a299570db44a14ca986da026a653c03902a1329635083029947004c0a844378aca10da650c4d70a7d284e1528a12993f00d40ca466f8cde146a24ec4ad09392e4e23380891725326e2ee81d2992f243c28f4c938ca632b2648c5d703a5323e1438302991b17d4645c651195920be1d183a5105d321e22e819495971f9c25687ea95270e0c26981d2951b13ec4814a8b996a14824caca8b084210a44ca837f1519) (q (ReplayFast.packedGroup 6 0x1fec3664a9981e62a64141817d134e01ac0bb4a9984a6080c117845d01e6098c54c8a9b153a0d4e1a98a9f96861ed21a9c7b914ae0fe42a1888306a5295e3ce8a56953b2c1c56d817f16292a6e101845d1a9a2b7254cc2530dce080c4d5822f0f722b0a1a9cd111675094e129803301e605f414189a708b209e45208067154d09ee1b18d4a84a703cc0be825304f60d4c0d9823300e20454156839e86a700cc079817d04a609ec3cf845d08b2098c03384f50a2e13c41ad836906a6252e3dc886c90630e8c4d1883090db1f643ddcd550fd11ee63dd87d30b670ebc3dc435382fa05d456e8ab9041202e44a585b310da148457b86510c1e18641a945b3963a2b840bf8b0c86a716cc1a9494b95362a740bf8a9e90db1f64436894a90b312b442c43538a862b2c1a98a9895ef1484328860f17a22bdc3e98c530fb92bde1fd8a9995321f4255cca891572252c4354ab98a422ae43284a89951233ca55cc4a30be909ee00c827702ca01ac4d3425384a600cc079845908ba05f4520805904ee199c13d84f515712bd608a839e957305f45fe8ab884f714b413d84c6948301ac034823284a700cc12983f704ee145c52082090f3e07ba520c1f5160213bc4de8a409297128c4a5425389ea00cc146806704a6145c12a425380660a34129824f15d92b7658b8add02fe2c22576c4e307392b1e29086590c4a1c5458c842b06621c1255cc79f027a2ade00d8aa98a2e32c23a3c749074a1d1a079c0f30d752a9e3cf8a94948727dc5e8484d8f4a240a3cfc1c910991d76260879f0a7d199e01986668e971d2c3ae83a30eb5290628b8d29073a01c415649f7895a1cd24d0cab70b662a9a473c20301a522fe035806d097d227e10482030172076444f854315c2290c58e8ac50102047244fcaed165629645818b790112227a441c3691a9503ce22e80f290df128467b484d8396006a423c31f06b11fee10986d68f6f06d40b2479f84f6019a3cbc31f073d109655c8af7167233845544381865a15e403784be85a7208c4168835103a0f7c2508b5882e3132c1c0410993ee20d2079c05701e6254412883f51a360b8c192836307a603941c640f3841e13d408480f31266041e104857481e7083c0c6842504f20424019805701e613d422c810702e2355a083c20f07ea013402b8107098a1a841ac806700e20c7c45f4107841e063426382d30a5a05ec09c89ab07ea2a541b0822f040e268449c80e5020e2b0c51f88e7118a1e5c2a18d5b148203145544797957a28ec0668882820f0fe41ca81070d4a1ebc3ce87128d4b1a9438d87b50cea0ebc25687fa8e371e745a146a5966610a455e42d382f614b409c89ab07ea015c54a8361045e081c1c680e507aa1a9416986a70e351a9656f87b685a71e7c3cb82d2884b0424019805701e6083c27a828d00320634212817b126606bc03344258d4a00cc02b828d00320134107818d109a05ec29684c500de01cc0d7803300ae0a34129824f176a098c212457d84122b0a212c057041e10942be80e50b0315e41cf457d81ea038c1048d4b07f2160431d86750afa076c1f08aca8b032b7c2c0442580ae083c42380e507aa1804212484781ea2bd407146a58066015c1468019009a083c29a83f1109918ee56386a51a4e21822bec6750afa3232083cb49168e2bcc59a8b41147a2d4455a81a908ce041c31d44259a9a211c1fc8943040e2d245a38abf084a1e5a426c18d098e22540bd4109841e04240c64815895a2052084c03300ae0424039817b00322f0c1464109978604223b9cbd103b62b2c1f087728f2f2134168886e821326ac019805701e60134107826309ea0a345da8019049e094c0bd806f032e06bc033893306b2131c29a879702120f54580c0e501a1160652b88171032201467c83e10942160252bcbd1119312b43d9479d995a30ac327821316fe33e43b8477389f6240c2bec4a103b512ce25687f08213038c20c81090fee12cc4a182030f3a23142a183190afa2cba259c7f714ad042605c84b30ee6354c10181091566150c55c4109918a0c2c0848b93168a290458d82b701020f12462cb4d0a862cca3b9c9430ee6080c2a18319165e2ccc2becb1515de15f451d44b39aa6080c4648b530966231252bcb7b16522dd45b88b0114ae2ddc189857d88ce15f23cbc0570f2e2bd66a583f915e927de250833113ed2bd66a68af50fd52c661ef83e1107d2bd63fa85210cb218943e783e108560cc43e047978832250c3cb457d810215f23cbc6011a9a34fc3288d350f2e20d4560c86b10aa21ec177c4a105dd28fe5538af5163228fc59b8c3d1581356e57b8a4115522c6c59c808118092e4e2a18adb165e2ccc58a8b9315dd03ce107818d09ea06c4257817b00e20c9c00c892300ce03cc1464d598a2e0db40e584f096972d2c2a240f387ea03ca6abc3f506ce006c052838c9aab0e8c3df47bb87520e943dd48539262214a6a2cd450fd5354e495839f06d60ab265cc0d104112f161fd8d46969732e43b689ed87f61daa431c7d90f9a099c3df4853906a099c4354847908e148441a887310d621545e2887a908f194432c860f0c4a209c6298823107e214c431482790de211c413842a901b2d0c59a47f980ae27b23cec77316951e4e3ce87928fef1fdc3fe880d0746205a3fbc7f707520e943fc4d4d9a9a20d443583a310f5) (ReplayFast.packedGroup 6 0xc9c11980e3098e14dc1e680ac83c3140c0f0440b801e00c41e280c701e611fc4a9805900d601a40368a41117e0ab420c84c70a6a14dc5f2814b002a04bc0718d21078e0f3605c81f504062684212842311890f1e6a683c6801f03cc22f83c508fe10bc00784f501e6117c2728055088e0f1423f83cd0d4203a407684ed09d6026c00d43cd89be13ac1e6400f81e611fc06383c508be10bc26f84eb0816003c2628420801f131c29b800e88c7045420c80730465003e00782ad1819003e036807100b2003c01780e301e910be26f84eb0a6a0fdc21044238616150c55e8b2d15de2cbc51d80870cbd108620584c70116211c455839688172dac23184bf00de316a1e6c2fd12b616421e3ca890eae2a2c3fa43c5818e03cc21142db8f3a0fe46a582cf05b62e042108aca8787295c1fc8d4b059e2324656865118021c9c3d9836f8882128c24c42db84261c7c31e877084631e7431d41098e86353c601881881d728dc59082b51649031e079847f09ea083c02b80c701d60fc449984e50a4e117c171818b0eba0f0c0ae40eb81d6111c063805300ae08c4084801a8463111c26f84eb08fe06e40bd845b041e06320dcc06f00e6106415683a082130fac16d40eb81e6117c0a3813f018e014c02b820f08fe13d407587f71a9a04241b881b90a4e0da427882590a2e0fe43ce41b982120dc43fb82e306de1d740dc852d046222ac26343718c76006c58080a319510dbe29780ef0372034431d41b9995a19442ea8cdf03a22adc6a389ed0f3904260e181d10bba196c656863b00361e7c05188e681d703cc22f818b028e031c029804d00ae083c23f84f50372042407582ad11562dac00d807300e20ca426382330a5a2aa41018d45166a2d3c2a18b508213149c1f5853f0982042216dc37101c20964169cc8f07a904261f5852706d213c412c851708161dfa075c18b00a6013402b820f0c020b8c09f80eb0bb2042412dc36d00350426084875d04b6006c4068cab1552211c24b425b8ee60fe412d84dd0741096e2788517045e080c2178543160e125459841098a5e13c428b822f04062b7a075c601008604243e782d30036134c290836d01d6096c1fc83a109ba0a9e3508d4484b7196431286510c32180441382d1078d03ae1b680ef01d6026a0dcc0f308be051c09f80c700a6015c23f8043038606e414a8cc9055a0ca444184d48373096c0dc425987d609641e9425b87d613a461a840b081e0b7c2bc825981c2006a0dcc0430386180408485d903721e7c11782031686218c59641b989c613bc2348772818f083c07984f5088a117c0c580c7126601842b283f1022f10ec2618c550b9e12540ae40c7818e1114079845f0316013402b820f08fe13d412c836b05b6095c08b852704b6352a08bc20f00ae01340c582db054e221c12b836b1a9a04fc300836f0eba131c29684f104b613e428b822f040631dc0dc8075022e18ec646861b0922124c58541179602045a1b7c2a706d6006429a852f01de03ac26384f104b61edc25f8517036e080c0688a3f079a2f1438942db86d609843bb836f0a4e0b6c29f84f109821eb21b7c2e1064a0e7a12cc0c7088a03cc22f813f009a015c107847f09ea1fec1b7825704b2221c3ae84c70a5a13c41e283951a950f1630083c505a6176428b880d845e080c40643c58c0214843278b7f1a8a17643b984f90a2e08bc1018b4b0a862cd21b7c4f501e611fc222845f027e062c06387fb009a083c1e2852706de14fc278826109820b6c3d6c5170eff08bc63b81b900ea103c2f9c0df07a50f1602b83c506d6180413082cf05c201cc0388327199a08cc29684f10be60b4c2ec851704062d0c2598b3885a718041698ac110e5197e23388dc8be7133428b861a878b0dac021820f00ae1fec26a86010212176400b826105c201cc0388305064e0c6c666823301c602b43d6852d0172080c27884f90efe2d0c59c8ab314762c54599865f033e03f42f9808307891dfe300804302121764290864f16fe1dfc5a547fb8032013402b85350a5e1ddc6a488b5110e131c3db8517045e080c56140c7888a03cc22f813f08fe13d427784e3018e256c1ce47ad92b60b8419289428eef14d41f58703999a0b82063c20f09d224cc0e184ef009a015c0218261052a1ddc44384c70a6a1eb41ea8d4b01ca037c19480d100ea08240cb80d10e062d445478b47162e2afc55280c7062602423d6c4d51a9a07442ee865b195a21b226ac60109aa042232fc4b3195a1dcc32d85430cbd1dfe49884b28eef083c274893309c613bc3ae832b07d612fc0378d288e270084381cd4d174218ea010ca8f156a28f458b8abf15be008226ac4d51262218a2ecc7ab0f4e1ebc3d682ef0f5113562ec893110f22184407850109a9176649881d10e2617642fe87030589042669e87cf10a624c408447758eee1de41d2877c8e070cc438140f388fe03ca389c821103621bc41246f98a2a1e7c27846f1997e1dfa33fcb7d0ca217546a1442f89f6146c5e8864f07f22dfc4418b4a85f3208c419882d07be128c67d883484a705f43ab87750fd62c644c640f381e605f433382530aca0bc61f8843a84a703cc131804304a60b3c4a882f90dd22f0c178867f0e261bc437c870309520f8421742f1995a19442ff86db0dc212a41f082f084a711740798253045e080c3748a99153a))))) (q (q (q (ReplayFast.packedGroup 6 0x92612483691a9633244a1424986d20f0a069c60101a508fe6a682dd106d034e23f80d283c701a469240d381a60f1a0d1c3f507e20fdc1f583d708fe0f1c069886d191a078c3a840d381a608c43b98543034508c668b87d910c633dc3f0411f962a2a040c38ada8057003c27a820d0ace00ac1f8893301ee03e464c82408057159c106800f09ea00ac1fa853f047e159c1fa811e80c32ff435d818100c1047e27a820d0a7e13941b8823108bd00ae2b3820d001e13d408f802b0a7e08c411fcc33048105e609681788463083407b80f9046218e20d1c249106d00ae08f8567041a003c015814705b60642015c02b1a9a159c1f583f707ae0834120821108fe068a084c359098d035e08880e280570fdc1f583d7023e159c106800f078a0f2c4c1847f005608fc108810880570fdc1f583d703f2035c153802a8797047c1e283eb0ace083400780f101c6044412043c5802a23da08fc567041a003c27a811f0a7e139422f837181ee03e41188097193200dc033825b84a2006a124cbd107f61d3c64641bf895a1f7a0d1c1bf05ba1d2c124883110b5042612d80d38212068c069411f801e047c6a6820d032a0fac1fb83d7037e034c16ec3a50e9a323208fc00f023e08340ca83eb07ee0f5c12dc757151600ae435802b10f5068e61583fb189d00460088019199d047e007820d032a035e1fb83d702120f5c1f583f701a6035c54680d50e9a3344078410984b61fa206bc0d3195a2a34328874d13821d3a069c2490fc1016e18888c2805720d442a82ef10e5003e007856709ea083401583f50a7e149c272805b126e3434007856709ea08341fa853f00ce139422f82790b5211fc11b833718e2045c0be818d05ba26ac11885ab179e2f5c0cd85a117ed016e007820d0056034c02d8c6d001e159c27a820d07ea14fc2d3841b19ae018411b8c43066e16ac64e8c710252277c07280a9040a2f3c0ec821f0ada047c2db85b51912189c0af83051181034e007856709ea083401583f50a7e149c02d83370b4e31c406980db01ea03f405485c30ada16944898c75012a21fc2e640d389ce0fd4072845d0721016e2b384f5041a0fd429f8cd700c2149c050806703460b3c62a8d0d0ba61704173805705060c2412f85b10c6e0ac4087805b0dd900ae007820d005611fc06983eb07e20fdc0848033051a006416e866701ae269a084c47f0212117a16ec567031a0b6e6288240821334c427585670212131c0458359108e221c0398071128608d2084c1b702110a9e3ab884c84bb27dc39783fb0ce9096e3a88a8c84930fec6a841e3874a16ca0dfc751191a1fa2069c47f0ace083427a853f09ca034c22f411797fa3082069c4dd09ce2f7c1ce402b801e083427a8cd700560fc449980610ace045a015c45d001e159c10684f508fe00ac07780e50a7e139c26e857501a6260c00b80e997ae0e72069c52709ba139c06d80b903f231dc2d285ab19c234a41cd8115014100ae23f800f0ace083427a80d3005614bc1fb80e9136a090422d80d103c608120aec60f0fb61f8c3e085e30f9d00ae66b80310ace083411b84f50a7e149c2d8857500c2167c015825b029605f402b8d0d066e019c0ae8199188609242d580f518e2305c0df808f0ade172a12dc20d01ea08c600c80150a4e038c60b807101e715ac03340d388fe003c2b3820d09ea139c5c7853f07d603a402689b50ace11fc12080d3040a087c0798109897e31d4084421584ba0b72079cc6b108e03ca084c32b073d03ce443839e81d300c402c895301af22fc63540d38062159c0fc80d300b2051c1b5825a81a701ac03482350481003e0798929001d031e260875d0a7e33342b540ad8d6e0ebc3ba4021955e324c2fa86510a3a132c30b8454801f03cc063800f0aca0fc423f843b0042004c01888ab181a117a02ac3f9086900861a58952801f003c010836907d60f14079847f015a117c26f844700aa034c1ea8b010799034e4ad8c8f072d015627680550f720dc2056c47f018e003c01083691a9a1fdc1f58527078a13d4018814b19ae04c428b822f040602b429f84c101a61a8402c806d05be0b6c1ea8b010c75034e28b836907d6013c567877e815b0da41f580e901da0f4c06983f90461008600783c5018e03cc23f84f5004202b4027810905ee0b5c4ad80310296335c06b83690429094e0db84be842b0fac29383d301d214fc260811d92861dfa06bc95b0a4e0f2c1e781310256145c1178203154a2d2459a8b41156a28f458b8af30612020406b410986d20422056c031029601640368a4105be0da409583eb07aa2c042be402181e611fc063800f078a13d422f84eb088e0084056810987d6149c1ea82fd01d21a82010c02109be0fac08489fc80bb2b7c104889f0172017410a8ae1158a0472084c3f9021104be19482ac82131dcc373402189da13ac01080550036038447880ad92b63032010c73900420b7c0398071046605943fa81f504a500861f5852707aa03a4153400f88160fdc00783c5018e03cc23f84f50dd202b43fb8109059e0bf40108211025e1d0c408881710320f644d1412f91922e02010c0670d4203a40768cb9004104265d58108815b1ba4018814b025604bc00a83f7015a0bdc19f8421045e118c6a9442180ce1a840768cb901a62b7c1e6c7b90c7502b61fb82fd12b60b945d4807300e2) (ReplayFast.packedGroup 6 0xb6a08bc5651266238407b82db0a4e028c06b807105c2019a02ec021001e083c0848195028e052409f802b09ea116c22e819102f601bc02e856505b50176107819102f606c40d7807300de01ac4d5816d00ba0d64296811d03da045c1b4815d137a352c07081cd1a66006a0aec7b902ba1fac33f86f082bb0b3c2908651180224c40e284d1093a1dc208bc7a50f7214843278b7f0ca20b84300841902ba045c2ec8773169623142a1899703b504763dc820303ea070c498401f94b2007c542410987e214d4010820f001e039c0a3805c8023111c00840e78042003c03ec20f032901760c8817b00d601cc0d8810880ab0084107800f190d009e054843501e202641c6402188fe01742b281a3129a00843fa805d0aca068c024811d004301742b281a3129a009c03e802117861f041da8698804301f402e8565004e068c67388c70eae0154010407d80ba15940d1894d00ba068c00784f502f206040dc83631292258c073827905a601f20dcc1a300ba1594118843507f219d40ed84a3191a0f740df418192660dc4273896882f301742b281a3009201742b281a3046201542518c8d0cea12b40ed83e30fad031e1ed83dd0ffd017602e81a3001e031c141830119760c0a063c05d0346009c43687b90506229a02ec02700ba35343fa86a70fd5017601381a300ba031c4b1894a818f1b9c02e802b004e068c3dc8363129209e4144817904f60f541fc818101ce031a0c0c4471aad031e4a480a9041213d429386a10cea30ac06382110d4a1c6c40a417984f20d8c64783d318ce0e6202ec02703460174453817880bb009c0c0805d02f214c429b81a3047611641b0828904f2068c22e823d055a078c26384af097e06e40da8d5709c604f20f1c1e30b0108f611e84c718d20e041cf423d858e1e5a11dc0e71271060601381a3001e05e407b828904f2355c00a80e300e2044c49f839e82f3180411f81810e6d05de27a8ca4804f11fc01385650346003c0bb834b174a33344778401086d05de01381770eae159467387f5118e1f3c3f987e307ba33ea08ec11d0e6d05de013856519ce05dc39b88c7023b1f843e683dd023905de013856519ce05e411d88c702ed08ee52183f904f608c6397872b0e6a12841dc4179804e15940bc8ce7118d018619b80610b3905e60bc823102ee08ea0bcc1790463245c1184179804e159467388c7047a0a340bc423d89f6146c328860f0e5a314c397423b8e5a1cac1338728830b15940244179951a12a436d4049880210d2013c47f0056012401381a3001e08ec0bc81850fe908ee02480270fea0a0c0c2c7570f9e2a2c1f087ea809311fc01381a30056003c024828302f30c04181825f06360d3c65a836307220a1405284f50036111c22f80c7098605e43bf404980921b9a0c0c84b023b1f343f082d10239017612f82e28093012401381a300ba0d8c1c8809d014a02ac11d818104f60fe40c28bd08477068c024802700ba0d8c1c880ab014a027452183f904f6060612f801b088e117c09f89f48093009c13180490e6e345c11d87bf0fd21f34198823d07c20b3c2fa818104f508ee3f487cd0fc20b4411e4049804e012402e827b07f21dca0c2c1db159612a41f08a8c80bb017412e41778dca1b7c25183b880bb1dcc02e87510fba0ee43f3405d84760fec3e2404980562494013828904f2098c00782cf1a360b8c64780730a4e0d8c12c8177088e11740c2805d009227dc5f041858ca2061435e423d8f7e1f3419884a907c2192a11dc4a90b8906162ff87a90f5e1e9c1f08d18809301243cf8a95009106061fc892e823b128c330861d19a61fc2013c0270dcd045e5968b3d0a862cfa063c527078d009e01386e880bb06045828a7f030a2b62013c05d0a421964312847f0346003c08b802707f22f44521879d1596031c08e82ff065e10ac1ef84ad0fad04761fc825f023a0cbc215811f87be1b7208ec52709ea0c0c5aa8459078d031e5e880c709462a32063c3d907be2162013c2f911060be408b805d005611fc0d1800f059e256c16b80270606130c1a7811f018e05e41b4811c818f117c06384eb128506060c0817f030e29f20c0ca7b03022b5a08fc5210ca2175408f813f06d2250c211411f88be137c4fe402780ba0be416b847f04be0b3c0d183c30a4e045c015800f09ea0a1c17a845908ba006c01383c7018f14843288c01045e295c101811f0426150c1b78770804f009c29b84c7095612bc25f8be1036a01243cf813c804f149c17380c7078e290c29086510baa08bc1018423118a009c024c2130e39009e52185210cb617b411e8be104762a04081819f004e012217cc05d005611fc0d1800f05f20c0417f8263067e0d4c290864f16fe2f842a48acb07f61b7a1a9cd5306a5097612e873085f301740d1800f04be0b940388ccd0a6e03dc124c0e3012e316208bc02b0dad034e19b8067022e16a202ec47f01a60174124873905f20f2c563428d8db60f8c36e424980ba034c23f840a80bb00ac069847f0346003c12f82a7199a14dc02e875701f2027430a823396321c5202ecc8f064e01cc038823304921dcc146831b00ba04fc07c809d13e90176039845f088e059402e428d88420a32211ccdf0e39108601b80f888171dcc1e5c3f911050f1e3cf82dc878703844ca42dd86d22a0a16dc53f199603da153c25f05bd)) (q (ReplayFast.packedGroup 6 0x29dc52d898905f2298c07d83151832299a301c2af059a29b40128b99187d17fe12b8c688bdf296c4c485ee8be7130c53c45ef85f2298c07d8c050102299a2f6cc110081178e4c480fb188d16fe09d817a8963021452f41f78222297c0fb8a5a85f3296c2588a790b7e0be452f45d986ce29aa2e5c47902c916fe52d80fb00de281c4c48a5f00fe29d44c884770b12010401d82bb004629bc5b48a60896316fc52f8a0714b6030425845c58182297a2e1c31714f116fe03781de8963281c07d812b14c2008c2588a6b0222297c52d858500fe1952258ca5f02662994503812b14c2008c03f803b0b1617442c78a6685f3076417c8a65034a01bc0b1812b14c205a45038649062e12c20fbc1f714b916d660f8a60896311e4537419d833a299a1e6c19b14cd057e2618a7281bb29e4186808908c2065c1528a5b0216001c53181ad14ca267c30584b5092a150c5388a7701ba2eca003c10b03ba318c6228c89000e057a06ec40114b60f3c52e81050b0a25241db8a75090a0f3405c80dc82e729e418b8319062629bc53b8a7114ea0a946648bb317de1004206848509623532094ca5b021a29dc0828a5d08c204a453a85b514d606dc53c8513073a05cc2dbc49514e116d60cb810b03ba057c2df84771322281a0c7c18f02fe1afa2c9c1990b2516ce0608a5a8b4f06640bf8669037516860818a5e8b3f0b2c539415b800e056a12ac8bd1176307c01d8a61003a04ac012801b04aa29b22cdca670112067c4d581bd0b2b05fc5324083810600fa2c9c17f037906a60d48a630112190462e860b062e0a7c23089ab17ca29940d9899f14d616460858a5a853f0ae418b829e8b032fa4530436783ce29a20d4ca07011206a415c83c285eb0bd41b34173879e2eca091c19b0b2a2fd4091812902fa05cc532433994be02340808325911229aa14dca5b1312233207ec30901fa19042f78c5d0c0a0a6c697824705ce0c9453640fd833e022418484b50a82160414d8c5d0c0e0ce420d8c6701f91606122858117510c961928581879e03f22bec23914d503f652e80fd14bd15e61648c688adf083c02680f888cb156403a810908ca228a29ac53514920ae45b0453585620ad452942db8a6a11ec0da832b05b608ac25f45618f66084c3b8439587260e5409a42db88f60b6a2adca9f0fe9103e207854987d617ca176c55908150bae1fb82fc85d30ba454882eb14e50ba617682e914e114d623d81b5065614d42ac84be8a8b020c5b982d28a6b06d423d832b081612fa281c40f173513864b380c911ad134618684d089bf2584169c2e905a5135627989ba89a3020c44e440389e6080c44d42998066100a004cc230afe002414c44cf8e46050c3cc44cd9a121bba262c3f11279115e1f88456898309fc45344bb87e2156a259c8e901e1073600c8017039912be0c0898f0c66133464d44578a4a166a218c40d0d0110be13681808433164c10c437f810602044d6437d935e337a064ccc501910dd6648871085e71294179860308ad073e26881d08197135c26c839c8193073c06580c91115073e0e784f30d2d073e0e784f70d29073e1d4869306fa10c41ba837f039e121c21744318a7224f21bec09d0a7213d429d84f70d560dd41be83a9074a1a8c35984af0d7232b4328861908620fe420086b10ae60f22218c53909ae14cc26c8397059610c2212c4a7084912be29c89c4839f10f427e851d18c219440e7862b08a5113e314844e893b0b0416189d68933066c0ad4497810605e2249c49f1a09045e27f811689231054451446990ca20bc43a445587521152231c829105e207a22ac3af10bd100e27a84f70cc90d062018340885f0e941d686b4885713dc1078bc0884b050c16b4423899e2482210ca2105762b9a1f9c3f305060e2a205c50f082e154a204c531031a034a0ddc1bb183d0f561b08d4087a713dc29383e70a7d0f4629e819087970d84495407b830e01ec5d843c7869622ca1e1c31718fd0ee62ae80ad0aa50e0638b81430d910dbe10680f6864b0c9459341bb937e06ea1b3c31b152d0d4e16783d082a700e400d827902a50c062b0843a85f304cc0d681628017002c2ca42db836a05a216bc2d709922d8a16bcb6f0a390b560408a87007d0b4e183833482a700e40a9428d89fa12b42a2427b86da0e7212fc20b1a610976206888284b311e449f423f86122e1211ec211108108ee040803e84630f842fa41e387ea2eda0edc3f30715046e092811b18dd016e1fc805a8387015c62641bf893e34da0dcc3f51215068e2928d1c8303127c5014179857e009401e41778b7e162401d800302b505b606082d5057211dc32280090002236a0aec3f1138904761ee85e4822f243c28e410989762452073c2d707a1031e20488a2815b089c1128074813700cc01b80f0812f2f541ce405d89c2138c04d4055818e20041f1880680430f6c67b401f815a1e4a007c021001e083c02a8195028e007c0a4802b87ea0d9c1c5401f88fe0084107802b001e007c1048097032a15d410783f700b9025e00f8021041e003c084819501f203dc04b8982803f003c010801f00fa051c1fb820f09ea047202ec45d02ed007e27a800f0042083c0848117032a0644096805d02fa05ec0d887f501721f643dd84b3003d017602e83f70042083c00784f501ce051c08ec19102f601bc02a8303098a) (q (ReplayFast.packedGroup 6 0x48414e400b800a29bc0058a73010e02bc53c831314e20b2c4ad400b801629dc533800314c6066c2588a0700ca29ac186888914f102be0b98087801629dc533800314c6066c2588a0700ca0c92005ca670006298c0cd84b1140e019453580d906160c641888a7314f229c40db8be2800b001452d40098b4229da002c23f14ce000c531819b0962001453c8317001500160af8bed0006298c1848a070572299c0cd84b10b0d000e53384b1140e00140cb81b5035a06cc53c8a6514d60024539830d000629bc15c813314c204ac0d4808708c212d42a1849514ee29c44bb80fd022229b2043ca0714ce12c400281ad14ca0024539800314de0ae40998a61015e31da001c003000a06b453281b5024629e2001c005036a29e4533800914e606b453281b314d6065c2588a07055e04cc53082af061a12c450380b30256281c001801d004a006c536827302a1002600281ad14ca06d453c8a670962281c04382af0266298453482cb001229ba0a7c5c903ed04ce011803f0b1617442c94087800a06b453281b514f2021c537812388f2256c2db4087810e048c17a8a70824700140d68a65036a035624a8a78810f281c53682b5010e00140d68a6514ce035463b818f14c1035650380af815e297a059c59112bd021e00281b514f20c5c0d68a670962281c230808714e20bd45368025048e0ad4471408794f21254532400581b200145398be314e202cc0438a6e8167001453980d9063a01d2043c00514e603640438a77063e01d2043c00514e6299c2618a790b42067c126830f0962318c62e82a1033e12c450388f90b0611845f28a611312307a002ca67016629bc043846108ea29e40cf81230962281c06a801d000a0094011863f14da29842fc845d025617442dd814e8247281c2c18c31053d021e0598a6f14ce281c06c8be514c2008c06a858b0ba2166c0b2808700e902ce05980d9065601d2090c1dd14b5042e01282bf0a89035615c8082816f2624623408794f20c9c538832d14ee077c1268087060a04cc53281990b4230b2059c19d0b9502be2d98bdb03b2299c258800306ce29ac11c8a6903d6079452d825502ae02ba058c4b119022624020408f94da0094161854514e21634304832312b624fc0908a5e80cb296c085829a80130c5c53a819f09620aec00483c314c5002653a82bb188629ac52d89890216002202fc24f0af1017652f8a0714ce017418280d900ea023c53180b314d6017c0b6890103b2297c11c8a0700ba018c18280d9117a22ec20c80b70a2e0da452e8ce9026a16b41df82170161017e5358239140e0174060805f00ca2fa45308475037605ac2ca40b7917a22ec05b40b394be281c04780b314c502de6338a71061e29bc23d839502c902ce06c854d00ba0d9c11a408f80ba03643218c3d03b2306c535405d836a06dc5318c3d14d5000e00b800314de017452e808f060a0c541878a7714e20f3c172408f94b6069c0478a5f14ce281c0608c48816305ec532400b88ce15fc00582a080bb035402e827b0007296c11f80b714c6299c25880b10166118452d800303ba048c53540b788f202ca058ca0714b6171402f80630166118452d81a7011e02dc05840fb94d625fc53240b3802e02cc156859f002e02cc15682af14b60cbc043815914ee281c4c480fb00c6041452e82c914da05e42c68609066a0b9c57882e881f7005c5038989010e296c04780b101f611dc186858914f205e42bc8a6c82b3021c52d810d0616281c07dca5b034e023c4c48c228167296c0d3808f060a0ca418e8a7714e604340438c230b8a281a001ca5b034e023c001830506520c7453b8a73021a021c6224003940e299c258801700060ab423081a7131202cc05bc47702ee03ea001c0b708ee1624503800314c6299c1658a73131212c40bc825914d9000e50380b708ee16242d68c07055e069c533823b0006056205bca5b016e08fe07f8a5e8167296c0478989016502de52d808f016d086e0e58ca883ef191c52f41a78c16065c00a81630c16069c53c81ab0bb1077e15c8a06834f182c0cb801503bd067645e88bb072a29dc53c813314ca06941868087033a09645368a0714b626240868bf302f1067653c8a65064616da0b6c54114be03fc0ec807714ce06d40608a6903ce29ac0ce82390436178423a8c8117ca16d20abc0c101fe00042cc41218bce33645368121047e29ba090c2af0852021c0908a770616040c19982e702ae2e6a090ca6d085204845038a79004a033426841218852021c197832b08e624fc503808d14da03340bc85890b720ce4444857d0241055e1db83fc82230ac462f40fb88f2298a06cca0701b2044453982c314e9036653a82f914c6044453980d9061629dc08a8a6b14b6297c089858502da29bc1838a71010e10a406188cf0b5e182419d82e70a05036606c8a06800f069c00340d985f2298c1e6811114e6021c0ab82f914c603ec06c4087810e297a0abca070bc60be453181a702ae29ac4c485ed03ed178e230816d14de01c42f1893f14d9178e01285e282db296c0888a7314be0c24043816d140d05560ee8c6e8223281c2f78a6b0222297c52d858502aa17fe23b864482ab17bc535811514ee262452d81110b0a297c03f86030c0a29bc2ff80fb0c2a05522ffc319062229e42ff8a708c2b0be4305c3cd14c518162f78a6b022a) (ReplayFast.packedGroup 6 0x10ee045819088731f941f087c8885b1e2c1ee878088531dec1d4878e88470fd4260436d86da0ff2114c229097a2c8a207c40d08710d4e66983f906a5101e030806687ff045420c43fd8a2e025a1fdc519001d0856222821487e70d3c19f807487df09c46ab4231894a08c21f6c3e50a7d037e1a884ba816308341f580df016201641b743e786d2103a1e7c20d18d90f361068b8a87930f7c1f186fe8787082c0bb435589ee149c1b184f086870d0c1aa8074806300c407843bf87ea13ac0cb838c83f30f6c1ef87dc82bf07e40af43bb87c20f7c41d404987da01221dbc263184d0e562b2834b06e30fbc21d40f7841e015c1fb80f683bb077461541e389ee078a1b3c5250ab210aa1a6c50f120d0cee20a80748673035c20580e2866b035c002433384c62502195c09d12e10a7e2fa823c8327083c0c940998262329a013c3f5004e06e40548941087610d401982fb01320a7a192c55d0481023e0e7808e84571444379822b06990c761f1826d031e132426589ef18c905660ac89208637083468f4315827e069a096c12d02f705ec67281af0aa10c3e5fd8190861b0e94545430b881a0e6a13ac3e51389076e13a81da86130ad457d4305894a047217fc4ef15d90be62b3842a83bb0fe40ee415b87be0fec0ad42f3856a2b42177c59718a2097a174c3e7128d0b7661d8583047506260c48662853f03d44ce80f0831f12940c7429d894a10f4316429b89fe3092149ca33185228e213dc3ed127908d613482f283e306bc0f840d584560bb2047c0d5015a023a116c22d196608d2139c4f71121085610a8ba284ab0ea41d2874884a31b4c36a83a50da10936126884f09521d7a126c4a7094a1d52123c49f09461d7a031c53d00c508fe287824f03da0ab211ec6210bd204645e3823d085908e6203892a842f0ea437d4089833602245438496842b04bc6064201973608541ce41fb80721174336407980f2273a0fbc7c3074a1f1a0f8c4e309b613a427785be83db10544c24159894a05620f5c0ff19d107961ef8d0083bf08341dd41dd8ad225b2057c567015d01866198060839f143c24841bd893e2ab20ddc55f130d06de1ef8cea836714c41b8402787e2009a0d6c4a313b906a629382dc834f082c0ca419d87b60bba0ccc1c91791060e01a8bca821f043c2a181828083010429a82bb056e0acc52340418082066416082bd149906665ad82c3148901060208b5c832f02ac0528448831f0f8413683a5084505e620888a282ef33740ca4175809a02320b9c20d0ace0f4a0b6c20f12a905ae1078292827b058409e415f8ad20834121415b86ba27641e4809d0ae505661f18cf482af10f42528bad13f1020e27b8082808301045b641038a260e72080c103020219ba0a7c48b001d04ce0e688b48253149c2fb41238a1607ec63d8223090a07c40f681c90f6d048621e807682230d8449c838b006e0a3c127839c821b13fc65b40fb8be214ac30f85dd01f503f625381430c56175407dc1cf08a103760fe89b681b3159c00240d5815a0bb40844045808a1c0437a804504ce1bda022c0450de902de34d855281670b2c44340b181ee00bc07a40af84160f4a047c50f1a59021e1d28902810715944b5407784da3192032c20f01e9018e18182ff04a20b9202ec31b1815010629a82bf149d002e1b083f2800b08341204003800a000c533808d033e17ca004c0d1040100160048003011a01045388a5f00ba29bc52d8a070016298c002858312b230ec1aa895b08c2056c322404194b60c4c1888040800b297c0058a6314b6281c0608003011a002402e8a6f00ee00ec002800114da0b1c23085ff02ed002e005800300d6160452d8a070182299c005800300ee01ac06c8c1f0b1617440318a650b1e169c53540638b161744533800300ee06f40be8174801700240ec800b14c6296c5038a5f0c86299a005c1d900c6296c0018077140e002c5308a5f0182330460f405d94b60c2418b831514e6010653c805d14ed002e095800300d605945b484750b8629ba004ca5b140e171452d823f0016298c52d800300ee281c62380010046312c53081d90011002e52d8a070b8a296c11f8a6714b6306450340098256000c0358162800b281c012800300ee281c4c4803a80070014537800b00060ca400440038006298c06c800514de020c535897f14ca01040058a5b021a29dc1c9812900e901060328a73000a29bc5038a67096229d44c482c3008224fc04740838b22002e0328a730016299c0018a630336281c258808314da009415f895e8107002c0028a6f14ce000c531819b0962093c631808314ca0194539800514de299c06c8087015e0ab44bf807514d606c406e40af94ce12c40018a6303360014537832314e20ca453b899b0b92070411b808314ca03640578a6b0162150449140b194ce000c531819b0962002c0028a6f0b46179c0328a73065229dc1ff8a74815f299c0018a63033612c40028a6f064629c41948a771336053a041c06514e6002c0028a6f14ce000c531819b140e12c45ff8c6308c232040418a6d049e021c4ad8b6b01aa29c2043ca0714ce0abc0584083804a0afc041406597da0014537831d0016299c0018a63033612c406c808717fe019407d408794ce000c531819b0962281c005800514de11841638a6d004a02da032c00b14ce000c531819b0962)))) (q (q (ReplayFast.packedGroup 6 0x26fc01d41a5834a28a451282b1144d06960d282bf05722be20d2c30915fd064e51982b11469061615f82b5156105be2e085b1056216f205fc4ed04c102c60398c728153101411540778a4e0fac5d7405592322a9a00fc401118e0da40d2400b803e002c28c84168017002c3b7801f072a002c00f805500ee02a43c1842c81530f5c0c2407793be144c61340558016007c054839500aa0fc40588c8d196e17c4264861f01be1e543c480770f4502c602a8c8d196e2a2c2f884c90852187c4e2879500ee1e22054c00b003e0e5402a80938bf6175a00fc0b1003e024c00580a90ed20f7c3b640a9801602fc14180a905d21dac1ec876c8163007c294800b017e064c5e180b10a1605bc16b4193803e024c00580bf0a32064c5e1825083272f0c2908651180218ac29480b1087e195c0c98180803f09f41258093001614640f081bf0e46128c5458cb7003e13f4241849083c3092c13e800b0a3207841858a8b196e007c1d2848316ad0c2e00584ce83c3083c13e80930a32078213ec24b00161464128824b0126002c29086510bea127c23a878f0656274a049c00b017e0c2c049800b04960c8413e84a1001632dc27e847f09210c860058a8b09421d9a049c00b017e024c185cbc306d509f63c083a50f0907e639f878e8127002c02a851904961794329851d151613f400f84870921015624f84a10f0d00361b4850f0615002e0498055001a13fc28c839503c2122c0058537001e0c8423f827d03f232dc251873084fb13fc04384a3038a1cd4609872e8017024c02a800d00160e5427f87d30a3207842458537001e0c8413e8cb709461cb213ec3d90fa106fe28c81f6801b024c0068141893e128c399400d80aa0e5427f810d0282021c3f284ff037e00320a0c0bf00aa0e545e181410fa610741ec87db0ab20c843e8414180aa09f400580930a32122c1ca81e1001e1fdc29b847f0642071427f835f0282128c2398c130e790d7e39d8809100e128c1ec810c8643143c25a427d8126107c02a84ff017e2f0c1ca851d038a32dc32784bb09521eaa0fbc20f03c30fdc1af409380aa13fc0b5813f06f90156049856503ee02fc27f851907e22f0c26289c5086a003c1fc840119aa015428e864f16fe32140f04055978601520fbc32103ee024c125856509fe14743278b7f0ca218ac32983f1098a271421a83f9080232141bd827d10a2281440e437b90ba343c08e883e868f13d422b84c5001d07de0fb8321841e024c28c83f10346131404941f78126092c549805587e2159421a840100aa04320d2ccc91871024e04980bf178606943e9827d03ed06960fb84a10935024e05f8bc3034a14640498321068e043428183d707ce122c0d1800f0a6e143c258434789461caa190c4a104fa04341f087d2812733541908092834b02fc0d2820f0a3e193c27f85190916068c1eb83eb1206128423f8bc30f861f2c3e2844106ba33ba0d2c0bf1786024c0d2832184fa13fc043800d1091024e687810d001a024a125cbc3017d06fe24f824b131d069624f84a10f91049e0df88ff034a049a0f8c4e319ca07c42a842a589421caa13ec4a107c60432125c37b196d06f621f844e817f0ef405f82a5049606f4347868907521a1419080df0d220d1c646868907521a14190851909461284341827d0d0d0d1e1ed83e30d161a1c2008347086506f615280bf077a092c34483a90d0a0c8406f81bd0d21092e05f82a5077a0ed400586870942002c343836107ea24e4260838b013a1a1413c85d7075e0f74346824b0d150ed605f82a50d1e0eb61b083f51272144c1c542a5877a0eb415283b484fb0d4413e43b5817e1b42152c3bd017e0ed41fa82a509821d92152c3bd07ea02fc1da83b3054a24e404e8c2704c612bc3b74513813a098c25742a58f321de424f82a5114e2aac3cd40bf8cf6144c28d83bd075a0ecc3e983f109fe147432785df0ca2175405f451b877a0eb428986ea83c32abc08640bf875a279405f81e1138a1f6a289c3f509fe147432885d5127202744f243bd877a1b32267c4a30e3909f610783f704fa068a20bc48b02ba003a1dec51909fe146c32885d5040e279404e80bb0cf50eee05580a512310e661fa835f8916068a049c3bb10bd003627f851b0ca218ac60781811802127c2ea890319c6024c006424b918e10041cc416f87be133a0a0c903010e1ab2049c49f0a3e193c27f81c50952240a006c02d087e27940a08c150496024c00685770b8e0d7c1de81bf11fe06940b7433b882e0cea285c78f084a1c820c9c13f04c6064a24dc3e10219110e2218214863b0e9418e42f18ad20bc2180c3f1060107b628781ec836714bc0d9407b833601ea12ac5090221021e1ef8086838709543a541b7893e06da0c9c1930936070a12ac74704aa0ebc3ac45038c022a2a278c26b04d21f0a254c43f131e0ddc2bd40b18f1e0f7c3cc406581520fd4032406980d202c2190c4a9074a0ecc344422d863e0c8411642d583360b52268c4ff09fa1e82265c5610fe512ee40983df101512d61f384b1881a02da192c54d064912a634683ad0f19125e43383ad0d7112463cd83a50f210a9628982a5141111ee27a8b9c88ef1e241f1879486d70dac3c283e30f190dae1f083df0f010c661b5839c821f0c6408744758946127c39241a38346003a239c4a30e81114625184a10e89) (ReplayFast.packedGroup 6 0x93c081402989ee00a4293836302e60a1400580470df20b645df4047805205cc0058363050a11240cb80e1043500a61df844d08c20d840298029008e2efc14284f70df2028a023ccbb00a500a619f82e70986173c19b80d3059e0bd462a82e51316174c2d8859d048a0c5c01480470541034e033806100ae0534069405386c20a1422680a300a613dc00c819902c204f41728bb3097211f209ec0670ff22ff40a6813c83f328c458982b5162101ae035889483e3295412582b9057e2d7a0f6c4f30a4a155c5c841e9868201d20eec3f30605076e13b82870f3d040609581008327050c33c402b8056056e0558281071d05661d58b96825b0f8c14141018f6e131a073c26b04d21ffa015c3ef0055028e006800a80a705646ab40438822039a006c00d008614645e1820d0ace0bbc139400d80a6157402183f70a4a083429f8519048608140808227044a056c09680ad009e3164051800c825b1054096415b8aba2ee4479833b025b07b40f4410180a6038e2ae8004801b003407140538086014c02b83f706de097c47d89f081af13746504053841a010c28c83f701ae159c0ed8193089a121c0298101089a0ac40ad8c8a820302e40a68237042a253c09681010561076e0218519089a159c00285670162094c195415b8c32183c22682b10dbe1b741ed815b1a161b120d6c567032708341028242825b259c4a788b100461662049c09313d5035e1ca804280cb006465140538a320a246a640438a3211342b38043002a06ac0028225044e014c286854b0326123a029c56708ca04b467f40438ace14642268043002a06ac63c80af000a035c4da80650409010e00a813f0086014c65681db0ca1010e0d68567000a084400a813f089a08341f88cc707861314021804d03f20cbc36c81dd03b619440f841f998d622244ff41f193c61e2423b823483b718ac60741ad889a06ae0a68014834f09ac1b84127859e049a0c7c4a504da32dc26489c6827304e40f8417b802e0db20b8c56502f504f6225813c82bf159c5de415986ca076a087c1ab021d024e15a89da8093143c6594015802a0124034c22301b1012600880150aba146402481df000a089c112810908ca064c286848e8093057c00a80930022012466a84b709a2056425b806907d6042406c8b650a96103c1b48cc90741024e049815f804e06b435d41598fca210c65b409380221464024809319aa0f3c1028bc30c0207e45454093802a15742184049802a19741068325041a15744ff83570431009e0e286cc802b004400a80270092024c38284a10e2a0f842eb83330925024e1fa88511a2a12841524049804e00540298015004e08cc008885110ee219c250830c804f15a4024801102e2009c28c820a8093012400a81710e0a1c3421786310c260a9c10b8158809315a400a801110a212840af809307ba0124438415f802a004442884a110ce0f8c1de810d02be1e8a029c7cf0e1a0c7438a401582e2004428c85670b2e069c13d81df00a6063c1fa842b015e139c26e84e5197a1c0c033821118a22e0400a84ab098e02cc5c1848f03720e341668926831f0d240b8827b09f6063a1a2c3e306890d2600886e2868b12942fa420b8ad2082c15389b504be081410f82210782123c25c8345098d0a9e1f8835104be10dc0ef888918d509ee12f821103b905c61a4827b084a1b2a0acc3e304da05c40ac427b86920eec5c3872b002209ec5c382a70d890cce04e833284f72e1c3958b87195a1944315827b1a761afa1ddccad0ca20d240088b8719aa0eea1a4c01106921fba1dec8670d72125c6784349802213ec3a98cb7087200441a48cad0ca615a40088701023a012438743bb8d821b0c1f185f486931c0438383e306910b5e13486d885631b2c2128718854f0f841a442898a322e1c0e1425185620b5a10ac20d025105ee1a883e518f905e61078076802311fc245825107f605e4292855908560044107851102f606320bcc179042a0eec22f421584a20a240bcc179042a117a0bcc17907f609442ac84f5047e2ed42ac85110a4a350419c84ef013622ba0bcc3fb04a214440bc82a704b90eee27583bb071d0a261b0827907f90156144827900a90ed63a883af08a10e6642b8260827b072409e42ef840a15d2152cc970bad094628c8251041e0e64005825100220bba128c00b04a2083428c839884a311fc1da82510c020a9414e43b587d6002c293847a868f14640a742518a320d1c106800a84330d141284079843201e2184c56506110df622c8a9486e30ea4629434989f632b465b86510ea6342c25286c0854b128c15242d18f9a0b443f0433d867a0dc21a1c52518810236261808d0211063e36e86e1031e1b6a14ec29d15150cae2638349091d0a761958cb6850709b414e4193844a089c1a18c6a81d703ac141819286f72e245fe85508227035c07181130aa90dae209854886bf10146a9432b89fa13fc24842f3942a2b2415f82f2817f13bc05f41f9821a07e2190c46308aa11a2185c30b10ca099c135884e861709a4135883c8613149c1f642d790be099c42442b184d209ac41c429197660e72141c2bf05722c7a13ec3f507ee0a2a130c44708bd09460568240830b28340c28a11141d092e5258c5714a108ae5118aeb05722ba20f0c0370521010614580408383066c01d41bf844a119201dc0810382)) (q (ReplayFast.packedGroup 6 0x28ec16186a11665014e09982ac80a31a4c3fe88351056040c3be404b80362f0c01083610a4e1374148806717d60e6c2d280db11120414030403386ce00ac010836109ee142400b839d009613a4117821300cd006e51580e5041e065405580a5008e006c0c88033004225d4028855f00560fd40d1806480a310ac0398066806702bc2b38334805700cc01582f8808f336c0ca4033925212345e18021040e04dc019804706ce2e7c117855b05a22cc2023c20f07a615640198bc30042081c117855b157a2a8459a80c30cf500ce010800a8057008429281370a4e14bc4538b9f00ce02c426e83610ae224fc504402186c20084029802b178600cc09b892904e2011c29382e300ce15c429385250a2e2f9c1cd81f3073a0ca408a82c708320bc41044047805613dc02a89290a2e0d8404c403380aa018c1fa803309ee145c015836102620154689815080670f54028852f0a4e149401581d906c20a5415482ab176603cc0198c2707220ffc64c89350b4a174c2ba85cd01b6079c1888095080e16ac0c581a1066e31c4622403386c200ac2978d1300aa0a3c07985270a4a00cc1ff83ca80670d842968239067a06bc4f8402b978600cc494827106c2056c51580a50056014c28b84f70036011c0838134808f00ac02980210a2e34e2015c4f7008e145c0198361005604ec2cb4047806604dc28b83610a5a1494293852f07162e7c03381df0442087c0f48d288067014c0ec820f0066041c0be8237031a32f42d585a9066e011c0cd8c7117e100ce107818d00d6008454a847106c213dc0cc805318a2145c01981ee80d70154031c053091d01862b6833680ab108c1fa820f0346014e1b0892900a609e413f805509022f5c6a0405580a624a4010837c80a70fd4494804b00a6015c0d940538a2e0d8408882c91a81012e10783f512a90116009807a80430084494403384be0822010c0210392072c00d824f07a900861078032802701840e78019152e097400c80d50452073c22e820b0032018422e801100c20064244852509ea11646ac80551a2e212c13180130ab2122c28883390fd21efc04d88af09de250c1fc87d90746008432683311089006600985111416073c030822908fe014c00c806305c201ac0a48559098e116c03f804b008a059c1cf407f8ab208a423f80530032131c06a808c80d711146a440638ab208a423f80530032004c22f806309d6250c2a684c680c7117c276822908fe07d4029c16517ca098200cc01909862c8a00cc48b00c2004c2888019044611fc0f984c302f6156424585110912153c104844300260f541fc80610916006419784f51a46117c48e8053027e0d6c068809d03ae047c2ed85dd0c26018c29583b51a2d018e08f83830fa61d3432640198292022c2ac85110a4a13d427784ed0396117c261843102261c0c05f818301e1004e0a4847f039e156424585110a4a13d411f82ad0032004c22288b508be052c1078063027210ea031c55908fe122c0e782ad0032004c11f844508be052c1078525175e05242638ce5009a0f42030c149009e08a406a83f30292073c2ac852509ea058c5e9845903b606a403140458a4a13d46ac879f003604ac0fa402793d2302200bc9b303fe19ec5e6801701d20184035809f0912123410d80270db201141e4807f070d01ae4d981ff00c219ec10d87d280c308640928481012d005e246806101d212244d981ff0cf61b641d8841b179a049414580450dfa0cc45b084c300d6121400b8b6702d21c244558afd08ce2d72030c0e900c20f7c4d981ff0cf6027c1b986d907622f3436781c5091201141c3406187be26cc0ff867b06e61b641d882e70662099c5cb86110bfa0b1403089b30db2099c17381ff0cf60ec420d8bcd0d52130c035848516ce05a4372846715f903a6242848d01d1005e2848bcd09e6005c099831881d3158c18d8b8f179a005c26e80e88437083427983f105e2244c35042198a1224a41648a08842f2354149421588f231da0a4c1cf01aa052203fc3b107561f4a039c52700fd01c6038807280870fa4021421384ae0c8c2b5846e8423008c62341bd893e06f2105c20f078101ce039822c840b008c16e804680570d8401541f78912105a0dfc44508bd065e69587188327064c33e4173992a33720b7c22901aa0fca0b5c55d171e0dac1fb820d01ae036468381be82cf0cb42a6825282c713d45c6411f823e1b820b0c13f02d505261148074821f0f5c2948353051902f6113840a80f302f403c40a1891207da03fcc1d17b101be03f87628083010436c406189120a2a02ec05d00c2286415b8a1a80c30ae415d8ad480bb2b4450b82c315a5005e00c86d900de005c0338c510812052403240178b5614c429384e509ba14942968013002e00641678bb304b6174c0b7805d098601842e7847d0142119c12084ca80df149c292852d02ce25ec0b184610142019c19b8ccd00de06d4381898b0b9e131c1a58419021e17320a4c5310a5e12240d14147841a13d4292855d171904f608a897e824b0fd412a4103838a084c2f5409786c214244948279012d03861ef809f074e08f42ea860f03a6134c68140d38456108416182b7143d01ee244814e80a705240a3801a808f066c61b4039824a01ec24c4029814614540144033807200cc0ca402994560fd44538389005211340558487051e) (q (ReplayFast.packedGroup 6 0x1c3038c81000200fa017c00300620fe429c84f309ee047c0b889c50d5d002e00182c9090e14cc263803106520abc27a853b09e613dc10e89ab036a0b6c0c68075117e00141c0896509be2572003c00306fe0abc27a8007029a05f400080230016000c15789ad05a626a2011c003055e008a000c001004a26944eb897313aa2414183819b018a31244a24023934a0b544b9400b85aa25e4169897c800f000c1bf82af09e6005401f858312b2002c019802305a6001c4be890d019a07ac0e081d90cd626e2011c003055e00fc2c585d10b0630ec4ac890912c225e40628671040a164c0aa81c1125a07644c989c3046e25d2005c003055e0dfc00a803f0b0630ec4d289d712e625744ea8905060e066c16a8155018a19240c4803a800f000c157837f007e16343048583187613d4279803305a625f44b2890d03360b540aa8205018a00ec0be81170701000e0118003000e1b6400582bb058601241a589e68047001c36c800b058213d427b8003005e0d2c14589050062251407f8023098627840cf80c501020ca426b8401040227541898c19016a08444b981d9042a2572017c533005d000e00386d90016135c29984d9073a000c017c4c700be1272001c4d7000e13dc27984d90db2002c1ce80c909ea0c841608003051602cc472808b185e070c01780388007001c36c800b09ae13dc26c8031073a0c7c06482c1006e239446f82fb172a07ec12c84610006138201bc0070db2002c16084f709e6032427a8321185e010a005c885112e00dc00384c3116e067c018831f09ae002c20d84010696222c1008085018603fc45483130ec5002e00380c911021b6400588a109ea13cc27b811f0642004418580630087070c0178057007313d429d8176805f14ec0178c9e8017001c27a84d709ee1364064839d0016220201bc0070db214cc26388ad056e0af4452805f1141001e45884f509ee032c00389b113b60a2c14c824f05ce232c0f08cfd122223b401b8966800f26c406586d9057e27ec01883290a7213d429d80450696010c003895b05ee319c23084791196260401c817312cd001e06586d9057e27ec0228911098628041a7808109ea13cc4f9848f062600c4194846108f2260424a8007133204f44e440438986010a022c6d9057e00c4065832907f2135c4a784c3140224440cf80c101fe011420d8401040227cc189806e808b13d427984f70616047c022825080931b6427a84f705160122021c4d7008605bc26a404981260b0415d89d0806f061c03c4033935a225c08589a88063135c26c839a805b255c040803d018a23d2011c89705822692001c8d90072000a00ac015114200b44474015804a008c4ae400b806e1992002c00b000900461d480328017002c006c229041e0032005c00b023e007c3288013028217d2006c149039e0354030400b81520016005800500ce0052002c015028e00540fb80150026012400a8011078a00342ae8339000a029c0184005801a157400a8011078a0ce429281e3029604ac02780f100b2254c03680050916005423f80150022117405c800d17ba0b8c1568c6b0a9a012c02682f3034a07c4075805b033602440c2404f802a157429281e3013a11fc245804d802204fc02586e1075e27d2025c11f08a20a72024c519035900562ae80bd002a06ac006808f041a2ee40278248808b188c29040158a1e01140718049002a01a4112807117f633fc0564049801a03dc5668970808b097c022806d021231aa022c1750159010e2ae855102be02b2006c40d0a1e010c4e6855d0aa632cc1f5800d064e234a006c3eb001a012c056804d0ade02743b784ff038a147432885d5062a0752021c27500962734006804319aa0da46a58aa309a2012455d832701b21b8416f854b010e07341aa878f023e0432021c9cd00960da402183eb041a1574022847501ae0a6c1dc809d009e03e2022c9cd001a012c1b48d4b05b2010c1f5820d04ea157429281e301ae047c1dc804f079a05ac65b81e11426134200cc07b00ce011422e81f700ca0064005406580f615640508489091601ac0bc81f70dc21f343df87d9033a1f82022c06503ee0112032c48900ce080c03e848b0912083c0d180ef00c9019e033807a80e706c466684be80cf14942b3806706ce023c2458ba7000a33fc6288bfb073101ae1b3806a80c7050c031406b80d601cc13c81be80e7143c1b0847f0916073c156839c80d70d84287852509ea04c41e2806b02a60e3a035c0350a4a33b2033c225097a224a019c3af0fa5007e033839500ee00cc0358cad00e6019c290801f00522abc36c83a9107e0b5c249403380d6019c0fb8521195a1ef41d4886713be309c1ea8395006501de243807380d6147427e8cad00ce07dc43e84c50a3a13f42908cad10660ea4212886900421d82035c0670a3a13e406388b901be0d7a033c0670dc2148428e84fd074a0ebc36c84870e11019e29086e107662f0c33d40658176033c33d4063894e03ea029c1cf0a4a0bb40298af480c3082c026830e808f0abc0ae80610116155c64180dd041e01f4261843b008e2eec4ba84b280c30d644238cae80ab005c0dd405191da220406288d0802707dc009404b841a157403b4033849e19da00dc01b07ea083c07a820f00560fd45e1804b013a00cc1b3802109ee0be4041820700160144117855b166a) (ReplayFast.packedGroup 6 0x10c372800100121b8a000c01b000a19ec04f801d000214a40088003181218c4309801709a60e12000c0050cf6000437480150022027c2568501087a000c0058b970c22183430f862f16fe114c235846d028a00341c380070a8d001600a800f0022000c09686cf0926001408f834b002500560088003003200543158180802b12b428281c5087a18d4339846b052a06f400a835b12760e5a00bc003070a005c1c3401d8022002a00dc0050db9005e294837906ee009c0e9400f802e003a00cc0010dd1005e0fe801e802b142400f4013803e0dcc180811e8023123400f400f9396007a003c1c70235001600d8005029a0044002800f00362f0c0008007123e081c01c822f007a2b6a003c03d0b5100160028011000d00162458011005600f4008803100090046007850917860152007c00f0912003c003848b001f0fd437188a704c624e404e8021185e1aea006c2970db1002e1d586d88013000403d4007801e000600680010016001c2448cd502de003400384890016335424680430ab2002411f895b05d50026003800d091200040a6848d0db2141c004815d0ab2034c1ba852303fa064c08c805c801b0034000400b800205743708009001608a4003848d0db2141c24480430ab200440a686dd01ba19ec1d886e3053e0f841ec86df0d761b6c0a1816f004a08fc0694011800e123436c848900861564292801d02da0d9c1eb87c30faa055c3eb400b800e057400486e10ab2141c07080dd0cf5001e021815d007e00040088013000a10f40038373023e010400080110015001e00a80010022004c0028043002e129c003802c802f00440008013007a010c01f8001002605740028015087a330c003811e802b00040088013007600a400080110026010c01f815d000a10f401e8cc307c21b82008c36700221564292801d00320014021803f025a00a2004c009006e01a40004009802e00bc1b385250ab2007424686d90012039c10780230dbe1eac1ae816d07ae010c0ae8001002a07940ac80dd0d390056308861f0f6604843d44009805e0d9c3d58559091a1224292816d04fa007436c850702ba204c00a83a304ce0cc45b0804700121a7a017c15d091212340008123005e1ec437084cd083e25bc31985dd0c62184c36c81d109a607943d5803187ea109a017c0430f65005601884891005002607087b08003007c2838055003e01242ac8001001226da000c01f091a141c02180010db2012424485250ab202dc01780350096057417f839d0a4a1b640a6837b014e00541ad8393042e00cc022404b8092007c2838361037206ea017c02f025d012600b801e808b1b0c36281b70d8d010e242801e808300f46614005800a1fb201fc0050fe100f60028380807700141264039800a156a01bc0050f6900c60028804805b00143ad4029800a1f3200fc0050dcd0046002870a801700140098246800f04dc2474005800e1b8c002851900d6053a002c005068d001e1d680a3003e194430780310db2001c36f81a70052194c18287c2800f00c436c802909e2001c014820f005a00dc3e980310db200441f58527089a0a2c36c800b16c20cc437e403780621b6400f86510c562812018c4c5000a047c014849f191a1c340c787048053001c4b880070146007c328809d02c22fe2003c49f0062109400380a3003e193c01b8c010c5617d408f87390e5a13ec0c08c0f068a12a4131826504de1cac0e38127078d001e21280370c56001c1db8180800f00c401480a3003e193c5bf8653006e127c01c80070dbd00e61b18c010bea1ce408787348063028c1148005003e194c01b862b006202a4370849f0302226413186df004b0fd4012836305d20dac07681dc8063028c00f8653006e00ec2268cd500720474018403b81fa1caa01cc4250dc208c439540378ca2007c0514035855e0d9c0f68047008100ce0198035006e05fc57182bb15c900de58782bb03f100d601982c1056a07e40bf8ae8806700d4019817f14620acc5174035943a05fc5164033943e0acc511403184ea1b7a000c00100a500be0008132805b0004184402580020d0a011c001025100760008b90802b0004446400b80021a82003c8990dc1000e13586d88003032c001803107f213d429d853309e613dc00084870596131c2558007043a26ac447818d0702001401640078002136c29d8533000e09040fa8402800f000c1658533098e121c0b380308003000c1658003055e00c429984c706fe121c16482a30002276c4d889fb004a001c4b3823b0216162c4f985d10b26059c5d48999069a01ca003c9b10006121c15784f50a660534080817d05aa2602000c003059213d429d8001000e007400a8cdd00660532003c0010192000c164848706fe14cc27a853b000e160c4ac800b029a04040be8023005e00cc01a8cdc8067015c664402f80a2237c475808911b1002e0008003054614cc26384ab090e00c41fc84f50a7613cc005816717520d34039818d070200b633a8196801700040648003059200c429c88d711ea0314338891b15e20394181400780060abc01e80c5047623f2000c533098e12ac00182c9090e0dfc0188329055e14e427a853b09e613dc17e802f000208744d581b5001600540c68607097e3204002838100590006001837f055e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21988 : (runProg 6 (evenMask 217) (s21988,get4 s21988 0) p21988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4133 u20 20) u29 29) u84 84) u93 93)
  have u67 := (R (R (R (R Z4134 u20 20) u29 29) u84 84) u93 93)
  have u5 := (R (R (R (R Z4135 u20 20) u29 29) u84 84) u93 93)
  have u69 := (R (R (R (R Z4136 u20 20) u29 29) u84 84) u93 93)
  have u26 := (R (R (R (R (R Z5074 u20 20) u29 29) u84 84) u90 90) u93 93)
  have u53 := (R (R (R (R (R Z5111 u20 20) u29 29) u84 84) u93 93) u117 117)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21988 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5600,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6698 u108 108),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u107 Z2428 107),Z3675⟩,⟨⟨(R u7 Z340 7),(R Z5958 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1753,(R Z6992 u28 28),Z1753,Z1753⟩,(R u116 Z2694 116),(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z6196 u28 28) u75 75),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1975 u118 118),(R Z7627 u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3029 57),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z6434 u108 108),Z1079,Z1079⟩,(R Z2157 u58 58),Z3341,Z5454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1585,(R Z6801 u68 68),Z1585,Z1585⟩,Z2459,Z3759⟩,⟨⟨(R Z462 u14 14),(R Z5998 u68 68),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z7248 u28 28) u75 75),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u62 (R u53 Z2780 53) 62),Z4837⟩,⟨⟨Z783,Z6248,Z783,Z783⟩,⟨(R u71 Z2013 71),(R Z7707 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5212⟩,⟨⟨(R u7 Z1141 7),(R (R Z6496 u28 28) u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 (R Z2241 u75 75) 107),Z3388,Z5494⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z5725,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6847 u28 28) u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u57 (R u53 Z2518 53) 57),Z3821⟩,⟨⟨Z551,(R Z6044 u80 80),Z551,Z551⟩,⟨Z1833,(R (R Z7450 u28 28) u80 80),Z1833,Z1833⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),(R (R Z6312 u28 28) u80 80),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2061,(R (R Z7750 u28 28) u108 108),Z2061,Z2061⟩,Z3211,Z5242⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z6576,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2308,Z3505,(R (R Z5531 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5772,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1706,Z6887,Z1706,Z1706⟩,Z2613,Z3873⟩,⟨⟨(R u78 Z632 78),(R Z6128 u88 88),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7535 u108 108),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2956 121),(R (R (R (R Z5108 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z958,Z6378,Z958,Z958⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7808 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3302 126),Z5306⟩,⟨⟨(R Z1364 u28 28),Z6626,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2362 62),Z3609,(R (R Z5564 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5610,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z6738 u28 28) u68 68),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2435,Z3696⟩,⟨⟨(R u7 Z344 7),(R Z5968 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1758,(R (R Z7072 u28 28) u80 80),Z1758,Z1758⟩,(R u120 (R u116 Z2703 116) 120),Z4803⟩,⟨⟨(R u7 Z720 7),(R Z6210 u75 75),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1984 7),(R (R Z7648 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z1089,(R Z6452 u88 88),Z1089,Z1089⟩,Z2171,Z3355,Z5463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5687,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1597,(R Z6813 u68 68),Z1597,Z1597⟩,Z2472,Z3775⟩,⟨⟨(R u78 Z479 78),(R Z6006 u68 68),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u107 Z1805 107),(R (R Z7256 u28 28) u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z2792 62),Z4860⟩,⟨⟨(R u1 Z823 1),Z6264,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),(R (R Z7727 u88 88) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3191 62),(R (R Z5223 u29 29) u93 93)⟩,⟨⟨(R u7 Z1148 7),(R Z6510 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2256,Z3425,(R (R Z5510 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5732,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u1 Z1666 1),(R (R Z6859 u68 68) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨Z559,Z6076,Z559,Z559⟩,⟨(R u116 Z1847 116),(R Z7461 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2939 57),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z909,(R Z6324 u80 80),Z909,Z909⟩,⟨(R u120 Z2068 120),(R (R Z7759 u28 28) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3234 u61 61) u64 64),Z5251⟩,⟨⟨(R u121 Z1276 121),(R Z6586 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2318 u61 61),Z3545,(R (R Z5536 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1724,(R Z6891 u28 28),Z1724,Z1724⟩,Z2633,Z3877⟩,⟨⟨(R u78 Z686 78),Z6148,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1925,(R Z7548 u108 108),Z1925,Z1925⟩,(R u121 Z2960 121),(R (R (R (R Z5114 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6392,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3306 126),(R (R Z5421 u29 29) u93 93)⟩,⟨⟨Z1374,Z6636,Z1374,Z1374⟩,(R u126 Z2382 126),Z3615,(R (R Z5570 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5630,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1553,(R (R Z6759 u68 68) u75 75),Z1553,Z1553⟩,Z2441,Z3712⟩,⟨⟨(R u1 Z389 1),(R Z5976 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1762,Z7158,Z1762,Z1762⟩,(R u53 Z2722 53),Z4812⟩,⟨⟨(R u71 Z745 71),(R (R Z6218 u75 75) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),(R Z7663 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3057 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z6468,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,Z2187,Z3373,Z5468⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5700,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1602 u93 93),(R (R Z6825 u68 68) u108 108),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2501 u108 108),Z3782⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z6014 u68 68) u108 108),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1819,(R Z7273 u75 75),Z1819,Z1819⟩,(R u53 Z2839 53),Z4877⟩,⟨⟨(R u65 Z847 65),Z6276,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,(R Z7735 u28 28),Z2041,Z2041⟩,(R u126 Z3199 126),(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6518 u88 88) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2260,Z3443,(R (R Z5515 u29 29) u93 93)⟩⟩,⟨⟨⟨Z289,Z5742,Z289,Z289⟩,⟨(R u65 Z1692 65),(R Z6866 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2582 u52 52) u58 58),Z3859⟩,⟨⟨(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108),(R Z6102 u75 75),(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108)⟩,⟨(R u53 Z1879 53),(R Z7469 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2946 57),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6336 u80 80) u108 108),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 Z2073 120),(R (R Z7765 u28 28) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3259,Z5261⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6602,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2342,Z3550,(R (R Z5543 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5827,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1740,Z6895,Z1740,Z1740⟩,(R u116 Z2643 116),Z3881⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z6172 u75 75),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1949,(R Z7591 u28 28),Z1949,Z1949⟩,(R u121 Z2964 121),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1050,Z6416,Z1050,Z1050⟩,⟨(R u121 Z2128 121),(R Z7827 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3320,(R (R Z5426 u29 29) u93 93)⟩,⟨⟨(R Z1390 u75 75),Z6656,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u126 (R u78 Z2390 78) 126),Z3642,(R (R Z5579 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1577 u29 29),(R (R Z6788 u68 68) u80 80),(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2451,Z3735⟩,⟨⟨(R u65 Z431 65),(R (R Z5988 u68 68) u88 88),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R (R Z7192 u28 28) u75 75) u80 80),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨Z777,(R Z6236 u80 80),Z777,Z777⟩,⟨(R u7 Z1997 7),(R (R Z7694 u28 28) u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z6478 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u107 (R Z2237 u75 75) 107) u108 108),Z3382,Z5488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1614,(R (R (R Z6835 u68 68) u88 88) u108 108),Z1614,Z1614⟩,(R (R Z2505 u80 80) u108 108),Z3801⟩,⟨⟨Z546,(R Z6028 u68 68),Z546,Z546⟩,⟨Z1825,(R Z7361 u28 28),Z1825,Z1825⟩,(R u120 Z2857 120),Z4893⟩,⟨⟨(R u65 Z854 65),(R Z6296 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u56 56),(R Z7740 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3205 126),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨(R Z1177 u88 88),(R Z6550 u28 28),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2297,Z3472,(R (R Z5522 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5763,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u65 Z1700 65),(R (R Z6880 u68 68) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2589 116),Z3863⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z6118,(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨Z1902,(R (R Z7518 u88 88) u108 108),Z1902,Z1902⟩,(R u121 Z2952 121),(R (R (R (R Z5103 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6360 u88 88),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z2078,(R Z7791 u108 108),Z2078,Z2078⟩,(R u126 (R u120 Z3292 120) 126),Z5270⟩,⟨⟨Z1341,Z6612,Z1341,Z1341⟩,(R u62 Z2351 62),Z3568,(R (R Z5549 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5845,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1746,Z6900,Z1746,Z1746⟩,(R u116 Z2649 116),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z6184 u75 75),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1957,Z7605,Z1957,Z1957⟩,Z3018,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6426,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2143,(R Z7845 u108 108),Z2143,Z2143⟩,Z3324,Z5447⟩,⟨⟨Z1426,Z6672,Z1426,Z1426⟩,Z2401,Z3649,Z5591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5602,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6700 u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2432 107),Z3677⟩,⟨⟨(R u7 Z341 7),(R Z5960 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1755,Z7003,Z1755,Z1755⟩,(R u116 Z2695 116),Z4769⟩,⟨⟨(R u7 Z714 7),(R Z6200 u75 75),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1976 u118 118),(R Z7629 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3031 57),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1080,(R Z6436 u108 108),Z1080,Z1080⟩,(R Z2159 u58 58),Z3351,Z5456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1586,(R (R Z6802 u68 68) u108 108),Z1586,Z1586⟩,Z2461,Z3760⟩,⟨⟨(R u78 Z467 78),(R Z6000 u68 68),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u107 Z1793 107),(R (R Z7251 u28 28) u75 75),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u62 (R u53 Z2781 53) 62),Z4843⟩,⟨⟨Z811,(R Z6252 u88 88),Z811,Z811⟩,⟨(R u71 Z2016 71),(R (R Z7708 u88 88) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3120 u108 108),Z5215⟩,⟨⟨(R u7 Z1143 7),(R Z6500 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2253,Z3390,Z5498⟩⟩,⟨⟨⟨Z247,Z5726,Z247,Z247⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6852 u68 68) u108 108),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨Z553,Z6052,Z553,Z553⟩,⟨Z1836,(R Z7456 u80 80),Z1836,Z1836⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),(R Z6316 u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 Z2062 120),(R Z7751 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3231,Z5245⟩,⟨⟨Z1235,Z6578,Z1235,Z1235⟩,Z2310,Z3519,(R (R Z5532 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5773,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,Z2626,Z3874⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6136,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7539,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2957 121),(R (R (R (R Z5109 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6380,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2115 121),Z7809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3303 126),(R (R Z5418 u29 29) u93 93)⟩,⟨⟨Z1368,Z6628,Z1368,Z1368⟩,(R u62 Z2365 62),Z3610,(R (R Z5565 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5611,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u126 Z1541 126),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u107 Z2438 107),Z3703⟩,⟨⟨(R u71 Z364 71),(R (R Z5970 u68 68) u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1759,(R Z7077 u80 80),Z1759,Z1759⟩,(R u120 (R u116 Z2704 116) 120),Z4805⟩,⟨⟨(R u7 Z722 7),(R Z6212 u75 75),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1986 7),(R Z7651 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6456 u28 28),Z1108,Z1108⟩,(R Z2183 u108 108),Z3357,Z5465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1598,(R (R Z6818 u68 68) u88 88),Z1598,Z1598⟩,(R Z2475 u64 64),Z3776⟩,⟨⟨(R u78 Z484 78),(R Z6008 u68 68),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u107 Z1808 107),(R Z7262 u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2825,Z4862⟩,⟨⟨(R u65 Z840 65),Z6268,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),(R (R Z7729 u88 88) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R u7 Z1149 7),(R Z6512 u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2257,Z3427,(R (R Z5511 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z5736,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u1 Z1668 1),(R Z6860 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2548 121),Z3840⟩,⟨⟨Z561,(R Z6086 u108 108),Z561,Z561⟩,⟨(R u116 Z1850 116),(R Z7463 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2940 57),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6328 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 Z2070 120),(R Z7760 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3255,Z5256⟩,⟨⟨(R u121 Z1277 121),(R Z6588 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2332,Z3546,(R (R Z5537 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5788,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1726,Z6892,Z1726,Z1726⟩,(R Z2634 u52 52),Z3878⟩,⟨⟨(R u78 Z687 78),Z6150,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1931,(R Z7557 u108 108),Z1931,Z1931⟩,(R u121 Z2961 121),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),Z6400,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7820,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3317,(R (R Z5423 u29 29) u93 93)⟩,⟨⟨Z1376,(R Z6638 u108 108),Z1376,Z1376⟩,(R u126 (R u78 Z2384 78) 126),Z3616,(R (R Z5571 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1560,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1560,Z1560⟩,Z2443,Z3713⟩,⟨⟨(R u1 Z396 1),(R Z5980 u68 68),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1764,Z7164,Z1764,Z1764⟩,(R u53 Z2729 53),(R (R Z4814 u29 29) u93 93)⟩,⟨⟨(R u71 Z746 71),(R (R Z6220 u75 75) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),(R Z7669 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R Z1127 u118 118),Z6470,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u107 Z2226 107),Z3375,Z5471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5701,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1603 u93 93),(R (R Z6831 u68 68) u88 88),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R Z2502 u80 80) u108 108),Z3783⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z6016 u68 68) u108 108),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1820,(R Z7353 u28 28),Z1820,Z1820⟩,Z2842,Z4883⟩,⟨⟨(R u65 Z849 65),(R Z6280 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2052,(R Z7736 u28 28),Z2052,Z2052⟩,(R u126 Z3200 126),(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R u71 Z1172 71),(R (R Z6520 u88 88) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2261,Z3445,(R (R Z5516 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5746,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u65 Z1694 65),(R (R Z6874 u68 68) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2584 u52 52) u58 58),Z3860⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),(R Z6104 u75 75),(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨(R u53 Z1885 53),(R (R Z7470 u80 80) u108 108),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2947 57),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6340 u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2074,(R Z7767 u28 28),Z2074,Z2074⟩,Z3260,Z5262⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6604,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2344,Z3551,(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1741,Z6896,Z1741,Z1741⟩,(R u116 Z2645 116),Z3882⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z6176 u75 75) u80 80),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1950,(R (R Z7593 u28 28) u108 108),Z1950,Z1950⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6418,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2136,Z7834,Z2136,Z2136⟩,Z3321,(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R Z1391 u75 75),(R Z6658 u108 108),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u126 Z2391 126),Z3644,(R (R Z5580 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5661,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1578,(R (R (R Z6789 u68 68) u80 80) u108 108),Z1578,Z1578⟩,Z2454,Z3737⟩,⟨⟨(R Z436 u75 75),(R (R Z5990 u28 28) u68 68),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1788 u3 3),(R (R Z7211 u75 75) u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R u53 Z2744 53) u61 61),Z4830⟩,⟨⟨(R Z779 u14 14),Z6238,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u71 Z2007 71),(R (R Z7696 u28 28) u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6480 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R u107 (R Z2238 u75 75) 107) u108 108),Z3384,Z5489⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5711,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6839 u28 28) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2506 u80 80) u108 108),Z3803⟩,⟨⟨Z547,Z6030,Z547,Z547⟩,⟨Z1827,Z7367,Z1827,Z1827⟩,(R u120 Z2859 120),(R (R (R (R Z5059 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z6300 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2056 u56 56),(R Z7741 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 Z3206 126),Z5237⟩,⟨⟨(R Z1203 u20 20),(R (R Z6554 u28 28) u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2299,Z3498,(R (R Z5525 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5766,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1701 65),(R Z6884 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2590 116),Z3864⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z6120,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1908,(R Z7522 u28 28),Z1908,Z1908⟩,(R u121 Z2953 121),(R (R (R (R Z5104 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6368,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z2083,Z7798,Z2083,Z2083⟩,(R u126 Z3293 126),Z5275⟩,⟨⟨Z1352,(R Z6614 u108 108),Z1352,Z1352⟩,(R u62 Z2354 62),Z3569,(R (R Z5550 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5852,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1749,(R Z6955 u108 108),Z1749,Z1749⟩,Z2658,(R (R (R (R Z4754 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z705,(R Z6188 u75 75),Z705,Z705⟩,⟨Z1963,Z7607,Z1963,Z1963⟩,(R u57 Z3019 57),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6428,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2147,(R Z7850 u108 108),Z2147,Z2147⟩,Z3325,Z5448⟩,⟨⟨Z1427,(R Z6674 u108 108),Z1427,Z1427⟩,Z2404,Z3651,Z5593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5606,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6708,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u107 Z2433 107),Z3689⟩,⟨⟨(R u7 Z342 7),(R (R Z5962 u68 68) u75 75),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1756,(R Z7033 u108 108),Z1756,Z1756⟩,(R u120 (R u116 Z2697 116) 120),Z4801⟩,⟨⟨(R u7 Z716 7),(R Z6202 u75 75),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1977,(R (R Z7639 u88 88) u108 108),Z1977,Z1977⟩,(R u57 Z3033 57),(R (R Z5147 u20 20) u84 84)⟩,⟨⟨Z1082,Z6440,Z1082,Z1082⟩,(R Z2160 u58 58),Z3352,Z5457⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5685,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1588,(R Z6810 u68 68),Z1588,Z1588⟩,Z2463,Z3762⟩,⟨⟨(R u78 Z473 78),(R Z6002 u68 68),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u107 Z1799 107),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 Z2789 62),Z4847⟩,⟨⟨(R u1 Z814 1),(R Z6256 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),(R Z7713 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3151 121) 126),Z5216⟩,⟨⟨(R u7 Z1145 7),(R Z6502 u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3412,Z5502⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z5730,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1659,(R Z6856 u68 68),Z1659,Z1659⟩,(R u121 Z2541 121),Z3824⟩,⟨⟨Z555,Z6056,Z555,Z555⟩,⟨(R Z1839 u52 52),(R (R Z7457 u80 80) u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u120 (R u116 Z2921 116) 120),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u26 Z884 26),(R Z6318 u80 80),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u120 Z2064 120),(R Z7753 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R Z3232 u61 61) u64 64),Z5247⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6580,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2313,Z3521,(R (R Z5534 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5777,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1720,Z6889,Z1720,Z1720⟩,Z2631,Z3875⟩,⟨⟨(R u78 Z683 78),Z6138,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7542 u108 108),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2958 121),(R (R (R (R Z5110 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6382,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),(R Z7812 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3304 120) 126),(R (R Z5419 u29 29) u93 93)⟩,⟨⟨Z1369,Z6632,Z1369,Z1369⟩,(R u126 Z2377 126),Z3611,(R (R Z5566 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5615,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z6756 u68 68) u75 75),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u107 Z2439 107),Z3707⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z5972 u68 68) u80 80),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1760,(R Z7079 u80 80),Z1760,Z1760⟩,(R u120 (R u116 Z2709 116) 120),Z4806⟩,⟨⟨(R u7 Z723 7),(R Z6214 u75 75),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1987 7),(R Z7656 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3055 121),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z6460,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R Z2185 u108 108),Z3359,Z5466⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1600 u93 93),(R Z6821 u68 68),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2477 u64 64),Z3778⟩,⟨⟨(R Z490 u90 90),(R Z6010 u68 68),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1814 u67 67),(R Z7265 u75 75),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2836 53),Z4866⟩,⟨⟨(R u65 Z843 65),Z6270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),(R Z7733 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3195 126),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R u71 Z1167 71),(R Z6514 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2258,Z3428,(R (R Z5513 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5737,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u1 Z1672 1),(R Z6864 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2560,Z3854⟩,⟨⟨Z564,Z6092,Z564,Z564⟩,⟨(R u116 Z1856 116),(R (R Z7464 u80 80) u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2941 57),(R (R (R (R Z5088 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6332 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2071,(R Z7762 u28 28),Z2071,Z2071⟩,Z3257,Z5258⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z6592,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2334,Z3547,(R (R Z5540 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5821,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1729,Z6893,Z1729,Z1729⟩,(R Z2635 u52 52),Z3879⟩,⟨⟨(R u78 Z695 78),(R Z6154 u108 108),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1937,(R Z7563 u108 108),Z1937,Z1937⟩,(R u121 Z2962 121),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z1023,Z6404,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7823 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3318,(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R Z1388 u75 75),Z6644,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u126 Z2386 126),Z3619,(R (R Z5575 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1562,(R (R Z6785 u68 68) u80 80),Z1562,Z1562⟩,(R u107 Z2444 107),Z3715⟩,⟨⟨(R u1 Z398 1),(R Z5984 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1765,(R Z7179 u75 75),Z1765,Z1765⟩,(R u53 Z2735 53),(R (R Z4816 u29 29) u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z6224 u75 75),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1995 7),(R (R Z7688 u28 28) u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121),(R (R Z5177 u20 20) u84 84)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),Z6472,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u107 Z2232 107),Z3376,Z5472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1605 u93 93),(R (R Z6832 u68 68) u88 88),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2503 u80 80) u108 108),Z3786⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z6020 u68 68),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1822,(R (R Z7358 u28 28) u108 108),Z1822,Z1822⟩,(R Z2850 u56 56),Z4884⟩,⟨⟨(R u65 Z851 65),Z6284,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2053 u56 56),(R (R Z7737 u28 28) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3202 126),(R (R Z5230 u29 29) u93 93)⟩,⟨⟨(R u71 Z1174 71),(R Z6524 u88 88),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2262,Z3469,(R (R Z5519 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5752,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u65 Z1695 65),(R Z6875 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2585 u58 58),Z3861⟩,⟨⟨Z599,(R Z6112 u80 80),Z599,Z599⟩,⟨(R u53 Z1888 53),(R (R Z7479 u80 80) u108 108),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6348 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 Z2075 120),(R Z7787 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3261,Z5266⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6606,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2346,Z3564,(R (R Z5545 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5841,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1743,(R Z6897 u108 108),Z1743,Z1743⟩,(R u116 Z2646 116),Z3883⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z6178 u75 75),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1951,(R Z7594 u28 28),Z1951,Z1951⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6420,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2140,(R Z7837 u108 108),Z2140,Z2140⟩,Z3322,(R (R Z5430 u29 29) u93 93)⟩,⟨⟨(R Z1392 u75 75),(R Z6660 u108 108),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u126 (R u78 Z2393 78) 126),Z3645,(R (R Z5586 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5662,Z35,Z35⟩,⟨(R Z1579 u29 29),(R Z6798 u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2455,Z3756⟩,⟨⟨Z440,(R (R Z5992 u28 28) u68 68),Z440,Z440⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z7234 u75 75) u108 108),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R (R u53 Z2745 53) u61 61),Z4831⟩,⟨⟨(R Z780 u14 14),Z6240,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z2010 71),(R (R Z7701 u88 88) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R u7 Z1137 7),Z6484,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3385,Z5492⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5715,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z6844 u28 28) u68 68) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2509 57),Z3805⟩,⟨⟨Z548,Z6032,Z548,Z548⟩,⟨Z1829,(R (R Z7444 u28 28) u80 80),Z1829,Z1829⟩,(R u120 Z2860 120),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z859,(R Z6304 u80 80),Z859,Z859⟩,⟨Z2058,(R Z7745 u28 28),Z2058,Z2058⟩,(R u126 Z3209 126),Z5239⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z6560 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2300,Z3501,(R (R Z5526 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5767,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2602 116),Z3866⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z6124,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R Z1919 u69 69),(R (R Z7527 u28 28) u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2954 121),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6370,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u57 Z2089 57),(R Z7799 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3294 126),Z5296⟩,⟨⟨Z1358,(R Z6616 u108 108),Z1358,Z1358⟩,(R u62 Z2356 62),Z3570,(R (R Z5559 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5856,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1750,(R Z6978 u108 108),Z1750,Z1750⟩,Z2665,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z6190 u75 75) u88 88),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1971 u118 118),(R Z7608 u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3020 57),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨Z1076,Z6430,Z1076,Z1076⟩,Z2149,Z3326,Z5452⟩,⟨⟨Z1430,Z6680,Z1430,Z1430⟩,(R Z2423 u43 43),Z3656,Z5596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5609,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1445 u84 84),(R Z6713 u68 68),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u107 Z2434 107),Z3691⟩,⟨⟨(R u7 Z343 7),(R (R Z5964 u68 68) u75 75),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1757,(R (R Z7043 u28 28) u75 75),Z1757,Z1757⟩,(R u120 (R u116 Z2698 116) 120),Z4802⟩,⟨⟨(R u7 Z719 7),(R Z6208 u75 75),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1981 7),(R Z7643 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3045 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1088,Z6448,Z1088,Z1088⟩,(R Z2162 u58 58),Z3353,Z5458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1589,(R Z6811 u68 68),Z1589,Z1589⟩,Z2467,Z3763⟩,⟨⟨(R u78 Z477 78),(R Z6004 u68 68),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u107 Z1802 107),(R (R Z7254 u28 28) u75 75),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u62 Z2790 62),Z4848⟩,⟨⟨(R u1 Z817 1),Z6260,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),(R (R Z7714 u88 88) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5222 u29 29) u93 93)⟩,⟨⟨(R u7 Z1146 7),(R Z6508 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2255,Z3422,(R (R Z5509 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z5731,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u1 Z1663 1),(R Z6858 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨Z557,Z6068,Z557,Z557⟩,⟨Z1845,(R Z7458 u80 80),Z1845,Z1845⟩,(R u120 (R (R Z2928 u88 88) u118 118) 120),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z897,(R Z6320 u80 80),Z897,Z897⟩,⟨Z2067,(R (R Z7755 u28 28) u108 108),Z2067,Z2067⟩,(R (R Z3233 u61 61) u64 64),Z5248⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),Z6584,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R Z2316 u61 61),Z3524,(R (R Z5535 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5778,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1723,(R Z6890 u88 88),Z1723,Z1723⟩,Z2632,Z3876⟩,⟨⟨(R u78 Z684 78),Z6144,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1924,Z7547,Z1924,Z1924⟩,(R u121 Z2959 121),(R (R (R (R Z5113 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6386 u108 108),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),(R Z7814 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u120 Z3305 120) 126),(R (R Z5420 u29 29) u93 93)⟩,⟨⟨Z1372,Z6634,Z1372,Z1372⟩,(R u126 Z2380 126),Z3613,(R (R Z5567 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5625,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6757 u68 68) u75 75),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u107 Z2440 107),Z3708⟩,⟨⟨Z387,(R Z5974 u68 68),Z387,Z387⟩,⟨Z1761,(R (R Z7133 u28 28) u108 108),Z1761,Z1761⟩,(R u116 (R Z2716 u84 84) 116),Z4807⟩,⟨⟨(R u7 Z725 7),(R Z6216 u75 75),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1990 7),Z7660,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z6464,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R Z2186 u108 108),Z3372,Z5467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1601 u93 93),(R Z6822 u68 68),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2480 u64 64),Z3780⟩,⟨⟨(R Z514 u3 3),(R Z6012 u68 68),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1818,(R Z7267 u75 75),Z1818,Z1818⟩,(R u53 Z2837 53),Z4876⟩,⟨⟨(R u65 Z845 65),Z6272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,(R Z7734 u28 28),Z2030,Z2030⟩,(R u126 Z3198 126),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨(R u71 Z1169 71),(R Z6516 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2259,Z3430,(R (R Z5514 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5741,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u65 Z1689 65),(R (R Z6865 u68 68) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2581 u52 52) u58 58),Z3858⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z6100,(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1871,(R Z7465 u80 80),Z1871,Z1871⟩,(R u57 Z2945 57),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z6334 u80 80) u108 108),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 Z2072 120),(R (R Z7763 u28 28) u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3258,Z5260⟩,⟨⟨(R u26 Z1296 26),Z6600,(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2336,Z3548,(R (R Z5541 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5822,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1732,Z6894,Z1732,Z1732⟩,(R u116 Z2642 116),Z3880⟩,⟨⟨(R u78 Z696 78),Z6168,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1945,(R Z7588 u28 28),Z1945,Z1945⟩,(R u121 Z2963 121),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R Z6408 u88 88),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u121 Z2126 121),Z7824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R (R Z5425 u29 29) u93 93)⟩,⟨⟨Z1389,Z6652,Z1389,Z1389⟩,(R u126 Z2388 126),Z3620,(R (R Z5576 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5636,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1574 u29 29),(R (R Z6786 u68 68) u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u107 Z2446 107),Z3733⟩,⟨⟨(R u65 Z418 65),(R (R Z5986 u68 68) u88 88),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1768,(R Z7185 u75 75),Z1768,Z1768⟩,(R u53 Z2738 53),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z6232 u75 75),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u7 Z1996 7),(R (R (R Z7693 u28 28) u88 88) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z1129,Z6476,Z1129,Z1129⟩,(R (R u107 Z2236 107) u108 108),Z3378,Z5487⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5709,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1606,(R (R Z6834 u68 68) u88 88),Z1606,Z1606⟩,(R Z2504 u80 80),Z3789⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z6026 u68 68),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1823,(R Z7359 u28 28),Z1823,Z1823⟩,(R u120 Z2856 120),Z4887⟩,⟨⟨(R u65 Z853 65),Z6292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2054 u56 56),(R Z7738 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3203 126),(R (R Z5233 u29 29) u93 93)⟩,⟨⟨(R u71 Z1175 71),(R Z6532 u88 88),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2295,Z3471,(R (R Z5520 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5761,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u65 Z1698 65),(R (R Z6878 u68 68) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2586 u52 52) u58 58),Z3862⟩,⟨⟨Z612,Z6114,Z612,Z612⟩,⟨Z1899,(R Z7508 u108 108),Z1899,Z1899⟩,(R u121 Z2949 121),(R (R (R (R Z5102 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z935,(R Z6358 u88 88),Z935,Z935⟩,⟨(R u120 Z2076 120),Z7788,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3291 126),Z5267⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6610,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2348,Z3566,(R (R Z5546 u29 29) u93 93)⟩⟩,⟨⟨⟨Z334,Z5842,Z334,Z334⟩,⟨Z1744,Z6898,Z1744,Z1744⟩,(R u116 Z2647 116),Z3886⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z6180 u75 75),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1954,(R Z7596 u28 28),Z1954,Z1954⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6424,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2141,(R Z7843 u108 108),Z2141,Z2141⟩,Z3323,Z5444⟩,⟨⟨(R Z1393 u75 75),Z6664,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u126 (R u78 Z2394 78) 126),Z3647,Z5588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1584,(R Z6799 u68 68),Z1584,Z1584⟩,Z2458,Z3757⟩,⟨⟨(R u26 Z456 26),(R Z5996 u68 68),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R (R Z7244 u75 75) u88 88) u108 108),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u62 (R u53 Z2777 53) 62),Z4832⟩,⟨⟨(R Z782 u14 14),Z6244,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u71 Z2012 71),(R Z7705 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5211⟩,⟨⟨(R u7 Z1139 7),Z6492,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R u107 (R Z2240 u75 75) 107) u108 108),Z3386,Z5493⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5716,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z6845 u28 28) u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u57 (R u53 Z2512 53) 57),Z3818⟩,⟨⟨Z550,(R Z6036 u75 75),Z550,Z550⟩,⟨Z1831,(R (R (R Z7449 u28 28) u80 80) u108 108),Z1831,Z1831⟩,(R Z2877 u117 117),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z864,(R (R Z6308 u80 80) u88 88),Z864,Z864⟩,⟨(R u120 Z2059 120),(R Z7747 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 (R Z3210 u118 118) 126),Z5241⟩,⟨⟨(R Z1206 u56 56),Z6572,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2304,Z3503,(R (R Z5530 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5768,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1704 65),(R Z6886 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2611 u118 118),Z3868⟩,⟨⟨(R u78 Z629 78),(R Z6126 u88 88),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7528 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2955 121),(R (R (R (R Z5107 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R Z943 u3 3),Z6376,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2105 u43 43),Z7800,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 (R u120 Z3301 120) 126),Z5301⟩,⟨⟨Z1359,Z6620,Z1359,Z1359⟩,(R u62 Z2360 62),Z3572,(R (R Z5561 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5956 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1752,(R (R Z6988 u88 88) u108 108),Z1752,Z1752⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z6192 u75 75) u88 88),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1974 u118 118),Z7613,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3022 57),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨Z1077,Z6432,Z1077,Z1077⟩,Z2151,Z3328,Z5453⟩,⟨⟨Z1439,Z6688,Z1439,Z1439⟩,(R Z2426 u43 43),Z3672,Z5598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21988 ok21988)
